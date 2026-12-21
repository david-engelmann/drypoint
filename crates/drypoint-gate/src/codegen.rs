use std::fs;
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::attestation::validate_hex_32;
use crate::error::DrypointError;

/// Measured multi-round TV candidate metrics serialized into `SafeMeasuredTVCommit` and
/// `Drypoint.MultiRoundEnvelope.total_tv_le_measured_chain` Lean proof obligations.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MeasuredTVCertificateMetrics {
    pub measured_spectral_bound: f64,
    pub eta_spectral_max: f64,
    pub null_space_residual: f64,
    pub eps_null_max: f64,
    pub round_tv: f64,
    pub per_round_tv_cap: f64,
    pub total_tv: f64,
    pub total_drift_tv_cap: f64,
    pub rounds_completed: u64,
    pub max_rounds: u64,
    pub n_anchors: u64,
    pub min_anchors: u64,
    pub adapter_digest_blake3: String,
    pub eval_cone_blake3: String,
}

/// Measured candidate metrics serialized into exact Lean rational (`ℚ`) proof obligations.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CertificateMetrics {
    pub measured_spectral_bound: f64,
    pub eta_spectral_max: f64,
    pub measured_anchor_kl: f64,
    pub kl_budget: f64,
    pub null_space_residual: f64,
    pub eps_null_max: f64,
    #[serde(default)]
    pub max_logit_shift: f64,
    #[serde(default)]
    pub eps_logit_inf_max: Option<f64>,
    #[serde(default)]
    pub evalue_product: Option<f64>,
    #[serde(default)]
    pub evalue_alpha: Option<f64>,
}

/// Configuration for generating a `Solution.lean` certificate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolutionGenOptions {
    pub challenge_module: String,
    pub solution_namespace: String,
    pub strict_logit: bool,
    pub include_evalue_gate: bool,
}

impl Default for SolutionGenOptions {
    fn default() -> Self {
        Self {
            challenge_module: "Drypoint.Challenge".to_string(),
            solution_namespace: "Drypoint.Solution".to_string(),
            strict_logit: false,
            include_evalue_gate: false,
        }
    }
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

fn float_to_typed_rational_expr(val: f64, lean_type: &str) -> Result<String, DrypointError> {
    if !val.is_finite() {
        return Err(DrypointError::InvalidInput(format!(
            "cannot convert non-finite float {val} to rational"
        )));
    }
    let formatted = format!("{val:.8}");
    let (neg, body) = if let Some(rest) = formatted.strip_prefix('-') {
        (true, rest)
    } else {
        (false, formatted.as_str())
    };
    let (int_str, frac_str) = body.split_once('.').unwrap_or((body, "0"));
    let int_part: i128 = int_str.parse().map_err(|_| {
        DrypointError::InvalidInput(format!("unparsable float formatting {formatted}"))
    })?;
    let frac_part: i128 = frac_str.parse().map_err(|_| {
        DrypointError::InvalidInput(format!("unparsable fraction formatting {formatted}"))
    })?;
    let scale: i128 = 100_000_000;
    let mut num = int_part * scale + frac_part;
    if neg && num != 0 {
        num = -num;
    }
    let g = gcd_i128(num, scale);
    let r_num = num / g;
    let r_den = scale / g;
    Ok(format!("({r_num} : {lean_type}) / ({r_den} : {lean_type})"))
}

/// Format a finite float as a reduced Lean 4 rational expression `(num : ℚ) / (den : ℚ)`.
pub fn float_to_rational_expr(val: f64) -> Result<String, DrypointError> {
    float_to_typed_rational_expr(val, "ℚ")
}

fn validate_blake3_digest_literal(name: &str, value: &str) -> Result<(), DrypointError> {
    if value.len() != 64 || !value.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(DrypointError::InvalidInput(format!(
            "digest '{name}' must be a 64-character hex string"
        )));
    }
    validate_hex_32(value)?;
    Ok(())
}

/// Emit a static-gate-compliant Lean 4.36.0 `Solution.lean` certificate checked against `Drypoint.Gate`.
pub fn generate_solution_lean(
    metrics: &CertificateMetrics,
    opts: &SolutionGenOptions,
    out_path: Option<&Path>,
) -> Result<String, DrypointError> {
    for (name, val) in [
        ("measured_spectral_bound", metrics.measured_spectral_bound),
        ("eta_spectral_max", metrics.eta_spectral_max),
        ("measured_anchor_kl", metrics.measured_anchor_kl),
        ("kl_budget", metrics.kl_budget),
        ("null_space_residual", metrics.null_space_residual),
        ("eps_null_max", metrics.eps_null_max),
        ("max_logit_shift", metrics.max_logit_shift),
    ] {
        if !val.is_finite() || val < 0.0 {
            return Err(DrypointError::InvalidInput(format!(
                "metric '{name}' must be finite and non-negative, got {val}"
            )));
        }
    }

    let spec_q = float_to_rational_expr(metrics.measured_spectral_bound)?;
    let eta_q = float_to_rational_expr(metrics.eta_spectral_max)?;
    let kl_q = float_to_rational_expr(metrics.measured_anchor_kl)?;
    let kl_budget_q = float_to_rational_expr(metrics.kl_budget)?;
    let null_q = float_to_rational_expr(metrics.null_space_residual)?;
    let eps_null_q = float_to_rational_expr(metrics.eps_null_max)?;
    let shift_q = float_to_rational_expr(metrics.max_logit_shift)?;
    let eps_logit_val = metrics
        .eps_logit_inf_max
        .unwrap_or_else(|| (2.0 * metrics.kl_budget).sqrt());
    let eps_logit_q = float_to_rational_expr(eps_logit_val)?;

    let mut imports = format!(
        "import {}\nimport Mathlib.Tactic.NormNum\n",
        opts.challenge_module
    );
    if opts.include_evalue_gate {
        imports.push_str("import Drypoint.AnytimeEValue\n");
    }

    let strict_block = if opts.strict_logit {
        "\ntheorem candidate_commit_strict :\n\
         \x20   StrictLogitEnvelope candidateEnvelope candidateMetrics := by\n\
         \x20 unfold StrictLogitEnvelope SafeWeightCommit candidateEnvelope candidateMetrics\n\
         \x20 norm_num\n"
    } else {
        ""
    };

    let evalue_block = if opts.include_evalue_gate {
        let e_prod = metrics.evalue_product.unwrap_or(1.0);
        let alpha = metrics.evalue_alpha.unwrap_or(0.05);
        if !e_prod.is_finite() || e_prod < 0.0 || !alpha.is_finite() || alpha <= 0.0 || alpha > 1.0
        {
            return Err(DrypointError::InvalidInput(
                "invalid evalue_product or evalue_alpha".to_string(),
            ));
        }
        let e_q = float_to_rational_expr(e_prod)?;
        let a_q = float_to_rational_expr(alpha)?;
        format!(
            "\ntheorem candidate_evalue_safe :\n\
             \x20   Drypoint.AnytimeEValue.EValueSequentialGate ({e_q}) ({a_q}) := by\n\
             \x20 unfold Drypoint.AnytimeEValue.EValueSequentialGate\n\
             \x20 norm_num\n"
        )
    } else {
        String::new()
    };

    let source = format!(
        "{imports}\n\
         /-\n\
         Auto-generated per-candidate numerical certificate checked against `Drypoint.Gate`.\n\
         All obligations are stated over signed rationals `ℚ` with exact `norm_num` closure.\n\
         -/\n\n\
         namespace {}\n\n\
         open Drypoint.Gate\n\n\
         def candidateEnvelope : CommitEnvelope where\n  \
           etaSpectralMax := {eta_q}\n  \
           epsNullFp32Max := {eps_null_q}\n  \
           epsLogitInfMax := {eps_logit_q}\n  \
           klStepBudgetNats := {kl_budget_q}\n\n\
         def candidateMetrics : CandidateMetrics where\n  \
           spectralBound := {spec_q}\n  \
           nullResidual := {null_q}\n  \
           anchorKl := {kl_q}\n  \
           maxLogitShift := {shift_q}\n\n\
         def badCanaryMetrics : CandidateMetrics where\n  \
           spectralBound := candidateEnvelope.etaSpectralMax + 1\n  \
           nullResidual := candidateEnvelope.epsNullFp32Max + 1\n  \
           anchorKl := candidateEnvelope.klStepBudgetNats + 1\n  \
           maxLogitShift := candidateEnvelope.epsLogitInfMax + 1\n\n\
         theorem candidate_commit_safe :\n    \
             SafeWeightCommit candidateEnvelope candidateMetrics := by\n  \
           unfold SafeWeightCommit candidateEnvelope candidateMetrics\n  \
           norm_num\n\
         {strict_block}{evalue_block}\n\
         theorem candidate_rejects_bad_canary :\n    \
             ¬ SafeWeightCommit candidateEnvelope badCanaryMetrics := by\n  \
           intro h\n  \
           have hbad : badCanaryMetrics.nullResidual ≤ candidateEnvelope.epsNullFp32Max := h.2.1.2\n  \
           dsimp [badCanaryMetrics, candidateEnvelope] at hbad\n  \
           norm_num at hbad\n\n\
         end {}\n",
        opts.solution_namespace, opts.solution_namespace
    );

    if let Some(dest) = out_path {
        if let Some(parent) = dest.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        fs::write(dest, source.as_bytes())?;
    }
    Ok(source)
}

/// Emit a static-gate-compliant Lean 4.36.0 measured-TV `Solution.lean` certificate proving
/// `SafeMeasuredTVCommit`, `Drypoint.MultiRoundEnvelope.total_tv_le_measured_chain`, and the
/// anti-vacuity negative canary `candidate_rejects_bad_tv_canary`.
pub fn generate_measured_tv_solution_lean(
    metrics: &MeasuredTVCertificateMetrics,
    opts: &SolutionGenOptions,
    out_path: Option<&Path>,
) -> Result<String, DrypointError> {
    for (name, val) in [
        ("measured_spectral_bound", metrics.measured_spectral_bound),
        ("eta_spectral_max", metrics.eta_spectral_max),
        ("null_space_residual", metrics.null_space_residual),
        ("eps_null_max", metrics.eps_null_max),
        ("round_tv", metrics.round_tv),
        ("per_round_tv_cap", metrics.per_round_tv_cap),
        ("total_tv", metrics.total_tv),
        ("total_drift_tv_cap", metrics.total_drift_tv_cap),
    ] {
        if !val.is_finite() || val < 0.0 {
            return Err(DrypointError::InvalidInput(format!(
                "metric '{name}' must be finite and non-negative, got {val}"
            )));
        }
    }
    validate_blake3_digest_literal("adapter_digest_blake3", &metrics.adapter_digest_blake3)?;
    validate_blake3_digest_literal("eval_cone_blake3", &metrics.eval_cone_blake3)?;

    let spec_q = float_to_rational_expr(metrics.measured_spectral_bound)?;
    let eta_q = float_to_rational_expr(metrics.eta_spectral_max)?;
    let null_q = float_to_rational_expr(metrics.null_space_residual)?;
    let eps_null_q = float_to_rational_expr(metrics.eps_null_max)?;
    let round_tv_q = float_to_rational_expr(metrics.round_tv)?;
    let per_round_cap_q = float_to_rational_expr(metrics.per_round_tv_cap)?;
    let total_tv_q = float_to_rational_expr(metrics.total_tv)?;
    let total_cap_q = float_to_rational_expr(metrics.total_drift_tv_cap)?;
    let per_round_cap_r = float_to_typed_rational_expr(metrics.per_round_tv_cap, "ℝ")?;
    let total_cap_r = float_to_typed_rational_expr(metrics.total_drift_tv_cap, "ℝ")?;

    let source = format!(
        "import {challenge_mod}\n\
         import Mathlib.Tactic.NormNum\n\n\
         /-\n\
         Auto-generated per-candidate measured-TV certificate checked against `Drypoint.Gate`\n\
         and `Drypoint.MultiRoundEnvelope.total_tv_le_measured_chain`.\n\
         All envelope obligations are stated over signed rationals `ℚ` with exact closure.\n\
         -/\n\n\
         namespace {ns}\n\n\
         open Drypoint.Gate\n\n\
         def candidateMeasuredTVEnvelope : MeasuredTVEnvelope where\n  \
           etaSpectralMax := {eta_q}\n  \
           epsNullFp32Max := {eps_null_q}\n  \
           perRoundTvCap := {per_round_cap_q}\n  \
           totalDriftTvCap := {total_cap_q}\n  \
           minAnchors := {min_anchors}\n  \
           maxRounds := {max_rounds}\n\n\
         def candidateMeasuredTVCandidate : MeasuredTVCandidate where\n  \
           spectralBound := {spec_q}\n  \
           nullResidual := {null_q}\n  \
           roundTv := {round_tv_q}\n  \
           totalTv := {total_tv_q}\n  \
           roundsCompleted := {rounds}\n  \
           nAnchors := {n_anchors}\n  \
           adapterDigestBlake3 := \"{adapter_digest}\"\n  \
           evalConeBlake3 := \"{eval_cone}\"\n\n\
         def badMeasuredTVCanary : MeasuredTVCandidate where\n  \
           spectralBound := candidateMeasuredTVEnvelope.etaSpectralMax + 1\n  \
           nullResidual := candidateMeasuredTVEnvelope.epsNullFp32Max + 1\n  \
           roundTv := candidateMeasuredTVEnvelope.perRoundTvCap + 1\n  \
           totalTv := candidateMeasuredTVEnvelope.totalDriftTvCap + 1\n  \
           roundsCompleted := candidateMeasuredTVEnvelope.maxRounds + 1\n  \
           nAnchors := 0\n  \
           adapterDigestBlake3 := \"\"\n  \
           evalConeBlake3 := \"\"\n\n\
         theorem candidate_measured_tv_safe :\n    \
             SafeMeasuredTVCommit candidateMeasuredTVEnvelope candidateMeasuredTVCandidate := by\n  \
           unfold SafeMeasuredTVCommit candidateMeasuredTVEnvelope candidateMeasuredTVCandidate\n  \
           refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩\n  \
           · norm_num\n  \
           · norm_num\n  \
           · norm_num\n  \
           · norm_num\n  \
           · norm_num\n  \
           · norm_num\n  \
           · decide\n  \
           · decide\n\n\
         theorem candidate_measured_tv_chain_bound\n    \
             {{tv : ℕ → ℝ}} {{totalTV : ℝ}}\n    \
             (hround : ∀ r, r < {rounds} → tv r ≤ {per_round_cap_r})\n    \
             (htri : totalTV ≤ (Finset.range {rounds}).sum tv) :\n    \
             totalTV ≤ {total_cap_r} := by\n  \
           have h := Drypoint.MultiRoundEnvelope.total_tv_le_measured_chain hround htri\n  \
           exact le_trans h (by norm_num)\n\n\
         theorem candidate_rejects_bad_tv_canary :\n    \
             ¬ SafeMeasuredTVCommit candidateMeasuredTVEnvelope badMeasuredTVCanary := by\n  \
           intro h\n  \
           have hbad : badMeasuredTVCanary.roundTv ≤ candidateMeasuredTVEnvelope.perRoundTvCap :=\n    \
             h.2.2.1.2\n  \
           dsimp [badMeasuredTVCanary, candidateMeasuredTVEnvelope] at hbad\n  \
           norm_num at hbad\n\n\
         end {ns}\n",
        challenge_mod = opts.challenge_module,
        ns = opts.solution_namespace,
        min_anchors = metrics.min_anchors,
        max_rounds = metrics.max_rounds,
        rounds = metrics.rounds_completed,
        n_anchors = metrics.n_anchors,
        adapter_digest = metrics.adapter_digest_blake3,
        eval_cone = metrics.eval_cone_blake3,
    );

    if let Some(dest) = out_path {
        if let Some(parent) = dest.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        fs::write(dest, source.as_bytes())?;
    }
    Ok(source)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::{MAX_LEAN_TOKENS, audit_solution_source};

    #[test]
    fn generates_static_gate_compliant_solution() {
        assert_eq!(
            float_to_rational_expr(0.0012).unwrap(),
            "(3 : ℚ) / (2500 : ℚ)"
        );
        let metrics = CertificateMetrics {
            measured_spectral_bound: 0.005,
            eta_spectral_max: 0.05,
            measured_anchor_kl: 0.0012,
            kl_budget: 0.003362,
            null_space_residual: 0.0,
            eps_null_max: 1e-5,
            max_logit_shift: 0.04,
            eps_logit_inf_max: Some(0.082),
            evalue_product: Some(1.2),
            evalue_alpha: Some(0.05),
        };
        let opts = SolutionGenOptions {
            strict_logit: true,
            include_evalue_gate: true,
            ..SolutionGenOptions::default()
        };
        let src = generate_solution_lean(&metrics, &opts, None).unwrap();
        let audit = audit_solution_source(&src, MAX_LEAN_TOKENS, false);
        assert!(audit.passed, "violations: {:?}", audit.violations);
        assert!(src.contains("candidate_commit_strict"));
        assert!(src.contains("candidate_evalue_safe"));
        assert!(src.contains("candidate_rejects_bad_canary"));
    }

    #[test]
    fn generates_static_gate_compliant_measured_tv_solution() {
        let metrics = MeasuredTVCertificateMetrics {
            measured_spectral_bound: 0.01,
            eta_spectral_max: 0.05,
            null_space_residual: 0.0,
            eps_null_max: 1e-5,
            round_tv: 0.045,
            per_round_tv_cap: 0.068,
            total_tv: 0.074,
            total_drift_tv_cap: 0.205,
            rounds_completed: 3,
            max_rounds: 3,
            n_anchors: 512,
            min_anchors: 512,
            adapter_digest_blake3: "a".repeat(64),
            eval_cone_blake3: "b".repeat(64),
        };
        let opts = SolutionGenOptions::default();
        let src = generate_measured_tv_solution_lean(&metrics, &opts, None).unwrap();
        let audit = audit_solution_source(&src, MAX_LEAN_TOKENS, false);
        assert!(audit.passed, "violations: {:?}", audit.violations);
        assert!(src.contains("SafeMeasuredTVCommit"));
        assert!(src.contains("Drypoint.MultiRoundEnvelope.total_tv_le_measured_chain"));
        assert!(src.contains("candidate_rejects_bad_tv_canary"));

        let mut bad = metrics;
        bad.adapter_digest_blake3 = "not-hex".to_string();
        assert!(generate_measured_tv_solution_lean(&bad, &opts, None).is_err());
    }
}
