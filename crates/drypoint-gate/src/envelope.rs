use std::fmt;
use std::str::FromStr;

use serde::{Deserialize, Serialize};

use crate::attestation::validate_hex_32;
use crate::error::DrypointError;
use crate::lexer::StaticAuditResult;

/// IEEE-754 Binary32 unit roundoff `2^-24`.
pub const BINARY32_UNIT_ROUNDOFF: f64 = 1.0 / ((1_u64 << 24) as f64);

/// Numerical safety envelope matching `Drypoint.Gate.CommitEnvelope` in IEEE Binary32.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CommitEnvelopeCert {
    pub eta_spectral_max: f64,
    pub eps_null_fp32_max: f64,
    pub eps_logit_inf_max: f64,
    pub kl_step_budget_nats: f64,
    pub eps_0: f64,
    pub gamma_decay: f64,
    pub delta_reset: f64,
}

impl Default for CommitEnvelopeCert {
    fn default() -> Self {
        Self {
            eta_spectral_max: 0.05,
            eps_null_fp32_max: 1.0e-5,
            eps_logit_inf_max: 0.082,
            kl_step_budget_nats: 0.003362,
            eps_0: 1.2e-3,
            gamma_decay: 0.985,
            delta_reset: 2.0e-3,
        }
    }
}

/// Row-major matrix over IEEE-754 `f32` used for Binary32 null-space verification.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MatrixF32 {
    pub rows: usize,
    pub cols: usize,
    pub data: Vec<f32>,
}

impl MatrixF32 {
    /// Construct a validated non-empty row-major `f32` matrix.
    pub fn new(rows: usize, cols: usize, data: Vec<f32>) -> Result<Self, DrypointError> {
        if rows == 0 || cols == 0 || data.len() != rows * cols {
            return Err(DrypointError::InvalidInput(format!(
                "invalid MatrixF32 shape ({rows}x{cols}) for {} elements",
                data.len()
            )));
        }
        Ok(Self { rows, cols, data })
    }

    /// Elementwise IEEE-754 `f32` matrix addition.
    pub fn add_f32(&self, rhs: &Self) -> Result<Self, DrypointError> {
        if self.rows != rhs.rows || self.cols != rhs.cols {
            return Err(DrypointError::InvalidInput(format!(
                "matrix shape mismatch: ({}x{}) vs ({}x{})",
                self.rows, self.cols, rhs.rows, rhs.cols
            )));
        }
        let data = self
            .data
            .iter()
            .zip(rhs.data.iter())
            .map(|(a, b)| *a + *b)
            .collect();
        Ok(Self {
            rows: self.rows,
            cols: self.cols,
            data,
        })
    }

    /// Naive IEEE-754 `f32` matrix multiplication matching scalar Binary32 accumulation.
    pub fn matmul_f32(&self, rhs: &Self) -> Result<Self, DrypointError> {
        if self.cols != rhs.rows {
            return Err(DrypointError::InvalidInput(format!(
                "matmul shape mismatch: ({}x{}) * ({}x{})",
                self.rows, self.cols, rhs.rows, rhs.cols
            )));
        }
        let mut out = vec![0.0_f32; self.rows * rhs.cols];
        for i in 0..self.rows {
            for j in 0..rhs.cols {
                let mut acc = 0.0_f32;
                for k in 0..self.cols {
                    acc += self.data[i * self.cols + k] * rhs.data[k * rhs.cols + j];
                }
                out[i * rhs.cols + j] = acc;
            }
        }
        Ok(Self {
            rows: self.rows,
            cols: rhs.cols,
            data: out,
        })
    }

    /// Frobenius norm of `(self - rhs)` accumulated in `f64`.
    pub fn frobenius_diff(&self, rhs: &Self) -> Result<f64, DrypointError> {
        if self.rows != rhs.rows || self.cols != rhs.cols {
            return Err(DrypointError::InvalidInput(
                "matrix shape mismatch for frobenius_diff".to_string(),
            ));
        }
        let sq_sum: f64 = self
            .data
            .iter()
            .zip(rhs.data.iter())
            .map(|(&a, &b)| {
                let d = (a - b) as f64;
                d * d
            })
            .sum();
        Ok(sq_sum.sqrt())
    }

    /// Spectral norm `||A||_2` computed via deterministic power iteration on `A^T A`.
    pub fn spectral_norm(&self) -> f64 {
        let m = self.rows;
        let n = self.cols;
        let mut v = vec![0.0_f64; n];
        let mut norm_v = 0.0_f64;
        for (j, slot) in v.iter_mut().enumerate() {
            let val = 1.0 / ((j + 1) as f64);
            *slot = val;
            norm_v += val * val;
        }
        norm_v = norm_v.sqrt();
        for slot in &mut v {
            *slot /= norm_v;
        }
        if !self.data.iter().any(|&x| x != 0.0) {
            return 0.0;
        }

        let mut u = vec![0.0_f64; m];
        let mut sigma = 0.0_f64;
        for _ in 0..64 {
            for (i, ui) in u.iter_mut().enumerate() {
                let mut acc = 0.0_f64;
                for (j, &vj) in v.iter().enumerate() {
                    acc += (self.data[i * n + j] as f64) * vj;
                }
                *ui = acc;
            }
            let u_norm = u.iter().map(|x| x * x).sum::<f64>().sqrt();
            if u_norm == 0.0 {
                return 0.0;
            }
            for ui in &mut u {
                *ui /= u_norm;
            }
            for (j, vj) in v.iter_mut().enumerate() {
                let mut acc = 0.0_f64;
                for (i, &ui) in u.iter().enumerate() {
                    acc += (self.data[i * n + j] as f64) * ui;
                }
                *vj = acc;
            }
            let v_norm = v.iter().map(|x| x * x).sum::<f64>().sqrt();
            if v_norm == 0.0 {
                return 0.0;
            }
            sigma = v_norm;
            for vj in &mut v {
                *vj /= v_norm;
            }
        }
        sigma
    }
}

/// Verify lossless speculative rejection sampling total-variation residual `<= |V| * u_32`.
pub fn verify_lossless_rejection_sampling(
    p: &[f32],
    q: &[f32],
    atol: Option<f64>,
) -> Result<(bool, f64), DrypointError> {
    if p.is_empty() || p.len() != q.len() {
        return Err(DrypointError::InvalidInput(
            "p and q must be non-empty 1D vectors of equal length".to_string(),
        ));
    }
    let mut sum_p = 0.0_f64;
    let mut sum_q = 0.0_f64;
    for (&pi, &qi) in p.iter().zip(q.iter()) {
        if !pi.is_finite() || !qi.is_finite() || qi <= 0.0 || pi < 0.0 {
            return Err(DrypointError::InvalidInput(
                "q must be strictly positive and p non-negative".to_string(),
            ));
        }
        sum_p += pi as f64;
        sum_q += qi as f64;
    }
    if sum_p <= 0.0 {
        return Err(DrypointError::InvalidInput(
            "p must have positive total mass".to_string(),
        ));
    }

    let mut p_norm = Vec::with_capacity(p.len());
    let mut q_norm = Vec::with_capacity(q.len());
    let mut h = Vec::with_capacity(p.len());
    let mut residual_raw = Vec::with_capacity(p.len());
    let mut q_dot_h = 0.0_f64;
    let mut res_sum = 0.0_f64;

    for (&pi, &qi) in p.iter().zip(q.iter()) {
        let pn = (pi as f64) / sum_p;
        let qn = (qi as f64) / sum_q;
        let hi = 1.0_f64.min(pn / qn);
        let ri = (pn - qn).max(0.0);
        q_dot_h += qn * hi;
        res_sum += ri;
        p_norm.push(pn);
        q_norm.push(qn);
        h.push(hi);
        residual_raw.push(ri);
    }

    let reject_mass = (1.0 - q_dot_h).max(0.0);
    let mut l1_diff = 0.0_f64;
    for i in 0..p.len() {
        let r = if reject_mass > 0.0 && res_sum > 0.0 {
            residual_raw[i] / res_sum
        } else {
            0.0
        };
        let recon = q_norm[i] * h[i] + reject_mass * r;
        l1_diff += (recon - p_norm[i]).abs();
    }
    let tv_distance = 0.5 * l1_diff;
    let bound = atol.unwrap_or((p.len() as f64) * BINARY32_UNIT_ROUNDOFF);
    Ok((tv_distance <= bound, tv_distance))
}

/// Verify all 4 `CommitEnvelope` invariants in Binary32 plus the mandatory negative refutation canary.
#[allow(clippy::too_many_arguments)]
pub fn verify_commit_envelope_numerics(
    cert: &CommitEnvelopeCert,
    w_base: &MatrixF32,
    delta_cand: &MatrixF32,
    k_anchor: &MatrixF32,
    bad_canary_delta: &MatrixF32,
    max_logit_shift: f64,
    p_target: Option<&[f32]>,
    q_draft: Option<&[f32]>,
) -> Result<StaticAuditResult, DrypointError> {
    let mut violations = Vec::new();

    if !cert.eta_spectral_max.is_finite()
        || cert.eta_spectral_max < 0.0
        || !cert.eps_null_fp32_max.is_finite()
        || cert.eps_null_fp32_max < 0.0
        || !cert.eps_logit_inf_max.is_finite()
        || cert.eps_logit_inf_max < 0.0
        || !cert.kl_step_budget_nats.is_finite()
        || cert.kl_step_budget_nats < 0.0
    {
        return Err(DrypointError::InvalidInput(
            "CommitEnvelopeCert contains negative or non-finite bounds".to_string(),
        ));
    }

    // 1. Spectral step cap & geometric Lyapunov asymptotic ceiling
    let spectral_norm = delta_cand.spectral_norm();
    if !spectral_norm.is_finite() || spectral_norm > cert.eta_spectral_max {
        violations.push(format!(
            "spectral_norm_exceeded:{spectral_norm:.6e}>{:.6e}",
            cert.eta_spectral_max
        ));
    }

    if !cert.eps_0.is_finite()
        || cert.eps_0 < 0.0
        || !cert.delta_reset.is_finite()
        || cert.delta_reset < 0.0
        || !(0.0..1.0).contains(&cert.gamma_decay)
    {
        violations.push("invalid_decay_envelope".to_string());
    } else {
        let asym_logit = cert.delta_reset + cert.eps_0 / (1.0 - cert.gamma_decay);
        let asym_kl = 0.5 * asym_logit * asym_logit;
        if asym_logit > cert.eps_logit_inf_max + 1e-12 || asym_kl > cert.kl_step_budget_nats + 1e-12
        {
            violations.push(format!(
                "lyapunov_ceiling_exceeded:logit={asym_logit:.6},kl={asym_kl:.6}"
            ));
        }
    }

    // 2. IEEE Binary32 null-space non-interference
    let y_base = w_base.matmul_f32(k_anchor)?;
    let w_cand = w_base.add_f32(delta_cand)?;
    let y_cand = w_cand.matmul_f32(k_anchor)?;
    let frob_diff = y_cand.frobenius_diff(&y_base)?;
    if frob_diff.is_nan() || frob_diff > cert.eps_null_fp32_max {
        violations.push(format!(
            "fp32_null_space_overflow:{frob_diff:.6e}>{:.6e}",
            cert.eps_null_fp32_max
        ));
    }

    // 3. Fast-path logit & quadratic KL budget
    let kl_step = 0.5 * max_logit_shift * max_logit_shift;
    if !max_logit_shift.is_finite()
        || max_logit_shift < 0.0
        || max_logit_shift > cert.eps_logit_inf_max
    {
        violations.push(format!("logit_shift_out_of_bounds:{max_logit_shift}"));
    }
    if kl_step > cert.kl_step_budget_nats {
        violations.push(format!(
            "kl_step_budget_exceeded:{kl_step:.6e}>{:.6e}",
            cert.kl_step_budget_nats
        ));
    }

    if let (Some(p), Some(q)) = (p_target, q_draft) {
        let (ok_tv, tv_val) = verify_lossless_rejection_sampling(p, q, None)?;
        if !ok_tv {
            violations.push(format!("lossless_rejection_tv_exceeded:{tv_val:.6e}"));
        }
    }

    // 4. Anti-vacuity negative refutation canary MUST fail SafeWeightCommit.
    let w_canary = w_base.add_f32(bad_canary_delta)?;
    let y_canary = w_canary.matmul_f32(k_anchor)?;
    let canary_diff = y_canary.frobenius_diff(&y_base)?;
    let canary_spectral = bad_canary_delta.spectral_norm();
    if canary_diff <= cert.eps_null_fp32_max && canary_spectral <= cert.eta_spectral_max {
        violations.push("vacuous_envelope_failed_negative_canary".to_string());
    }

    Ok(StaticAuditResult {
        passed: violations.is_empty(),
        violations,
        token_count: delta_cand.data.len(),
    })
}

/// Result of an anytime-valid sequential e-value gate check (Ville's inequality).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EValueGateResult {
    pub passed: bool,
    pub alpha: f64,
    pub threshold: f64,
    pub final_product: f64,
    pub max_product: f64,
    pub steps_checked: usize,
}

/// Check sequential e-values `[e_0, e_1, ...]` against Ville's threshold `1 / alpha`.
pub fn verify_evalue_sequence(
    e_values: &[f64],
    alpha: f64,
) -> Result<EValueGateResult, DrypointError> {
    if !alpha.is_finite() || alpha <= 0.0 || alpha > 1.0 {
        return Err(DrypointError::InvalidInput(format!(
            "significance alpha must lie in (0, 1], got {alpha}"
        )));
    }
    let threshold = 1.0 / alpha;
    let mut prod = 1.0_f64;
    let mut max_prod = 1.0_f64;
    for (idx, &e) in e_values.iter().enumerate() {
        if !e.is_finite() || e < 0.0 {
            return Err(DrypointError::InvalidInput(format!(
                "e-value at index {idx} must be finite and non-negative, got {e}"
            )));
        }
        prod *= e;
        if prod > max_prod {
            max_prod = prod;
        }
    }
    Ok(EValueGateResult {
        passed: max_prod < threshold,
        alpha,
        threshold,
        final_product: prod,
        max_product: max_prod,
        steps_checked: e_values.len(),
    })
}

/// Training drift regime selecting a regime-scoped KL and measured-TV envelope.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
#[derive(Default)]
pub enum DriftRegime {
    /// Reinforcement learning with verifiable rewards (strict KL and per-round TV caps).
    #[default]
    Rlvr,
    /// Supervised fine-tuning (relaxed KL ceiling, bounded per-round and total measured TV).
    Sft,
    /// SFT warm-start round followed by up to two RLVR rounds.
    Hybrid,
}

impl DriftRegime {
    /// Canonical lowercase regime identifier matching Durer's `DRIFT_REGIME_PRESETS`.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Rlvr => "rlvr",
            Self::Sft => "sft",
            Self::Hybrid => "hybrid",
        }
    }

    /// Return the preset drift envelope for this regime.
    pub const fn preset(self) -> DriftRegimePreset {
        match self {
            Self::Rlvr => DRIFT_REGIME_PRESETS[0],
            Self::Sft => DRIFT_REGIME_PRESETS[1],
            Self::Hybrid => DRIFT_REGIME_PRESETS[2],
        }
    }

    /// Convert this regime's preset into a [`MeasuredTVEnvelopeCert`].
    pub const fn measured_tv_envelope(self) -> MeasuredTVEnvelopeCert {
        self.preset().to_measured_tv_cert()
    }
}

impl fmt::Display for DriftRegime {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for DriftRegime {
    type Err = DrypointError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim() {
            "rlvr" => Ok(Self::Rlvr),
            "sft" => Ok(Self::Sft),
            "hybrid" => Ok(Self::Hybrid),
            other => Err(DrypointError::InvalidInput(format!(
                "unknown drift regime '{other}' (expected rlvr, sft, or hybrid)"
            ))),
        }
    }
}

/// Regime-scoped drift caps matching Durer's `DRIFT_REGIME_PRESETS` (`durer/train/gate.py` at `6ceb219`).
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct DriftRegimePreset {
    pub regime: DriftRegime,
    pub kl_budget_nats: f64,
    pub per_round_tv_cap: f64,
    pub total_drift_tv_cap: f64,
    pub eta_spectral_max: f64,
    /// Optional per-round TV cap for subsequent RLVR rounds in hybrid trajectories.
    pub rlvr_round_tv_cap: Option<f64>,
    pub min_anchors: u64,
    pub max_rounds: u64,
}

/// Canonical preset envelopes for `rlvr`, `sft`, and `hybrid` regimes.
///
/// Matches `durer/train/gate.py` (`6ceb219`). For `hybrid`, `max_rounds = 3` counts total
/// rounds (1 SFT warm-start round + up to 2 RLVR rounds): `0.20 + 2 * 0.068 = 0.336 <= 0.40`,
/// while a 3rd RLVR round would reach `0.20 + 3 * 0.068 = 0.404 > 0.40`.
pub const DRIFT_REGIME_PRESETS: [DriftRegimePreset; 3] = [
    DriftRegimePreset {
        regime: DriftRegime::Rlvr,
        kl_budget_nats: 0.430336,
        per_round_tv_cap: 0.068,
        total_drift_tv_cap: 0.205,
        eta_spectral_max: 1.0,
        rlvr_round_tv_cap: Some(0.068),
        min_anchors: 512,
        max_rounds: 3,
    },
    DriftRegimePreset {
        regime: DriftRegime::Sft,
        kl_budget_nats: 2.0,
        per_round_tv_cap: 0.20,
        total_drift_tv_cap: 0.35,
        eta_spectral_max: 1.0,
        rlvr_round_tv_cap: None,
        min_anchors: 512,
        max_rounds: 1,
    },
    DriftRegimePreset {
        regime: DriftRegime::Hybrid,
        kl_budget_nats: 2.0,
        per_round_tv_cap: 0.20,
        total_drift_tv_cap: 0.40,
        eta_spectral_max: 1.0,
        rlvr_round_tv_cap: Some(0.068),
        min_anchors: 512,
        max_rounds: 3,
    },
];

impl DriftRegimePreset {
    /// Convert this preset into a [`MeasuredTVEnvelopeCert`] with default FP32 null-space cap.
    pub const fn to_measured_tv_cert(self) -> MeasuredTVEnvelopeCert {
        MeasuredTVEnvelopeCert {
            eta_spectral_max: self.eta_spectral_max,
            eps_null_fp32_max: 1.0e-5,
            per_round_tv_cap: self.per_round_tv_cap,
            total_drift_tv_cap: self.total_drift_tv_cap,
            min_anchors: self.min_anchors,
            max_rounds: self.max_rounds,
        }
    }

    /// Validate a trajectory's KL divergence, per-round TVs, and total TV against this regime.
    ///
    /// For [`DriftRegime::Hybrid`], `per_round_tvs[0]` is checked against the SFT warm-start cap
    /// (`0.20`) and subsequent rounds are checked against `rlvr_round_tv_cap` (`0.068`),
    /// matching `Drypoint.MultiRoundEnvelope.hybrid_warmstart_then_rlvr_cap`.
    pub fn validate_trajectory(
        self,
        kl_nats: f64,
        per_round_tvs: &[f64],
        total_tv: f64,
    ) -> Result<StaticAuditResult, DrypointError> {
        if !kl_nats.is_finite() || kl_nats < 0.0 {
            return Err(DrypointError::InvalidInput(format!(
                "kl_nats must be finite and non-negative, got {kl_nats}"
            )));
        }
        if per_round_tvs.is_empty() {
            return Err(DrypointError::InvalidInput(
                "per_round_tvs must be non-empty".to_string(),
            ));
        }
        for (idx, &tv) in per_round_tvs.iter().enumerate() {
            if !tv.is_finite() || tv < 0.0 {
                return Err(DrypointError::InvalidInput(format!(
                    "per_round_tvs[{idx}] must be finite and non-negative, got {tv}"
                )));
            }
        }
        if !total_tv.is_finite() || total_tv < 0.0 {
            return Err(DrypointError::InvalidInput(format!(
                "total_tv must be finite and non-negative, got {total_tv}"
            )));
        }

        let mut violations = Vec::new();
        let rounds = per_round_tvs.len() as u64;
        let sum_round_tv: f64 = per_round_tvs.iter().sum();

        if kl_nats > self.kl_budget_nats + 1e-12 {
            violations.push(format!(
                "regime_kl_exceeded:{}:{kl_nats:.6}>{:.6}",
                self.regime, self.kl_budget_nats
            ));
        }
        if rounds > self.max_rounds {
            violations.push(format!(
                "max_rounds_exceeded:{}:{rounds}>{}",
                self.regime, self.max_rounds
            ));
        }

        let chain_bound = match self.regime {
            DriftRegime::Hybrid => {
                if per_round_tvs[0] > self.per_round_tv_cap + 1e-12 {
                    violations.push(format!(
                        "sft_warmstart_tv_exceeded:{:.6}>{:.6}",
                        per_round_tvs[0], self.per_round_tv_cap
                    ));
                }
                let rlvr_cap = self.rlvr_round_tv_cap.unwrap_or(self.per_round_tv_cap);
                for (offset, &tv) in per_round_tvs[1..].iter().enumerate() {
                    if tv > rlvr_cap + 1e-12 {
                        violations.push(format!(
                            "hybrid_rlvr_tv_exceeded:round={}:{tv:.6}>{rlvr_cap:.6}",
                            offset + 1
                        ));
                    }
                }
                self.per_round_tv_cap + ((rounds - 1) as f64) * rlvr_cap
            }
            DriftRegime::Rlvr | DriftRegime::Sft => {
                for (idx, &tv) in per_round_tvs.iter().enumerate() {
                    if tv > self.per_round_tv_cap + 1e-12 {
                        violations.push(format!(
                            "per_round_tv_exceeded:round={idx}:{tv:.6}>{:.6}",
                            self.per_round_tv_cap
                        ));
                    }
                }
                (rounds as f64) * self.per_round_tv_cap
            }
        };

        if chain_bound > self.total_drift_tv_cap + 1e-12 {
            violations.push(format!(
                "measured_chain_cap_exceeded:{}:{chain_bound:.6}>{:.6}",
                self.regime, self.total_drift_tv_cap
            ));
        }
        if total_tv > self.total_drift_tv_cap + 1e-12 {
            violations.push(format!(
                "total_tv_exceeded:{}:{total_tv:.6}>{:.6}",
                self.regime, self.total_drift_tv_cap
            ));
        } else if total_tv > sum_round_tv + 1e-12 {
            violations.push(format!(
                "triangle_inequality_inconsistent:{total_tv:.6}>{sum_round_tv:.6}"
            ));
        }

        Ok(StaticAuditResult {
            passed: violations.is_empty(),
            violations,
            token_count: per_round_tvs.len(),
        })
    }
}

/// Numerical safety envelope matching `Drypoint.Gate.MeasuredTVEnvelope`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MeasuredTVEnvelopeCert {
    pub eta_spectral_max: f64,
    pub eps_null_fp32_max: f64,
    pub per_round_tv_cap: f64,
    pub total_drift_tv_cap: f64,
    pub min_anchors: u64,
    pub max_rounds: u64,
}

impl MeasuredTVEnvelopeCert {
    /// Construct a measured-TV envelope certificate initialized from a [`DriftRegime`] preset.
    pub const fn for_regime(regime: DriftRegime) -> Self {
        regime.measured_tv_envelope()
    }
}

impl Default for MeasuredTVEnvelopeCert {
    fn default() -> Self {
        Self::for_regime(DriftRegime::Rlvr)
    }
}

/// Result of verifying a measured-TV multi-round commit envelope in IEEE Binary32.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MeasuredTVGateResult {
    pub passed: bool,
    pub violations: Vec<String>,
    pub spectral_norm: f64,
    pub null_residual_frob: f64,
    pub rounds_completed: u64,
    pub max_round_tv: f64,
    pub sum_round_tv: f64,
    pub total_tv: f64,
    pub chain_bound: f64,
    pub n_anchors: u64,
}

fn is_strict_hex_32(digest: &str) -> bool {
    digest.len() == 64
        && digest.bytes().all(|b| b.is_ascii_hexdigit())
        && validate_hex_32(digest).is_ok()
}

/// Verify multi-round measured-TV bounds, triangle inequality consistency, Binary32 null-space
/// non-interference, content digest formatting, and mandatory negative refutation canary.
#[allow(clippy::too_many_arguments)]
pub fn verify_measured_tv_envelope(
    cert: &MeasuredTVEnvelopeCert,
    w_base: &MatrixF32,
    delta_cand: &MatrixF32,
    k_anchor: &MatrixF32,
    bad_canary_delta: &MatrixF32,
    per_round_tvs: &[f64],
    total_tv: f64,
    n_anchors: u64,
    adapter_digest_blake3: &str,
    eval_cone_blake3: &str,
) -> Result<MeasuredTVGateResult, DrypointError> {
    if !cert.eta_spectral_max.is_finite()
        || cert.eta_spectral_max < 0.0
        || !cert.eps_null_fp32_max.is_finite()
        || cert.eps_null_fp32_max < 0.0
        || !cert.per_round_tv_cap.is_finite()
        || cert.per_round_tv_cap < 0.0
        || !cert.total_drift_tv_cap.is_finite()
        || cert.total_drift_tv_cap < 0.0
        || cert.max_rounds == 0
    {
        return Err(DrypointError::InvalidInput(
            "MeasuredTVEnvelopeCert contains invalid bounds".to_string(),
        ));
    }
    if per_round_tvs.is_empty() {
        return Err(DrypointError::InvalidInput(
            "per_round_tvs must be non-empty".to_string(),
        ));
    }
    for (idx, &tv) in per_round_tvs.iter().enumerate() {
        if !tv.is_finite() || tv < 0.0 {
            return Err(DrypointError::InvalidInput(format!(
                "per_round_tvs[{idx}] must be finite and non-negative, got {tv}"
            )));
        }
    }

    let mut violations = Vec::new();
    let rounds_completed = per_round_tvs.len() as u64;
    let max_round_tv = per_round_tvs.iter().copied().fold(0.0_f64, f64::max);
    let sum_round_tv: f64 = per_round_tvs.iter().sum();
    let chain_bound = (rounds_completed as f64) * cert.per_round_tv_cap;

    if rounds_completed > cert.max_rounds {
        violations.push(format!(
            "max_rounds_exceeded:{rounds_completed}>{}",
            cert.max_rounds
        ));
    }
    for (idx, &tv) in per_round_tvs.iter().enumerate() {
        if tv > cert.per_round_tv_cap + 1e-12 {
            violations.push(format!(
                "per_round_tv_exceeded:round={idx}:{tv:.6}>{:.6}",
                cert.per_round_tv_cap
            ));
        }
    }
    if chain_bound > cert.total_drift_tv_cap + 1e-12 {
        violations.push(format!(
            "measured_chain_cap_exceeded:{chain_bound:.6}>{:.6}",
            cert.total_drift_tv_cap
        ));
    }
    if !total_tv.is_finite() || total_tv < 0.0 || total_tv > cert.total_drift_tv_cap + 1e-12 {
        violations.push(format!(
            "total_tv_exceeded:{total_tv:.6}>{:.6}",
            cert.total_drift_tv_cap
        ));
    } else if total_tv > sum_round_tv + 1e-12 {
        violations.push(format!(
            "triangle_inequality_inconsistent:{total_tv:.6}>{sum_round_tv:.6}"
        ));
    }
    if n_anchors < cert.min_anchors {
        violations.push(format!(
            "insufficient_anchors:{n_anchors}<{}",
            cert.min_anchors
        ));
    }
    if !is_strict_hex_32(adapter_digest_blake3) {
        violations.push("invalid_adapter_digest_blake3".to_string());
    }
    if !is_strict_hex_32(eval_cone_blake3) {
        violations.push("invalid_eval_cone_blake3".to_string());
    }

    let spectral_norm = delta_cand.spectral_norm();
    if !spectral_norm.is_finite() || spectral_norm > cert.eta_spectral_max {
        violations.push(format!(
            "spectral_norm_exceeded:{spectral_norm:.6e}>{:.6e}",
            cert.eta_spectral_max
        ));
    }

    let y_base = w_base.matmul_f32(k_anchor)?;
    let w_cand = w_base.add_f32(delta_cand)?;
    let y_cand = w_cand.matmul_f32(k_anchor)?;
    let null_residual_frob = y_cand.frobenius_diff(&y_base)?;
    if null_residual_frob.is_nan() || null_residual_frob > cert.eps_null_fp32_max {
        violations.push(format!(
            "fp32_null_space_overflow:{null_residual_frob:.6e}>{:.6e}",
            cert.eps_null_fp32_max
        ));
    }

    // Anti-vacuity negative refutation canary MUST breach either null-space or spectral cap.
    let w_canary = w_base.add_f32(bad_canary_delta)?;
    let y_canary = w_canary.matmul_f32(k_anchor)?;
    let canary_diff = y_canary.frobenius_diff(&y_base)?;
    let canary_spectral = bad_canary_delta.spectral_norm();
    if canary_diff <= cert.eps_null_fp32_max && canary_spectral <= cert.eta_spectral_max {
        violations.push("vacuous_envelope_failed_negative_canary".to_string());
    }

    Ok(MeasuredTVGateResult {
        passed: violations.is_empty(),
        violations,
        spectral_norm,
        null_residual_frob,
        rounds_completed,
        max_round_tv,
        sum_round_tv,
        total_tv,
        chain_bound,
        n_anchors,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validates_binary32_envelope_and_negative_canary() {
        let cert = CommitEnvelopeCert::default();
        let w = MatrixF32::new(2, 2, vec![1.0, 0.0, 0.0, 1.0]).unwrap();
        let d = MatrixF32::new(2, 2, vec![0.0, 0.0, 0.0, 0.0]).unwrap();
        let k = MatrixF32::new(2, 2, vec![1.0, 0.0, 0.0, 1.0]).unwrap();
        let canary = MatrixF32::new(2, 2, vec![0.5, 0.0, 0.0, 0.5]).unwrap();

        let ok = verify_commit_envelope_numerics(
            &cert,
            &w,
            &d,
            &k,
            &canary,
            0.04,
            Some(&[0.7, 0.2, 0.1]),
            Some(&[0.6, 0.3, 0.1]),
        )
        .unwrap();
        assert!(ok.passed, "unexpected violations: {:?}", ok.violations);

        let vacuous =
            verify_commit_envelope_numerics(&cert, &w, &d, &k, &d, 0.04, None, None).unwrap();
        assert!(!vacuous.passed);
        assert!(
            vacuous
                .violations
                .iter()
                .any(|v| v == "vacuous_envelope_failed_negative_canary")
        );
    }

    #[test]
    fn checks_anytime_evalue_ville_gate() {
        let safe = verify_evalue_sequence(&[1.0, 1.2, 0.8], 0.05).unwrap();
        assert!(safe.passed);

        let alarm = verify_evalue_sequence(&[5.0, 5.0, 0.1], 0.05).unwrap();
        assert!(!alarm.passed);
        assert!(alarm.max_product >= 20.0);
    }

    #[test]
    fn drift_regime_presets_match_durer_and_validate_trajectories() {
        let rlvr = DriftRegime::Rlvr.preset();
        assert_eq!(rlvr.kl_budget_nats, 0.430336);
        assert_eq!(rlvr.per_round_tv_cap, 0.068);
        assert_eq!(rlvr.total_drift_tv_cap, 0.205);
        assert_eq!(rlvr.eta_spectral_max, 1.0);
        assert_eq!(rlvr.min_anchors, 512);
        assert_eq!(rlvr.max_rounds, 3);

        let sft = DriftRegime::Sft.preset();
        assert_eq!(sft.kl_budget_nats, 2.0);
        assert_eq!(sft.per_round_tv_cap, 0.20);
        assert_eq!(sft.total_drift_tv_cap, 0.35);
        assert_eq!(sft.eta_spectral_max, 1.0);
        assert_eq!(sft.min_anchors, 512);
        assert_eq!(sft.max_rounds, 1);

        let hybrid = DriftRegime::Hybrid.preset();
        assert_eq!(hybrid.kl_budget_nats, 2.0);
        assert_eq!(hybrid.per_round_tv_cap, 0.20);
        assert_eq!(hybrid.total_drift_tv_cap, 0.40);
        assert_eq!(hybrid.eta_spectral_max, 1.0);
        assert_eq!(hybrid.rlvr_round_tv_cap, Some(0.068));
        assert_eq!(hybrid.min_anchors, 512);
        // 1 SFT warm-start + 2 RLVR rounds = 3 total rounds (0.20 + 2 * 0.068 = 0.336 <= 0.40).
        assert_eq!(hybrid.max_rounds, 3);

        assert_eq!(DriftRegime::from_str("rlvr").unwrap(), DriftRegime::Rlvr);
        assert_eq!(DriftRegime::from_str("sft").unwrap(), DriftRegime::Sft);
        assert_eq!(
            DriftRegime::from_str("hybrid").unwrap(),
            DriftRegime::Hybrid
        );
        assert!(DriftRegime::from_str("unknown").is_err());

        // v2-tpl1-sft observation: KL 1.5475 exceeds RLVR cap (0.430336), passes SFT cap (2.0).
        let rlvr_reject = rlvr.validate_trajectory(1.5475, &[0.1329], 0.1329).unwrap();
        assert!(!rlvr_reject.passed);
        assert!(
            rlvr_reject
                .violations
                .iter()
                .any(|v| v.starts_with("regime_kl_exceeded:rlvr"))
        );

        let sft_accept = sft.validate_trajectory(1.5475, &[0.1329], 0.1329).unwrap();
        assert!(
            sft_accept.passed,
            "unexpected violations: {:?}",
            sft_accept.violations
        );

        // Hybrid: 1 SFT warm-start (0.20) + 2 RLVR rounds (0.068 each) => 0.336 <= 0.40.
        let hybrid_ok = hybrid
            .validate_trajectory(1.5475, &[0.20, 0.068, 0.068], 0.336)
            .unwrap();
        assert!(
            hybrid_ok.passed,
            "unexpected violations: {:?}",
            hybrid_ok.violations
        );

        let hybrid_rlvr_bad = hybrid
            .validate_trajectory(1.5475, &[0.20, 0.09], 0.29)
            .unwrap();
        assert!(!hybrid_rlvr_bad.passed);
        assert!(
            hybrid_rlvr_bad
                .violations
                .iter()
                .any(|v| v.starts_with("hybrid_rlvr_tv_exceeded"))
        );

        let hybrid_rounds_bad = hybrid
            .validate_trajectory(1.5475, &[0.10, 0.05, 0.05, 0.05], 0.25)
            .unwrap();
        assert!(!hybrid_rounds_bad.passed);
        assert!(
            hybrid_rounds_bad
                .violations
                .iter()
                .any(|v| v.starts_with("max_rounds_exceeded:hybrid"))
        );
    }
}
