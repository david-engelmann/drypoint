use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use serde::{Deserialize, Serialize};

use crate::error::DrypointError;
use crate::lexer::{AuditPolicy, audit_lean_source};

/// Indexed Lean v4.36.0 / Mathlib / FloatLib / LeanCert / TorchLean premise entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PremiseEntry {
    pub name: String,
    pub module: String,
    pub signature: String,
    pub tags: Vec<String>,
}

/// Local Loogle premise index with Lean 4.9 -> v4.36.0 lemma drift remapping.
#[derive(Debug, Clone)]
pub struct LoogleIndex {
    entries: Vec<PremiseEntry>,
}

impl Default for LoogleIndex {
    fn default() -> Self {
        Self {
            entries: vec![
                PremiseEntry {
                    name: "Drypoint.MultiLayerLipschitz.residual_product_ge_one".to_string(),
                    module: "Drypoint.MultiLayerLipschitz".to_string(),
                    signature: "Composite residual Lipschitz lower bound >= 1".to_string(),
                    tags: vec!["lipschitz", "residual", "composition", "bound"]
                        .into_iter()
                        .map(ToString::to_string)
                        .collect(),
                },
                PremiseEntry {
                    name: "Drypoint.AnytimeEValue.ville_finite_horizon".to_string(),
                    module: "Drypoint.AnytimeEValue".to_string(),
                    signature: "Finite-horizon Ville inequality for stopped supermartingales"
                        .to_string(),
                    tags: vec!["ville", "evalue", "supermartingale", "anytime"]
                        .into_iter()
                        .map(ToString::to_string)
                        .collect(),
                },
                PremiseEntry {
                    name: "FloatLib.Floats.float_decide".to_string(),
                    module: "FloatLib".to_string(),
                    signature: "Kernel-evaluated Binary32/Binary64 decision tactic".to_string(),
                    tags: vec!["float", "binary32", "fp32", "rounding"]
                        .into_iter()
                        .map(ToString::to_string)
                        .collect(),
                },
                PremiseEntry {
                    name: "LeanCert.Tactic.leancert".to_string(),
                    module: "LeanCert.Tactic".to_string(),
                    signature:
                        "Interval enclosure for exp/log/softmax inequalities (trust := kernel)"
                            .to_string(),
                    tags: vec!["softmax", "kl", "exp", "log", "leancert"]
                        .into_iter()
                        .map(ToString::to_string)
                        .collect(),
                },
                PremiseEntry {
                    name: "Drypoint.TorchSSA.ssa_lowered_lip_ge_one".to_string(),
                    module: "Drypoint.TorchSSA".to_string(),
                    signature: "SSA tensor graph lowering preserves composite Lipschitz >= 1"
                        .to_string(),
                    tags: vec!["torch", "ssa", "lipschitz", "graph"]
                        .into_iter()
                        .map(ToString::to_string)
                        .collect(),
                },
            ],
        }
    }
}

impl LoogleIndex {
    /// Construct an index from custom premise entries.
    pub fn with_entries(entries: Vec<PremiseEntry>) -> Self {
        Self { entries }
    }

    /// Rank indexed v4.36.0 declarations matching whitespace-tokenized query terms.
    pub fn lookup(&self, query: &str, limit: usize) -> Vec<PremiseEntry> {
        let terms: Vec<String> = query
            .split_whitespace()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_lowercase)
            .collect();
        if terms.is_empty() {
            return self.entries.iter().take(limit).cloned().collect();
        }
        let mut scored: Vec<(usize, &PremiseEntry)> = self
            .entries
            .iter()
            .filter_map(|entry| {
                let haystack = format!(
                    "{} {} {} {}",
                    entry.name.to_lowercase(),
                    entry.module.to_lowercase(),
                    entry.signature.to_lowercase(),
                    entry.tags.join(" ").to_lowercase()
                );
                let score = terms
                    .iter()
                    .filter(|t| haystack.contains(t.as_str()))
                    .count();
                (score > 0).then_some((score, entry))
            })
            .collect();
        scored.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.name.cmp(&b.1.name)));
        scored
            .into_iter()
            .take(limit)
            .map(|(_, e)| e.clone())
            .collect()
    }

    /// Translate legacy Lean 4.9.0-rc1 identifiers (e.g. emitted by Goedel-Prover-V2) to v4.36.0.
    pub fn remap_legacy_lemma<'a>(&self, name: &'a str) -> &'a str {
        match name {
            "Real.exp_le_one_of_nonpos" => "Real.exp_le_one_iff.mpr",
            "norm_num_eval" => "norm_num",
            "MeasureTheory.Submartingale.ae_tendsto_limitProcess" => {
                "MeasureTheory.Supermartingale.ae_tendsto"
            }
            _ => name,
        }
    }

    /// Rewrite known drifted lemma names inside a tactic script.
    pub fn remap_script(&self, script: &str) -> String {
        let mut out = script.to_string();
        for legacy in [
            "Real.exp_le_one_of_nonpos",
            "norm_num_eval",
            "MeasureTheory.Submartingale.ae_tendsto_limitProcess",
        ] {
            if out.contains(legacy) {
                out = out.replace(legacy, self.remap_legacy_lemma(legacy));
            }
        }
        out
    }
}

/// Wire request sent to a local `Pantograph` REPL subprocess (`stdin` JSON line).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PantographRequest {
    pub cmd: String,
    pub payload: serde_json::Value,
}

/// Wire response returned by a `Pantograph` REPL subprocess (`stdout` JSON line).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PantographResponse {
    pub error: Option<String>,
    #[serde(default)]
    pub units: Vec<serde_json::Value>,
}

/// Environment hook checking candidate tactic scripts in Lean 4.36.0.
pub trait TacticEnv {
    fn check_proof(
        &self,
        theorem_name: &str,
        proof_script: &str,
    ) -> Result<(bool, Option<String>), DrypointError>;
}

/// Neural prover hook implemented by Goedel-Prover-V2-8B/32B or deterministic MCTS generators.
pub trait ProverBackend {
    fn propose_tactics(
        &self,
        goal: &str,
        premises: &[String],
        compiler_feedback: Option<&str>,
    ) -> Result<Vec<String>, DrypointError>;
}

/// Subprocess `Pantograph` tactic environment adapter.
#[derive(Debug, Clone)]
pub struct SubprocessPantographEnv {
    pub pantograph_bin: PathBuf,
    pub project_dir: PathBuf,
    pub imports: Vec<String>,
}

impl TacticEnv for SubprocessPantographEnv {
    fn check_proof(
        &self,
        _theorem_name: &str,
        proof_script: &str,
    ) -> Result<(bool, Option<String>), DrypointError> {
        let static_res = audit_lean_source(proof_script, &AuditPolicy::default());
        if !static_res.passed {
            return Ok((
                false,
                Some(format!(
                    "static_gate_rejected:{}",
                    static_res.violations.join(",")
                )),
            ));
        }

        let mut child = Command::new(&self.pantograph_bin)
            .args(&self.imports)
            .current_dir(&self.project_dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| {
                DrypointError::ProverBackend(format!("failed to spawn Pantograph: {e}"))
            })?;

        let req = PantographRequest {
            cmd: "load_sorry".to_string(),
            payload: serde_json::json!({ "source": proof_script }),
        };
        if let Some(mut stdin) = child.stdin.take() {
            let line = format!("{}\n", serde_json::to_string(&req)?);
            stdin.write_all(line.as_bytes())?;
        }
        let out = child.wait_with_output()?;
        if !out.status.success() {
            return Ok((
                false,
                Some(String::from_utf8_lossy(&out.stderr).trim().to_string()),
            ));
        }
        let resp: PantographResponse = serde_json::from_slice(&out.stdout)?;
        if let Some(err) = resp.error {
            return Ok((false, Some(err)));
        }
        Ok((true, None))
    }
}

/// Configuration for compiler-guided MCTS proof search (5-round error repair by default).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MctsSearchConfig {
    pub max_repair_rounds: usize,
    pub premise_limit: usize,
    pub audit_policy: AuditPolicy,
}

impl Default for MctsSearchConfig {
    fn default() -> Self {
        Self {
            max_repair_rounds: 5,
            premise_limit: 5,
            audit_policy: AuditPolicy::default(),
        }
    }
}

/// Result of MCTS + compiler-error-repair search over a non-template proof obligation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofSearchResult {
    pub proved: bool,
    pub proof_script: Option<String>,
    pub rounds_used: usize,
    pub tactic_trace: Vec<String>,
    pub last_error: Option<String>,
}

/// Compiler-guided MCTS proof search pairing `LoogleIndex` lookup with static-gated `TacticEnv`.
pub struct MctsProver<P: ProverBackend, E: TacticEnv> {
    pub prover: P,
    pub lean_env: E,
    pub loogle: LoogleIndex,
    pub config: MctsSearchConfig,
}

impl<P: ProverBackend, E: TacticEnv> MctsProver<P, E> {
    /// Run up to `config.max_repair_rounds` compiler-feedback synthesis rounds.
    pub fn search(
        &self,
        theorem_name: &str,
        goal: &str,
    ) -> Result<ProofSearchResult, DrypointError> {
        if self.config.max_repair_rounds == 0 {
            return Err(DrypointError::InvalidInput(
                "max_repair_rounds must be >= 1".to_string(),
            ));
        }

        let premises: Vec<String> = self
            .loogle
            .lookup(goal, self.config.premise_limit)
            .into_iter()
            .map(|e| e.name)
            .collect();

        let mut feedback: Option<String> = None;
        let mut trace = Vec::new();

        for round in 1..=self.config.max_repair_rounds {
            let candidates = self
                .prover
                .propose_tactics(goal, &premises, feedback.as_deref())?;
            for raw in candidates {
                let remapped = self.loogle.remap_script(&raw);
                let audit = audit_lean_source(&remapped, &self.config.audit_policy);
                if !audit.passed {
                    let msg = format!("static_gate_rejected:{}", audit.violations.join(","));
                    trace.push(msg.clone());
                    feedback = Some(msg);
                    continue;
                }

                trace.push(remapped.clone());
                let (ok, err) = self.lean_env.check_proof(theorem_name, &remapped)?;
                if ok {
                    return Ok(ProofSearchResult {
                        proved: true,
                        proof_script: Some(remapped),
                        rounds_used: round,
                        tactic_trace: trace,
                        last_error: None,
                    });
                }
                feedback = err.or_else(|| Some("unknown Lean kernel error".to_string()));
            }
        }

        Ok(ProofSearchResult {
            proved: false,
            proof_script: None,
            rounds_used: self.config.max_repair_rounds,
            tactic_trace: trace,
            last_error: feedback,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    struct MockProver {
        step: Cell<usize>,
    }

    impl ProverBackend for MockProver {
        fn propose_tactics(
            &self,
            _goal: &str,
            _premises: &[String],
            _feedback: Option<&str>,
        ) -> Result<Vec<String>, DrypointError> {
            let cur = self.step.get();
            self.step.set(cur + 1);
            if cur == 0 {
                Ok(vec!["theorem t : True := by sorry".to_string()])
            } else {
                Ok(vec!["theorem t : True := by exact True.intro".to_string()])
            }
        }
    }

    struct MockEnv;
    impl TacticEnv for MockEnv {
        fn check_proof(
            &self,
            _theorem_name: &str,
            proof_script: &str,
        ) -> Result<(bool, Option<String>), DrypointError> {
            Ok((proof_script.contains("True.intro"), None))
        }
    }

    #[test]
    fn repairs_from_static_gate_rejection_within_five_rounds() {
        let engine = MctsProver {
            prover: MockProver { step: Cell::new(0) },
            lean_env: MockEnv,
            loogle: LoogleIndex::default(),
            config: MctsSearchConfig::default(),
        };
        let res = engine.search("t", "evalue ville supermartingale").unwrap();
        assert!(res.proved);
        assert_eq!(res.rounds_used, 2);
        assert!(res.tactic_trace[0].contains("static_gate_rejected"));
    }
}
