use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Mutex;
use std::time::Duration;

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

/// Local Loogle premise index with Lean 4.9 -> v4.36.0 lemma drift remapping and CLI adapter.
#[derive(Debug, Clone)]
pub struct LoogleIndex {
    entries: Vec<PremiseEntry>,
}

impl Default for LoogleIndex {
    fn default() -> Self {
        let entry = |name: &str, module: &str, signature: &str, tags: &[&str]| PremiseEntry {
            name: name.to_string(),
            module: module.to_string(),
            signature: signature.to_string(),
            tags: tags.iter().map(|s| (*s).to_string()).collect(),
        };
        Self {
            entries: vec![
                entry(
                    "Drypoint.Gate.reference_candidate_safe",
                    "Drypoint.Challenge",
                    "SafeWeightCommit DefaultEnvelope ReferenceCandidate",
                    &["envelope", "safe", "commit", "rational"],
                ),
                entry(
                    "Drypoint.Gate.reference_measured_tv_safe",
                    "Drypoint.Challenge",
                    "SafeMeasuredTVCommit DefaultMeasuredTVEnvelope ReferenceMeasuredTVCandidate",
                    &["envelope", "measured", "tv", "safe", "commit"],
                ),
                entry(
                    "Drypoint.MultiRoundEnvelope.total_tv_le_measured_chain",
                    "Drypoint.MultiRoundEnvelope",
                    "Measured per-round TV <= tau implies total TV <= n * tau",
                    &["measured", "tv", "pinsker", "multi", "round", "envelope"],
                ),
                entry(
                    "Drypoint.ModularLipschitz.finite_step_le_asymptotic",
                    "Drypoint.ModularLipschitz",
                    "Finite-step geometric decay drift <= asymptoticLogitCeiling",
                    &["lipschitz", "geometric", "decay", "logit", "drift"],
                ),
                entry(
                    "Drypoint.MultiLayerLipschitz.residual_product_ge_one",
                    "Drypoint.MultiLayerLipschitz",
                    "Composite residual Lipschitz lower bound >= 1",
                    &["lipschitz", "residual", "composition", "bound"],
                ),
                entry(
                    "Drypoint.NullSpaceFP32.fp32_within_null_eps",
                    "Drypoint.NullSpaceFP32",
                    "Binary32 unit roundoff 2^-24 < 1e-5 null-space cap",
                    &["fp32", "binary32", "nullspace", "roundoff"],
                ),
                entry(
                    "Drypoint.FastPathKL.lossless_rejection_sampling_exact",
                    "Drypoint.FastPathKL",
                    "Speculative rejection sampling recovers target p identically",
                    &["kl", "softmax", "rejection", "sampling"],
                ),
                entry(
                    "Drypoint.CoDeLoRA.harmonic_accumulation_bounded",
                    "Drypoint.CoDeLoRA",
                    "Unbounded-horizon harmonic Frobenius drift <= M",
                    &["codelora", "orthogonal", "frobenius", "harmonic"],
                ),
                entry(
                    "Drypoint.MuonOGD.muon_ogd_weak_duality",
                    "Drypoint.MuonOGD",
                    "Dual nuclear-norm bound bounds orthogonal primal objective",
                    &["muon", "ogd", "duality", "orthogonal"],
                ),
                entry(
                    "Drypoint.StiefelLanding.landing_strictly_reduces_defect",
                    "Drypoint.StiefelLanding",
                    "Stiefel landing (gamma = 1/3) strictly reduces orthogonality defect",
                    &["stiefel", "landing", "contraction", "orthogonal"],
                ),
                entry(
                    "Drypoint.PVGStackelberg.stackelberg_sound_complete_iff_equilibrium",
                    "Drypoint.PVGStackelberg",
                    "PVG Completeness and Soundness iff Stackelberg dominance",
                    &["pvg", "stackelberg", "soundness", "completeness"],
                ),
                entry(
                    "Drypoint.TinyLoRASubspace.tinylora_cauchy_schwarz",
                    "Drypoint.TinyLoRASubspace",
                    "TinyLoRA subspace perturbation Cauchy-Schwarz bound",
                    &["tinylora", "cauchy", "schwarz", "subspace"],
                ),
                entry(
                    "Drypoint.AnytimeEValue.ville_finite_horizon",
                    "Drypoint.AnytimeEValue",
                    "Finite-horizon Ville inequality for stopped supermartingales",
                    &["ville", "evalue", "supermartingale", "anytime"],
                ),
                entry(
                    "Drypoint.TorchSSA.ssa_lowered_lip_ge_one",
                    "Drypoint.TorchSSA",
                    "SSA tensor graph lowering preserves composite Lipschitz >= 1",
                    &["torch", "ssa", "lipschitz", "graph"],
                ),
                entry(
                    "Drypoint.MechanisticSafety.igs_reparam_invariant",
                    "Drypoint.MechanisticSafety",
                    "Fisher-Rao IGS quadratic form is invariant under diagonal reparameterization",
                    &["fisher", "rao", "igs", "mechanistic", "reparam", "safety"],
                ),
                entry(
                    "Drypoint.OffPolicyMasking.clipped_is_ratio_bounded",
                    "Drypoint.OffPolicyMasking",
                    "Two-sided clipped importance-sampling ratio stays inside [lo, hi]",
                    &["offpolicy", "dapo", "clip", "ratio", "speculative", "batch"],
                ),
                entry(
                    "Drypoint.SleepConsolidation.episodic_never_baked_parametrically",
                    "Drypoint.SleepConsolidation",
                    "Episodic payloads route to CAS retrieval and never parametric baking",
                    &["sleep", "consolidation", "ipo", "episodic", "routing"],
                ),
                entry(
                    "FloatLib.Floats.float_decide",
                    "FloatLib",
                    "Kernel-evaluated Binary32/Binary64 decision tactic",
                    &["float", "binary32", "fp32", "rounding"],
                ),
                entry(
                    "LeanCert.Tactic.leancert",
                    "LeanCert.Tactic",
                    "Interval enclosure for exp/log/softmax inequalities (trust := kernel)",
                    &["softmax", "kl", "exp", "log", "leancert"],
                ),
            ],
        }
    }
}

#[derive(Debug, Deserialize)]
struct LoogleJsonHit {
    name: String,
    #[serde(default)]
    module: String,
    #[serde(default, rename = "type")]
    sig_type: String,
}

#[derive(Debug, Deserialize)]
struct LoogleJsonResponse {
    #[serde(default)]
    hits: Vec<LoogleJsonHit>,
    error: Option<String>,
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

    /// Query a local `v4.36.0` `loogle --json <query>` executable.
    pub fn query_cli(
        loogle_bin: &Path,
        query: &str,
        limit: usize,
    ) -> Result<Vec<PremiseEntry>, DrypointError> {
        let out = Command::new(loogle_bin)
            .arg("--json")
            .arg(query)
            .output()
            .map_err(|e| DrypointError::ProverBackend(format!("failed to spawn loogle: {e}")))?;
        if !out.status.success() {
            return Err(DrypointError::ProverBackend(format!(
                "loogle exited {}: {}",
                out.status,
                String::from_utf8_lossy(&out.stderr).trim()
            )));
        }
        let resp: LoogleJsonResponse = serde_json::from_slice(&out.stdout)?;
        if let Some(err) = resp.error {
            return Err(DrypointError::ProverBackend(format!("loogle error: {err}")));
        }
        Ok(resp
            .hits
            .into_iter()
            .take(limit)
            .map(|h| PremiseEntry {
                name: h.name,
                module: h.module,
                signature: h.sig_type,
                tags: vec!["loogle".to_string()],
            })
            .collect())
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

/// Wire request sent to a `Pantograph` REPL subprocess (`stdin` JSON line).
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
    #[serde(default)]
    pub state_id: Option<u64>,
    #[serde(default)]
    pub goals: Vec<serde_json::Value>,
}

/// Persistent interactive `Pantograph` REPL session for And-Or MCTS goal expansion.
pub struct PantographSession {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl PantographSession {
    /// Spawn a persistent `Pantograph` REPL process inside `project_dir`.
    pub fn spawn(
        pantograph_bin: &Path,
        project_dir: &Path,
        imports: &[String],
    ) -> Result<Self, DrypointError> {
        let mut child = Command::new(pantograph_bin)
            .args(imports)
            .current_dir(project_dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| {
                DrypointError::ProverBackend(format!("failed to spawn Pantograph: {e}"))
            })?;

        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| DrypointError::ProverBackend("missing Pantograph stdin".to_string()))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| DrypointError::ProverBackend("missing Pantograph stdout".to_string()))?;
        Ok(Self {
            child,
            stdin,
            stdout: BufReader::new(stdout),
        })
    }

    /// Send one JSON-RPC request line and read the matching JSON response line.
    pub fn call(&mut self, req: &PantographRequest) -> Result<PantographResponse, DrypointError> {
        let line = format!("{}\n", serde_json::to_string(req)?);
        self.stdin.write_all(line.as_bytes())?;
        self.stdin.flush()?;
        let mut resp_line = String::new();
        let n = self.stdout.read_line(&mut resp_line)?;
        if n == 0 {
            return Err(DrypointError::ProverBackend(
                "Pantograph REPL closed stdout unexpectedly".to_string(),
            ));
        }
        Ok(serde_json::from_str(&resp_line)?)
    }

    /// Start a goal state (`goal.start`) from a Lean expression type.
    pub fn goal_start(&mut self, expr: &str) -> Result<PantographResponse, DrypointError> {
        self.call(&PantographRequest {
            cmd: "goal.start".to_string(),
            payload: serde_json::json!({ "expr": expr }),
        })
    }

    /// Apply a tactic (`goal.tactic`) to a goal state.
    pub fn goal_tactic(
        &mut self,
        state_id: u64,
        goal_id: u64,
        tactic: &str,
    ) -> Result<PantographResponse, DrypointError> {
        self.call(&PantographRequest {
            cmd: "goal.tactic".to_string(),
            payload: serde_json::json!({
                "stateId": state_id,
                "goalId": goal_id,
                "tactic": tactic,
            }),
        })
    }

    /// Validate a complete Lean unit via `load_sorry`.
    pub fn load_sorry(&mut self, source: &str) -> Result<PantographResponse, DrypointError> {
        self.call(&PantographRequest {
            cmd: "load_sorry".to_string(),
            payload: serde_json::json!({ "source": source }),
        })
    }
}

impl Drop for PantographSession {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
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

/// Subprocess `lake env lean` tactic environment (no Pantograph installation required).
#[derive(Debug, Clone)]
pub struct SubprocessLeanEnv {
    pub lake_bin: PathBuf,
    pub project_dir: PathBuf,
}

impl TacticEnv for SubprocessLeanEnv {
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

        let tmp = tempfile::tempdir_in(&self.project_dir)?;
        let file = tmp.path().join("DrypointProveCheck.lean");
        std::fs::write(&file, proof_script.as_bytes())?;

        let out = Command::new(&self.lake_bin)
            .args(["env", "lean", &file.display().to_string()])
            .current_dir(&self.project_dir)
            .output()?;
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        if !out.status.success() || combined.contains("sorry") {
            return Ok((false, Some(combined.trim().to_string())));
        }
        Ok((true, None))
    }
}

/// Persistent `Pantograph` tactic environment adapter wrapped in a `Mutex` for reuse across rounds.
pub struct SubprocessPantographEnv {
    session: Mutex<Option<PantographSession>>,
    pub pantograph_bin: PathBuf,
    pub project_dir: PathBuf,
    pub imports: Vec<String>,
}

impl SubprocessPantographEnv {
    /// Create a lazy persistent Pantograph environment.
    pub fn new(pantograph_bin: PathBuf, project_dir: PathBuf, imports: Vec<String>) -> Self {
        Self {
            session: Mutex::new(None),
            pantograph_bin,
            project_dir,
            imports,
        }
    }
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

        let mut guard = self.session.lock().map_err(|_| {
            DrypointError::ProverBackend("Pantograph session mutex poisoned".to_string())
        })?;
        if guard.is_none() {
            *guard = Some(PantographSession::spawn(
                &self.pantograph_bin,
                &self.project_dir,
                &self.imports,
            )?);
        }
        let resp = guard
            .as_mut()
            .expect("initialized session")
            .load_sorry(proof_script)?;
        if let Some(err) = resp.error {
            return Ok((false, Some(err)));
        }
        Ok((true, None))
    }
}

/// Zero-dependency HTTP/1.1 client for local OpenAI-compatible vLLM / Goedel-Prover-V2 servers.
#[derive(Debug, Clone)]
pub struct OpenAiCompatProver {
    /// `host:port` (e.g. `127.0.0.1:8000`).
    pub host_port: String,
    /// HTTP path (defaults to `/v1/chat/completions`).
    pub path: String,
    pub model: String,
    pub api_key: Option<String>,
    pub timeout: Duration,
}

impl OpenAiCompatProver {
    /// Construct a client pointing at a local OpenAI-compatible server (`http://host:port/v1/chat/completions`).
    pub fn new(host_port: impl Into<String>, model: impl Into<String>) -> Self {
        Self {
            host_port: host_port.into(),
            path: "/v1/chat/completions".to_string(),
            model: model.into(),
            api_key: None,
            timeout: Duration::from_secs(60),
        }
    }
}

/// Extract Lean 4 code blocks (` ```lean ... ``` `) or raw response text.
pub fn extract_lean_code_blocks(content: &str) -> Vec<String> {
    let mut blocks = Vec::new();
    let mut rest = content;
    while let Some(start_idx) = rest.find("```") {
        let after_ticks = &rest[start_idx + 3..];
        let Some(nl_idx) = after_ticks.find('\n') else {
            break;
        };
        let body_start = &after_ticks[nl_idx + 1..];
        let Some(end_idx) = body_start.find("```") else {
            break;
        };
        let snippet = body_start[..end_idx].trim();
        if !snippet.is_empty() {
            blocks.push(snippet.to_string());
        }
        rest = &body_start[end_idx + 3..];
    }
    if blocks.is_empty() && !content.trim().is_empty() {
        blocks.push(content.trim().to_string());
    }
    blocks
}

impl ProverBackend for OpenAiCompatProver {
    fn propose_tactics(
        &self,
        goal: &str,
        premises: &[String],
        compiler_feedback: Option<&str>,
    ) -> Result<Vec<String>, DrypointError> {
        let prompt = format!(
            "Prove the following Lean 4.36.0 theorem without sorry, native_decide, or custom axioms.\n\
             Available Drypoint/Mathlib premises: {}\n\
             Prior compiler feedback: {}\n\
             Goal:\n{}\n\
             Return complete Lean 4 code inside a ```lean block.",
            premises.join(", "),
            compiler_feedback.unwrap_or("none"),
            goal
        );

        let body = serde_json::to_vec(&serde_json::json!({
            "model": self.model,
            "temperature": 0.2,
            "messages": [
                {"role": "system", "content": "You are an expert Lean 4.36.0 formal prover."},
                {"role": "user", "content": prompt}
            ]
        }))?;

        let mut stream = TcpStream::connect(&self.host_port).map_err(|e| {
            DrypointError::ProverBackend(format!("connect {} failed: {e}", self.host_port))
        })?;
        let _ = stream.set_read_timeout(Some(self.timeout));
        let _ = stream.set_write_timeout(Some(self.timeout));

        let mut req = format!(
            "POST {} HTTP/1.1\r\nHost: {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n",
            self.path,
            self.host_port,
            body.len()
        );
        if let Some(key) = &self.api_key {
            req.push_str(&format!("Authorization: Bearer {key}\r\n"));
        }
        req.push_str("\r\n");

        stream.write_all(req.as_bytes())?;
        stream.write_all(&body)?;
        stream.flush()?;

        let mut raw_resp = String::new();
        stream.read_to_string(&mut raw_resp)?;
        let (_head, resp_body) = raw_resp.split_once("\r\n\r\n").ok_or_else(|| {
            DrypointError::ProverBackend("malformed HTTP response from prover server".to_string())
        })?;

        let json_val: serde_json::Value = serde_json::from_str(resp_body.trim())?;
        let content = json_val
            .pointer("/choices/0/message/content")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                DrypointError::ProverBackend(format!(
                    "missing choices[0].message.content in response: {json_val}"
                ))
            })?;
        Ok(extract_lean_code_blocks(content))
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
    use std::net::TcpListener;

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

    #[test]
    fn openai_compat_prover_talks_to_loopback_http_server() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let handle = std::thread::spawn(move || {
            let (mut sock, _) = listener.accept().unwrap();
            let mut req_buf = Vec::new();
            let mut chunk = [0u8; 1024];
            while let Ok(n) = sock.read(&mut chunk) {
                if n == 0 {
                    break;
                }
                req_buf.extend_from_slice(&chunk[..n]);
                let text = String::from_utf8_lossy(&req_buf);
                if let Some((head, body_part)) = text.split_once("\r\n\r\n") {
                    let content_len = head
                        .lines()
                        .find_map(|l| l.strip_prefix("Content-Length:"))
                        .and_then(|v| v.trim().parse::<usize>().ok())
                        .unwrap_or(0);
                    if body_part.len() >= content_len {
                        break;
                    }
                }
            }
            let body = r#"{"choices":[{"message":{"content":"```lean\ntheorem ok : True := True.intro\n```"}}]}"#;
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                body.len(),
                body
            );
            sock.write_all(resp.as_bytes()).unwrap();
            sock.flush().unwrap();
            let _ = sock.shutdown(std::net::Shutdown::Both);
        });

        let client = OpenAiCompatProver::new(addr.to_string(), "Goedel-Prover-V2-8B");
        let scripts = client
            .propose_tactics("theorem ok : True", &["True.intro".to_string()], None)
            .unwrap();
        assert_eq!(scripts, vec!["theorem ok : True := True.intro"]);
        handle.join().unwrap();
    }
}
