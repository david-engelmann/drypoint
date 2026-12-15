use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::str::FromStr;

use serde::{Deserialize, Serialize};

use crate::error::DrypointError;
use crate::lexer::StaticAuditResult;

/// Strictly permitted Lean 4 standard axioms.
pub const PERMITTED_AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];

/// Forbidden compiler/placeholder axioms.
pub const FORBIDDEN_AXIOMS: [&str; 4] = [
    "sorryAx",
    "Lean.trustCompiler",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
];

/// Full 5-kernel paranoid replay suite.
pub const PARANOID_KERNELS: [&str; 5] = [
    "lean4_official",
    "nanoda",
    "lean4lean",
    "con-leche",
    "con-ron",
];

/// Supported Lean 4 kernel verifiers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum KernelKind {
    #[serde(rename = "lean4_official")]
    Lean4Official,
    #[serde(rename = "nanoda")]
    Nanoda,
    #[serde(rename = "lean4lean")]
    Lean4Lean,
    #[serde(rename = "con-leche")]
    ConLeche,
    #[serde(rename = "con-ron")]
    ConRon,
}

impl KernelKind {
    /// Canonical config string identifier for this kernel.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Lean4Official => "lean4_official",
            Self::Nanoda => "nanoda",
            Self::Lean4Lean => "lean4lean",
            Self::ConLeche => "con-leche",
            Self::ConRon => "con-ron",
        }
    }
}

impl FromStr for KernelKind {
    type Err = DrypointError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim() {
            "lean4_official" => Ok(Self::Lean4Official),
            "nanoda" => Ok(Self::Nanoda),
            "lean4lean" => Ok(Self::Lean4Lean),
            "con-leche" => Ok(Self::ConLeche),
            "con-ron" => Ok(Self::ConRon),
            other => Err(DrypointError::ComparatorAudit(format!(
                "unknown kernel name '{other}'"
            ))),
        }
    }
}

/// Kernel verification policy profile.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum VerificationProfile {
    /// Requires all 5 independent kernels (`lean4_official`, `nanoda`, `lean4lean`, `con-leche`, `con-ron`).
    Paranoid,
    /// Single-kernel development/CI profile requiring `lean4_official` plus strict 3-axiom allowlist.
    OfficialOnly,
}

impl VerificationProfile {
    /// Return the required kernel list for this profile.
    pub fn required_kernels(self) -> Vec<KernelKind> {
        match self {
            Self::Paranoid => vec![
                KernelKind::Lean4Official,
                KernelKind::Nanoda,
                KernelKind::Lean4Lean,
                KernelKind::ConLeche,
                KernelKind::ConRon,
            ],
            Self::OfficialOnly => vec![KernelKind::Lean4Official],
        }
    }
}

/// Parsed representation of `comparator.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ComparatorConfig {
    pub lean_version: Option<String>,
    pub challenge_module: Option<String>,
    pub solution_module: Option<String>,
    pub paranoid: Option<bool>,
    pub permitted_axioms: Option<Vec<String>>,
    pub forbidden_axioms: Option<Vec<String>>,
    pub kernels: Option<Vec<String>>,
}

/// Audit raw `comparator.json` text against strict axiom allowlist and kernel profile requirements.
pub fn audit_comparator_json(
    raw: &str,
    profile: VerificationProfile,
) -> Result<StaticAuditResult, DrypointError> {
    let cfg: ComparatorConfig = serde_json::from_str(raw)?;
    let mut violations = Vec::new();

    if cfg.paranoid != Some(true) {
        violations.push("paranoid_mode_disabled".to_string());
    }

    if let Some(ver) = &cfg.lean_version
        && ver != "leanprover/lean4:v4.36.0"
    {
        violations.push(format!("unexpected_lean_version:{ver}"));
    }

    let permitted: BTreeSet<String> = cfg
        .permitted_axioms
        .unwrap_or_default()
        .into_iter()
        .collect();
    let expected_permitted: BTreeSet<String> =
        PERMITTED_AXIOMS.iter().map(|s| (*s).to_string()).collect();
    if permitted != expected_permitted {
        violations.push(format!(
            "unexpected_permitted_axioms:{:?}",
            permitted.into_iter().collect::<Vec<_>>()
        ));
    }

    let forbidden: BTreeSet<String> = cfg
        .forbidden_axioms
        .unwrap_or_default()
        .into_iter()
        .collect();
    for required_ban in FORBIDDEN_AXIOMS {
        if !forbidden.contains(required_ban) {
            violations.push(format!("missing_forbidden_axiom:{required_ban}"));
        }
    }

    let configured_kernels = cfg.kernels.unwrap_or_default();
    let configured_set: BTreeSet<String> = configured_kernels.iter().cloned().collect();
    let expected: Vec<String> = profile
        .required_kernels()
        .into_iter()
        .map(|k| k.as_str().to_string())
        .collect();

    for req_k in &expected {
        if !configured_set.contains(req_k) {
            violations.push(format!("missing_required_kernel:{req_k}"));
        }
    }
    for k in &configured_kernels {
        if KernelKind::from_str(k).is_err() {
            violations.push(format!("unknown_kernel:{k}"));
        }
    }

    Ok(StaticAuditResult {
        passed: violations.is_empty(),
        violations,
        token_count: configured_kernels.len(),
    })
}

/// Read and audit `comparator.json` from disk.
pub fn audit_comparator_config(
    config_path: &Path,
    profile: VerificationProfile,
) -> Result<StaticAuditResult, DrypointError> {
    if !config_path.is_file() {
        return Err(DrypointError::NotFound(format!(
            "comparator config not found: {}",
            config_path.display()
        )));
    }
    let raw = fs::read_to_string(config_path)?;
    audit_comparator_json(&raw, profile)
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn audits_paranoid_and_official_only_configs() {
        let dir = tempdir().unwrap();
        let cfg = dir.path().join("comparator.json");
        fs::write(
            &cfg,
            r#"{
              "lean_version": "leanprover/lean4:v4.36.0",
              "paranoid": true,
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "forbidden_axioms": ["sorryAx", "Lean.trustCompiler", "Lean.ofReduceBool", "Lean.ofReduceNat"],
              "kernels": ["lean4_official", "nanoda", "lean4lean", "con-leche", "con-ron"]
            }"#,
        )
        .unwrap();
        assert!(
            audit_comparator_config(&cfg, VerificationProfile::Paranoid)
                .unwrap()
                .passed
        );

        let official_only = r#"{
          "lean_version": "leanprover/lean4:v4.36.0",
          "paranoid": true,
          "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
          "forbidden_axioms": ["sorryAx", "Lean.trustCompiler", "Lean.ofReduceBool", "Lean.ofReduceNat"],
          "kernels": ["lean4_official"]
        }"#;
        assert!(
            audit_comparator_json(official_only, VerificationProfile::OfficialOnly)
                .unwrap()
                .passed
        );
        assert!(
            !audit_comparator_json(official_only, VerificationProfile::Paranoid)
                .unwrap()
                .passed
        );
    }
}
