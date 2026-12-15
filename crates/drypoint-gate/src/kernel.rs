use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use serde::{Deserialize, Serialize};
use serde_json::json;

use crate::attestation::blake3_hex;
use crate::comparator::{
    FORBIDDEN_AXIOMS, KernelKind, PERMITTED_AXIOMS, VerificationProfile, audit_comparator_config,
};
use crate::error::DrypointError;
use crate::lexer::{AuditPolicy, audit_lean_source};
use crate::sandbox::{
    BwrapCommandSpec, ConfinementMode, find_binary_on_path, verify_strict_confinement_ready,
};

/// Paths to Lean 4 and external verifier kernel binaries.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelBinaryPaths {
    pub lake: Option<PathBuf>,
    pub lean4lean: Option<PathBuf>,
    pub con_leche: Option<PathBuf>,
    pub con_ron: Option<PathBuf>,
    pub nanoda: Option<PathBuf>,
    pub lean4export: Option<PathBuf>,
    pub bwrap: Option<PathBuf>,
}

impl KernelBinaryPaths {
    /// Discover kernel tools from explicit overrides, `PATH`, and `$HOME/.elan/bin`.
    pub fn discover() -> Self {
        let lake = find_binary_on_path("lake").or_else(|| {
            std::env::var_os("HOME")
                .map(PathBuf::from)
                .map(|h| h.join(".elan/bin/lake"))
                .filter(|p| p.is_file())
        });
        Self {
            lake,
            lean4lean: find_binary_on_path("lean4lean"),
            con_leche: find_binary_on_path("con-leche"),
            con_ron: find_binary_on_path("con-ron"),
            nanoda: find_binary_on_path("nanoda_bin").or_else(|| find_binary_on_path("nanoda")),
            lean4export: find_binary_on_path("lean4export"),
            bwrap: find_binary_on_path("bwrap"),
        }
    }
}

/// Verdict emitted by a single Lean 4 verification kernel.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelVerdict {
    pub kernel: KernelKind,
    pub passed: bool,
    pub elapsed_ms: u64,
    pub axioms_observed: BTreeMap<String, Vec<String>>,
    pub detail: String,
}

/// Input parameters for running `--paranoid` multi-kernel verification.
#[derive(Debug, Clone)]
pub struct ParanoidRunConfig {
    pub project_dir: PathBuf,
    pub comparator_path: PathBuf,
    pub solution_path: PathBuf,
    pub challenge_path: Option<PathBuf>,
    pub challenge_module: String,
    pub solution_module: String,
    pub theorems: Vec<String>,
    pub canary_theorem: Option<String>,
    pub profile: VerificationProfile,
    pub confinement: ConfinementMode,
    pub audit_policy: AuditPolicy,
    pub binaries: KernelBinaryPaths,
}

/// Full report emitted by `run_paranoid_verification`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParanoidReport {
    pub lean_version: String,
    pub profile: VerificationProfile,
    pub confinement: ConfinementMode,
    pub comparator_blake3: String,
    pub solution_blake3: String,
    pub challenge_blake3: Option<String>,
    pub static_violations: Vec<String>,
    pub comparator_violations: Vec<String>,
    pub canary_verified: bool,
    pub axioms_union: Vec<String>,
    pub verdicts: Vec<KernelVerdict>,
    pub passed: bool,
}

/// Parse `#print axioms <thm>` output from `lean`, including wrapped multi-line `[...]` lists,
/// enforcing every expected theorem is present and depends exclusively on `PERMITTED_AXIOMS`
/// with zero `FORBIDDEN_AXIOMS`.
pub fn parse_print_axioms_output(
    stdout: &str,
    expected_theorems: &[String],
) -> Result<BTreeMap<String, Vec<String>>, DrypointError> {
    let mut found: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let permitted: BTreeSet<&str> = PERMITTED_AXIOMS.iter().copied().collect();
    let forbidden: BTreeSet<&str> = FORBIDDEN_AXIOMS.iter().copied().collect();

    let mut lines = stdout.lines().peekable();
    while let Some(raw_line) = lines.next() {
        let line = raw_line.trim();
        if let Some(rest) = line.strip_prefix('\'')
            && let Some((thm, tail)) = rest.split_once('\'')
        {
            let tail_trimmed = tail.trim();
            if tail_trimmed == "does not depend on any axioms" {
                found.insert(thm.to_string(), Vec::new());
            } else if let Some(list_part) = tail_trimmed.strip_prefix("depends on axioms:") {
                let mut combined = list_part.trim().to_string();
                while !combined.contains(']') {
                    let Some(next_line) = lines.next() else {
                        return Err(DrypointError::KernelVerificationFailed {
                            kernel: "lean4_official".to_string(),
                            detail: format!("unterminated axiom list for theorem '{thm}'"),
                        });
                    };
                    combined.push(' ');
                    combined.push_str(next_line.trim());
                }
                let inner = combined
                    .trim()
                    .trim_start_matches('[')
                    .trim_end_matches(']');
                let axioms: Vec<String> = inner
                    .split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(ToString::to_string)
                    .collect();
                for ax in &axioms {
                    if forbidden.contains(ax.as_str()) || !permitted.contains(ax.as_str()) {
                        return Err(DrypointError::KernelVerificationFailed {
                            kernel: "lean4_official".to_string(),
                            detail: format!("theorem '{thm}' uses disallowed axiom '{ax}'"),
                        });
                    }
                }
                found.insert(thm.to_string(), axioms);
            }
        }
    }

    let missing: Vec<&str> = expected_theorems
        .iter()
        .map(String::as_str)
        .filter(|thm| !found.contains_key(*thm))
        .collect();
    if !missing.is_empty() {
        return Err(DrypointError::KernelVerificationFailed {
            kernel: "lean4_official".to_string(),
            detail: format!("missing #print axioms output for theorem(s): {missing:?}"),
        });
    }

    Ok(found)
}

fn build_subcommand(
    cfg: &ParanoidRunConfig,
    program: &Path,
    args: &[String],
    extra_rw: &[PathBuf],
) -> Result<Command, DrypointError> {
    match cfg.confinement {
        ConfinementMode::DevUnconfined => {
            let mut cmd = Command::new(program);
            cmd.args(args).current_dir(&cfg.project_dir);
            if let Some(lake_path) = &cfg.binaries.lake
                && let Some(parent) = lake_path.parent()
            {
                let cur_path = std::env::var_os("PATH").unwrap_or_default();
                let mut paths = vec![parent.to_path_buf()];
                paths.extend(std::env::split_paths(&cur_path));
                if let Ok(joined) = std::env::join_paths(paths) {
                    cmd.env("PATH", joined);
                }
            }
            Ok(cmd)
        }
        ConfinementMode::StrictLinux => {
            verify_strict_confinement_ready()?;
            let bwrap = cfg
                .binaries
                .bwrap
                .clone()
                .or_else(|| find_binary_on_path("bwrap"))
                .ok_or_else(|| {
                    DrypointError::NotFound("bwrap executable not found on PATH".to_string())
                })?;

            let mut ro_binds = vec![
                (PathBuf::from("/usr"), PathBuf::from("/usr")),
                (cfg.project_dir.clone(), cfg.project_dir.clone()),
            ];
            for sys_dir in ["/bin", "/lib", "/lib64"] {
                let p = PathBuf::from(sys_dir);
                if p.exists() {
                    ro_binds.push((p.clone(), p));
                }
            }
            if let Some(lake_path) = &cfg.binaries.lake
                && let Some(elan_bin) = lake_path.parent()
            {
                ro_binds.push((elan_bin.to_path_buf(), elan_bin.to_path_buf()));
                if let Some(elan_root) = elan_bin.parent() {
                    ro_binds.push((elan_root.to_path_buf(), elan_root.to_path_buf()));
                }
            }

            let rw_binds: Vec<(PathBuf, PathBuf)> =
                extra_rw.iter().map(|p| (p.clone(), p.clone())).collect();
            let mut env_vars = Vec::new();
            if let Some(lake_path) = &cfg.binaries.lake
                && let Some(parent) = lake_path.parent()
            {
                env_vars.push((
                    "PATH".to_string(),
                    format!("{}:/usr/bin:/bin", parent.display()),
                ));
            }
            let mut full_cmd = vec![program.display().to_string()];
            full_cmd.extend(args.iter().cloned());

            let spec = BwrapCommandSpec {
                ro_binds,
                rw_binds,
                env_vars,
                chdir: cfg.project_dir.clone(),
                command: full_cmd,
            };
            let mut cmd = Command::new(bwrap);
            cmd.args(spec.build_args());
            Ok(cmd)
        }
    }
}

/// Build strict `nanoda_lib` JSON configuration enforcing the 3 standard axioms.
pub fn render_nanoda_config_json(export_file: &Path) -> serde_json::Value {
    json!({
        "export_file_path": export_file.display().to_string(),
        "use_stdin": false,
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true
    })
}

fn run_lean4_official(
    cfg: &ParanoidRunConfig,
    solution_src: &str,
    expected_theorems: &[String],
) -> Result<KernelVerdict, DrypointError> {
    let started = Instant::now();
    let lake_bin = cfg.binaries.lake.as_deref().ok_or_else(|| {
        DrypointError::NotFound("lake binary not found on PATH or ~/.elan/bin/lake".to_string())
    })?;

    let mut check_src = solution_src.to_string();
    if !check_src.ends_with('\n') {
        check_src.push('\n');
    }
    for thm in expected_theorems {
        check_src.push_str(&format!("#print axioms {thm}\n"));
    }

    let tmp_dir = tempfile::tempdir_in(&cfg.project_dir)?;
    let tmp_file = tmp_dir.path().join("DrypointParanoidCheck.lean");
    fs::write(&tmp_file, check_src.as_bytes())?;

    let args = vec![
        "env".to_string(),
        "lean".to_string(),
        tmp_file.display().to_string(),
    ];
    let mut cmd = build_subcommand(cfg, lake_bin, &args, &[tmp_dir.path().to_path_buf()])?;
    let out = cmd.output()?;
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    let combined = format!("{stdout}\n{stderr}");

    if !out.status.success() {
        return Err(DrypointError::KernelVerificationFailed {
            kernel: "lean4_official".to_string(),
            detail: combined.trim().to_string(),
        });
    }
    if combined.contains("declaration uses 'sorry'") || combined.contains("sorryAx") {
        return Err(DrypointError::KernelVerificationFailed {
            kernel: "lean4_official".to_string(),
            detail: "official Lean kernel reported sorry placeholder".to_string(),
        });
    }

    let axioms_observed = parse_print_axioms_output(&stdout, expected_theorems)?;
    Ok(KernelVerdict {
        kernel: KernelKind::Lean4Official,
        passed: true,
        elapsed_ms: started.elapsed().as_millis() as u64,
        axioms_observed,
        detail: format!("verified {} theorem(s) cleanly", expected_theorems.len()),
    })
}

fn run_external_olean_kernel(
    cfg: &ParanoidRunConfig,
    kernel: KernelKind,
    bin_path: Option<&Path>,
) -> Result<KernelVerdict, DrypointError> {
    let started = Instant::now();
    let bin = bin_path.ok_or_else(|| {
        DrypointError::NotFound(format!(
            "kernel binary for '{}' not found on PATH",
            kernel.as_str()
        ))
    })?;
    let lake_bin = cfg.binaries.lake.as_deref().ok_or_else(|| {
        DrypointError::NotFound("lake binary not found for setting LEAN_PATH".to_string())
    })?;

    let args = match kernel {
        KernelKind::Lean4Lean => vec![
            "env".to_string(),
            bin.display().to_string(),
            "--fresh".to_string(),
            cfg.solution_module.clone(),
        ],
        KernelKind::ConLeche | KernelKind::ConRon => {
            let olean_root = cfg.project_dir.join(".lake/build/lib/lean");
            vec![
                "env".to_string(),
                bin.display().to_string(),
                "--olean".to_string(),
                "--compare".to_string(),
                format!("--trusted-search-path={}", olean_root.display()),
                format!("--search-path={}", olean_root.display()),
                "--".to_string(),
                cfg.challenge_module.clone(),
                cfg.solution_module.clone(),
            ]
        }
        KernelKind::Nanoda => {
            let export_bin = cfg.binaries.lean4export.as_deref().ok_or_else(|| {
                DrypointError::NotFound("lean4export binary required for nanoda kernel".to_string())
            })?;
            let tmp_dir = tempfile::tempdir_in(&cfg.project_dir)?;
            let export_path = tmp_dir.path().join("solution.export");
            let cfg_path = tmp_dir.path().join("nanoda_config.json");
            let exp_args = vec![
                "env".to_string(),
                export_bin.display().to_string(),
                cfg.solution_module.clone(),
            ];
            let mut exp_cmd =
                build_subcommand(cfg, lake_bin, &exp_args, &[tmp_dir.path().to_path_buf()])?;
            let exp_out = exp_cmd.output()?;
            if !exp_out.status.success() {
                return Err(DrypointError::KernelVerificationFailed {
                    kernel: "nanoda".to_string(),
                    detail: String::from_utf8_lossy(&exp_out.stderr).trim().to_string(),
                });
            }
            fs::write(&export_path, &exp_out.stdout)?;
            let nanoda_cfg = render_nanoda_config_json(&export_path);
            fs::write(&cfg_path, serde_json::to_vec_pretty(&nanoda_cfg)?)?;

            let mut nanoda_cmd = build_subcommand(
                cfg,
                bin,
                &[cfg_path.display().to_string()],
                &[tmp_dir.path().to_path_buf()],
            )?;
            let nanoda_out = nanoda_cmd.output()?;
            if !nanoda_out.status.success() {
                return Err(DrypointError::KernelVerificationFailed {
                    kernel: "nanoda".to_string(),
                    detail: String::from_utf8_lossy(&nanoda_out.stderr)
                        .trim()
                        .to_string(),
                });
            }
            return Ok(KernelVerdict {
                kernel: KernelKind::Nanoda,
                passed: true,
                elapsed_ms: started.elapsed().as_millis() as u64,
                axioms_observed: BTreeMap::new(),
                detail: "nanoda checked lean4export stream under strict 3-axiom allowlist"
                    .to_string(),
            });
        }
        KernelKind::Lean4Official => unreachable!("handled by run_lean4_official"),
    };

    let mut cmd = build_subcommand(cfg, lake_bin, &args, &[])?;
    let out = cmd.output()?;
    if !out.status.success() {
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        return Err(DrypointError::KernelVerificationFailed {
            kernel: kernel.as_str().to_string(),
            detail: combined.trim().to_string(),
        });
    }

    Ok(KernelVerdict {
        kernel,
        passed: true,
        elapsed_ms: started.elapsed().as_millis() as u64,
        axioms_observed: BTreeMap::new(),
        detail: format!("{} replay passed", kernel.as_str()),
    })
}

/// Execute static gating, comparator auditing, anti-vacuity canary checks, and confined multi-kernel replay.
pub fn run_paranoid_verification(cfg: &ParanoidRunConfig) -> Result<ParanoidReport, DrypointError> {
    if !cfg.project_dir.is_dir() {
        return Err(DrypointError::NotFound(format!(
            "Lean project directory not found: {}",
            cfg.project_dir.display()
        )));
    }
    if !cfg.solution_path.is_file() {
        return Err(DrypointError::NotFound(format!(
            "Solution Lean file not found: {}",
            cfg.solution_path.display()
        )));
    }

    let comp_audit = audit_comparator_config(&cfg.comparator_path, cfg.profile)?;
    if !comp_audit.passed {
        return Err(DrypointError::ComparatorAudit(
            comp_audit.violations.join(", "),
        ));
    }
    let comparator_blake3 = blake3_hex(&fs::read(&cfg.comparator_path)?);

    let solution_src = fs::read_to_string(&cfg.solution_path)?;
    let static_audit = audit_lean_source(&solution_src, &cfg.audit_policy);
    if !static_audit.passed {
        return Err(DrypointError::StaticGate(
            static_audit.violations.join(", "),
        ));
    }
    let solution_blake3 = blake3_hex(solution_src.as_bytes());

    let challenge_blake3 = match &cfg.challenge_path {
        Some(p) => {
            if !p.is_file() {
                return Err(DrypointError::NotFound(format!(
                    "Challenge Lean file not found: {}",
                    p.display()
                )));
            }
            let ch_src = fs::read_to_string(p)?;
            let ch_audit = audit_lean_source(&ch_src, &cfg.audit_policy);
            if !ch_audit.passed {
                return Err(DrypointError::StaticGate(format!(
                    "Challenge failed static gate: {}",
                    ch_audit.violations.join(", ")
                )));
            }
            Some(blake3_hex(ch_src.as_bytes()))
        }
        None => None,
    };

    let mut expected_theorems = cfg.theorems.clone();
    if let Some(canary) = &cfg.canary_theorem
        && !expected_theorems.iter().any(|t| t == canary)
    {
        expected_theorems.push(canary.clone());
    }
    if expected_theorems.is_empty() {
        return Err(DrypointError::InvalidInput(
            "at least one expected theorem or canary theorem must be specified".to_string(),
        ));
    }

    let mut verdicts = Vec::new();
    let mut axioms_set = BTreeSet::new();

    for kernel in cfg.profile.required_kernels() {
        let verdict = match kernel {
            KernelKind::Lean4Official => {
                run_lean4_official(cfg, &solution_src, &expected_theorems)?
            }
            KernelKind::Lean4Lean => {
                run_external_olean_kernel(cfg, kernel, cfg.binaries.lean4lean.as_deref())?
            }
            KernelKind::ConLeche => {
                run_external_olean_kernel(cfg, kernel, cfg.binaries.con_leche.as_deref())?
            }
            KernelKind::ConRon => {
                run_external_olean_kernel(cfg, kernel, cfg.binaries.con_ron.as_deref())?
            }
            KernelKind::Nanoda => {
                run_external_olean_kernel(cfg, kernel, cfg.binaries.nanoda.as_deref())?
            }
        };
        for axs in verdict.axioms_observed.values() {
            for ax in axs {
                axioms_set.insert(ax.clone());
            }
        }
        verdicts.push(verdict);
    }

    let canary_verified = match &cfg.canary_theorem {
        Some(canary) => verdicts.iter().any(|v| {
            v.kernel == KernelKind::Lean4Official && v.axioms_observed.contains_key(canary)
        }),
        None => true,
    };
    let passed = verdicts.iter().all(|v| v.passed) && canary_verified;

    Ok(ParanoidReport {
        lean_version: "leanprover/lean4:v4.36.0".to_string(),
        profile: cfg.profile,
        confinement: cfg.confinement,
        comparator_blake3,
        solution_blake3,
        challenge_blake3,
        static_violations: static_audit.violations,
        comparator_violations: comp_audit.violations,
        canary_verified,
        axioms_union: axioms_set.into_iter().collect(),
        verdicts,
        passed,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_print_axioms_and_rejects_disallowed_axioms() {
        let sample = "'Drypoint.Gate.reference_candidate_safe' depends on axioms: [propext, Quot.sound]\n\
                      'Drypoint.PVGStackelberg.src_reward_sign_flip' does not depend on any axioms\n";
        let expected = vec![
            "Drypoint.Gate.reference_candidate_safe".to_string(),
            "Drypoint.PVGStackelberg.src_reward_sign_flip".to_string(),
        ];
        let parsed = parse_print_axioms_output(sample, &expected).unwrap();
        assert_eq!(parsed["Drypoint.Gate.reference_candidate_safe"].len(), 2);
        assert!(parsed["Drypoint.PVGStackelberg.src_reward_sign_flip"].is_empty());

        let evil = "'Drypoint.Solution.bad' depends on axioms: [propext, sorryAx]\n";
        assert!(parse_print_axioms_output(evil, &["Drypoint.Solution.bad".to_string()]).is_err());

        let trust_compiler =
            "'Drypoint.Solution.bad2' depends on axioms: [Lean.ofReduceBool, propext]\n";
        assert!(
            parse_print_axioms_output(trust_compiler, &["Drypoint.Solution.bad2".to_string()])
                .is_err()
        );

        let multiline_clean = "'Drypoint.CoDeLoRA.unprojected_positive_overlap_exceeds_orthogonal' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n";
        let parsed_multi = parse_print_axioms_output(
            multiline_clean,
            &["Drypoint.CoDeLoRA.unprojected_positive_overlap_exceeds_orthogonal".to_string()],
        )
        .unwrap();
        assert_eq!(
            parsed_multi["Drypoint.CoDeLoRA.unprojected_positive_overlap_exceeds_orthogonal"].len(),
            3
        );

        let multiline_evil =
            "'Drypoint.Solution.wrapped' depends on axioms: [propext,\n sorryAx]\n";
        assert!(
            parse_print_axioms_output(multiline_evil, &["Drypoint.Solution.wrapped".to_string()])
                .is_err()
        );

        let missing = "'Other.thm' does not depend on any axioms\n";
        assert!(parse_print_axioms_output(missing, &expected).is_err());
    }

    #[test]
    fn nanoda_config_is_fail_closed() {
        let cfg = render_nanoda_config_json(Path::new("/tmp/out.export"));
        assert_eq!(cfg["unpermitted_axiom_hard_error"], true);
        assert_eq!(cfg["unsafe_permit_all_axioms"], false);
    }
}
