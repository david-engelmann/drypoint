use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use clap::{Parser, Subcommand, ValueEnum};
use drypoint_gate::{
    AuditPolicy, CertificateMetrics, CommitEnvelopeCert, ConfinementMode, DURER_ATTESTATION_SCHEMA,
    DrypointError, ExternalLeanAttestation, KernelBinaryPaths, LoogleIndex, MAX_LEAN_TOKENS,
    MatrixF32, MctsProver, MctsSearchConfig, MeasuredTVCertificateMetrics, OpenAiCompatProver,
    ParanoidRunConfig, SignedWitnessAttestation, SolutionGenOptions, SubprocessLeanEnv,
    SubprocessPantographEnv, VerificationProfile, apply_landlock_ruleset, audit_comparator_config,
    audit_lean_source, generate_ed25519_signing_key, generate_measured_tv_solution_lean,
    generate_solution_lean, load_ed25519_signing_key, query_kernel_landlock_abi,
    reject_best_effort, run_paranoid_verification, run_preflight_eacces_canary,
    save_ed25519_signing_key, sign_durer_lean_attestation, sign_paranoid_attestation,
    validate_abi_version, verify_commit_envelope_numerics, verify_durer_lean_attestation,
    verify_evalue_sequence, verify_paranoid_attestation,
};
use serde::Deserialize;

#[derive(Debug, Clone, Copy, ValueEnum)]
enum ProfileArg {
    Paranoid,
    OfficialOnly,
}

impl From<ProfileArg> for VerificationProfile {
    fn from(value: ProfileArg) -> Self {
        match value {
            ProfileArg::Paranoid => Self::Paranoid,
            ProfileArg::OfficialOnly => Self::OfficialOnly,
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, ValueEnum)]
enum AttestationFormatArg {
    #[default]
    #[value(name = "drypoint-lean-paranoid-v1", alias = "drypoint-v1")]
    DrypointV1,
    #[value(name = "durer-v1", alias = "durer-lean-paranoid-v1")]
    DurerV1,
}

#[derive(Parser)]
#[command(
    name = "drypoint",
    version,
    about = "Fail-closed Lean 4.36.0 multi-kernel verifier, static gate, and Ed25519 witness signer"
)]
struct Cli {
    /// Explicitly banned flag: passing --best-effort exits immediately with code 2.
    #[arg(long = "best-effort", hide = true, global = true)]
    best_effort: bool,

    #[command(subcommand)]
    command: Option<Commands>,
}

#[derive(Subcommand)]
enum Commands {
    /// Out-of-process comment-aware static AST & token gate on a Lean 4 file.
    AuditLean {
        #[arg(long)]
        file: PathBuf,
        #[arg(long, default_value_t = MAX_LEAN_TOKENS)]
        max_tokens: usize,
        #[arg(long)]
        allow_axioms: bool,
    },
    /// Audit comparator.json for the 3 permitted axioms, compiler bans, and kernel profile.
    AuditComparator {
        #[arg(long)]
        file: PathBuf,
        #[arg(long, value_enum, default_value_t = ProfileArg::Paranoid)]
        profile: ProfileArg,
    },
    /// Verify IEEE-754 Binary32 CommitEnvelope invariants, negative canary, and optional e-values.
    VerifyEnvelope {
        #[arg(long)]
        input: PathBuf,
    },
    /// Generate a static-gate-compliant Solution.lean certificate from JSON metrics.
    GenerateSolution {
        #[arg(long)]
        metrics: PathBuf,
        #[arg(long)]
        out: Option<PathBuf>,
        #[arg(long)]
        strict_logit: bool,
        #[arg(long)]
        include_evalue: bool,
        /// Emit a measured-TV `SafeMeasuredTVCommit` + `total_tv_le_measured_chain` certificate.
        #[arg(long)]
        measured_tv: bool,
        #[arg(long, default_value = "Drypoint.Challenge")]
        challenge_module: String,
        #[arg(long, default_value = "Drypoint.Solution")]
        solution_namespace: String,
    },
    /// Run static gate, comparator audit, anti-vacuity canary, and confined multi-kernel replay.
    Check {
        #[arg(long)]
        project: PathBuf,
        #[arg(long)]
        comparator: PathBuf,
        #[arg(long)]
        solution: PathBuf,
        #[arg(long)]
        challenge: Option<PathBuf>,
        #[arg(long, default_value = "Drypoint.Challenge")]
        challenge_module: String,
        #[arg(long, default_value = "DrypointSolution")]
        solution_module: String,
        #[arg(long = "theorem", required = true)]
        theorems: Vec<String>,
        #[arg(long)]
        canary_theorem: Option<String>,
        #[arg(long)]
        compare_challenge_holes: bool,
        #[arg(long)]
        enforce_landlock: bool,
        #[arg(long)]
        paranoid: bool,
        #[arg(long)]
        official_only: bool,
        #[arg(long)]
        dev_allow_unconfined: bool,
        #[arg(long)]
        sign_key: Option<PathBuf>,
        #[arg(long, default_value = "drypoint-witness-1")]
        witness_id: String,
        #[arg(long)]
        artifact_digest: Option<String>,
        #[arg(long)]
        out_attestation: Option<PathBuf>,
        /// Attestation JSON wire format (`drypoint-lean-paranoid-v1` default, or `durer-v1`).
        #[arg(long, value_enum, default_value_t = AttestationFormatArg::DrypointV1)]
        format: AttestationFormatArg,
    },
    /// Verify an Ed25519 LeanParanoid witness attestation JSON file.
    VerifyAttestation {
        #[arg(long)]
        file: PathBuf,
        #[arg(long)]
        pubkey_hex: Option<String>,
        #[arg(long, value_enum, default_value_t = ProfileArg::Paranoid)]
        profile: ProfileArg,
    },
    /// Generate a fresh Ed25519 witness signing keypair (mode 0600 on Unix).
    Keygen {
        #[arg(long)]
        out: PathBuf,
    },
    /// Verify Landlock ABI >= 4 and pre-flight EACCES canary enforcement.
    SandboxCheck {
        #[arg(long)]
        canary_path: PathBuf,
    },
    /// Execute a command inside fail-closed Linux Landlock ABI >= 4 + EACCES canary confinement.
    SandboxExec {
        #[arg(long = "ro")]
        ro_paths: Vec<PathBuf>,
        #[arg(long = "rw")]
        rw_paths: Vec<PathBuf>,
        #[arg(long)]
        canary_path: PathBuf,
        #[arg(last = true, required = true)]
        cmd: Vec<String>,
    },
    /// Query the local v4.36.0 Loogle premise index (in-memory or external loogle CLI).
    Loogle {
        #[arg(long)]
        query: String,
        #[arg(long, default_value_t = 5)]
        limit: usize,
        #[arg(long)]
        loogle_bin: Option<PathBuf>,
    },
    /// Run 5-round compiler-error-guided proof search against an OpenAI-compatible prover server.
    Prove {
        #[arg(long)]
        project: PathBuf,
        #[arg(long)]
        theorem: String,
        #[arg(long)]
        goal: String,
        #[arg(long, default_value = "127.0.0.1:8000")]
        endpoint: String,
        #[arg(long, default_value = "Goedel-Prover-V2-8B")]
        model: String,
        #[arg(long, default_value_t = 5)]
        max_rounds: usize,
        #[arg(long)]
        pantograph_bin: Option<PathBuf>,
        #[arg(long)]
        out: Option<PathBuf>,
    },
}

#[derive(Debug, Deserialize)]
struct EnvelopeCheckInput {
    cert: CommitEnvelopeCert,
    w_base: MatrixF32,
    delta_cand: MatrixF32,
    k_anchor: MatrixF32,
    bad_canary_delta: MatrixF32,
    max_logit_shift: f64,
    p_target: Option<Vec<f32>>,
    q_draft: Option<Vec<f32>>,
    e_values: Option<Vec<f64>>,
    e_alpha: Option<f64>,
}

fn write_pretty_file(path: &Path, value: &impl serde::Serialize) -> Result<(), DrypointError> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    let text = serde_json::to_string_pretty(value)? + "\n";
    fs::write(path, text.as_bytes())?;
    Ok(())
}

fn run(cli: Cli) -> Result<(), DrypointError> {
    reject_best_effort(cli.best_effort)?;
    let Some(cmd) = cli.command else {
        return Err(DrypointError::InvalidInput(
            "missing subcommand".to_string(),
        ));
    };

    match cmd {
        Commands::AuditLean {
            file,
            max_tokens,
            allow_axioms,
        } => {
            if !file.is_file() {
                return Err(DrypointError::NotFound(format!(
                    "Lean file not found: {}",
                    file.display()
                )));
            }
            let src = fs::read_to_string(&file)?;
            let res = audit_lean_source(
                &src,
                &AuditPolicy {
                    max_tokens,
                    allow_axioms_decl: allow_axioms,
                    forbid_opaque: true,
                },
            );
            println!("{}", serde_json::to_string_pretty(&res)?);
            if !res.passed {
                return Err(DrypointError::StaticGate(res.violations.join(", ")));
            }
        }
        Commands::AuditComparator { file, profile } => {
            let res = audit_comparator_config(&file, profile.into())?;
            println!("{}", serde_json::to_string_pretty(&res)?);
            if !res.passed {
                return Err(DrypointError::ComparatorAudit(res.violations.join(", ")));
            }
        }
        Commands::VerifyEnvelope { input } => {
            let raw = fs::read_to_string(&input)?;
            let payload: EnvelopeCheckInput = serde_json::from_str(&raw)?;
            let res = verify_commit_envelope_numerics(
                &payload.cert,
                &payload.w_base,
                &payload.delta_cand,
                &payload.k_anchor,
                &payload.bad_canary_delta,
                payload.max_logit_shift,
                payload.p_target.as_deref(),
                payload.q_draft.as_deref(),
            )?;
            let e_res = match (&payload.e_values, payload.e_alpha) {
                (Some(vals), Some(alpha)) => Some(verify_evalue_sequence(vals, alpha)?),
                (Some(vals), None) => Some(verify_evalue_sequence(vals, 0.05)?),
                (None, _) => None,
            };
            let passed = res.passed && e_res.as_ref().is_none_or(|e| e.passed);
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::json!({
                    "passed": passed,
                    "envelope": res,
                    "evalue_gate": e_res,
                }))?
            );
            if !passed {
                return Err(DrypointError::InvalidInput(
                    "numerical CommitEnvelope or e-value gate failed".to_string(),
                ));
            }
        }
        Commands::GenerateSolution {
            metrics,
            out,
            strict_logit,
            include_evalue,
            measured_tv,
            challenge_module,
            solution_namespace,
        } => {
            let raw = fs::read_to_string(&metrics)?;
            let opts = SolutionGenOptions {
                challenge_module,
                solution_namespace,
                strict_logit,
                include_evalue_gate: include_evalue,
            };
            let src = if measured_tv {
                if strict_logit || include_evalue {
                    return Err(DrypointError::InvalidInput(
                        "--measured-tv cannot be combined with --strict-logit or --include-evalue"
                            .to_string(),
                    ));
                }
                let parsed: MeasuredTVCertificateMetrics = serde_json::from_str(&raw)?;
                generate_measured_tv_solution_lean(&parsed, &opts, out.as_deref())?
            } else {
                let parsed: CertificateMetrics = serde_json::from_str(&raw)?;
                generate_solution_lean(&parsed, &opts, out.as_deref())?
            };
            print!("{src}");
        }
        Commands::Check {
            project,
            comparator,
            solution,
            challenge,
            challenge_module,
            solution_module,
            theorems,
            canary_theorem,
            compare_challenge_holes,
            enforce_landlock,
            paranoid,
            official_only,
            dev_allow_unconfined,
            sign_key,
            witness_id,
            artifact_digest,
            out_attestation,
            format,
        } => {
            if paranoid && official_only {
                return Err(DrypointError::InvalidInput(
                    "cannot pass both --paranoid and --official-only".to_string(),
                ));
            }
            if format == AttestationFormatArg::DurerV1 && sign_key.is_none() {
                return Err(DrypointError::InvalidInput(
                    "--format durer-v1 requires --sign-key".to_string(),
                ));
            }
            let profile = if official_only {
                VerificationProfile::OfficialOnly
            } else {
                VerificationProfile::Paranoid
            };
            let confinement = if dev_allow_unconfined {
                ConfinementMode::DevUnconfined
            } else {
                ConfinementMode::StrictLinux
            };

            let cfg = ParanoidRunConfig {
                project_dir: project,
                comparator_path: comparator,
                solution_path: solution,
                challenge_path: challenge,
                challenge_module,
                solution_module,
                theorems,
                canary_theorem,
                compare_challenge_holes,
                enforce_landlock_pre_exec: enforce_landlock,
                profile,
                confinement,
                audit_policy: AuditPolicy::default(),
                binaries: KernelBinaryPaths::discover(),
            };

            let report = run_paranoid_verification(&cfg)?;
            if let Some(key_path) = sign_key {
                let sk = load_ed25519_signing_key(&key_path)?;
                let digest = artifact_digest.unwrap_or_else(|| report.solution_blake3.clone());
                match format {
                    AttestationFormatArg::DrypointV1 => {
                        let att = sign_paranoid_attestation(&witness_id, &sk, &report, &digest)?;
                        if let Some(out_path) = &out_attestation {
                            write_pretty_file(out_path, &att)?;
                        }
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&serde_json::json!({
                                "report": report,
                                "attestation": att,
                            }))?
                        );
                    }
                    AttestationFormatArg::DurerV1 => {
                        let att = sign_durer_lean_attestation(&witness_id, &sk, &report, &digest)?;
                        if let Some(out_path) = &out_attestation {
                            write_pretty_file(out_path, &att)?;
                        }
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&serde_json::json!({
                                "report": report,
                                "attestation": att,
                            }))?
                        );
                    }
                }
            } else {
                println!("{}", serde_json::to_string_pretty(&report)?);
            }
        }
        Commands::VerifyAttestation {
            file,
            pubkey_hex,
            profile,
        } => {
            let raw = fs::read_to_string(&file)?;
            let probe: serde_json::Value = serde_json::from_str(&raw)?;
            if probe.get("schema").and_then(serde_json::Value::as_str)
                == Some(DURER_ATTESTATION_SCHEMA)
            {
                let att: ExternalLeanAttestation = serde_json::from_str(&raw)?;
                verify_durer_lean_attestation(&att, pubkey_hex.as_deref(), profile.into())?;
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "verified": true,
                        "schema": att.schema,
                        "verifier_id": att.verifier_id,
                        "pubkey_hex": att.verifier_pubkey_hex,
                        "kernels_passed": att.kernels_passed,
                    }))?
                );
            } else {
                let att: SignedWitnessAttestation = serde_json::from_str(&raw)?;
                verify_paranoid_attestation(&att, pubkey_hex.as_deref(), profile.into())?;
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "verified": true,
                        "schema": att.payload.schema,
                        "witness_id": att.payload.witness_id,
                        "pubkey_hex": att.pubkey_hex,
                        "kernels_passed": att.payload.kernels_passed,
                    }))?
                );
            }
        }
        Commands::Keygen { out } => {
            let sk = generate_ed25519_signing_key()?;
            save_ed25519_signing_key(&out, &sk)?;
            let pk_hex = hex::encode(sk.verifying_key().to_bytes());
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::json!({
                    "key_path": out,
                    "pubkey_hex": pk_hex,
                }))?
            );
        }
        Commands::SandboxCheck { canary_path } => {
            let abi = validate_abi_version(query_kernel_landlock_abi())?;
            run_preflight_eacces_canary(&canary_path)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::json!({
                    "landlock_abi": abi,
                    "canary": "EACCES_OK",
                }))?
            );
        }
        Commands::SandboxExec {
            ro_paths,
            rw_paths,
            canary_path,
            cmd,
        } => {
            apply_landlock_ruleset(&ro_paths, &rw_paths)?;
            run_preflight_eacces_canary(&canary_path)?;
            let status = Command::new(&cmd[0]).args(&cmd[1..]).status()?;
            if !status.success() {
                return Err(DrypointError::KernelVerificationFailed {
                    kernel: cmd[0].clone(),
                    detail: format!("sandboxed child exited with status {status}"),
                });
            }
        }
        Commands::Loogle {
            query,
            limit,
            loogle_bin,
        } => {
            let hits = if let Some(bin) = loogle_bin {
                LoogleIndex::query_cli(&bin, &query, limit)?
            } else {
                LoogleIndex::default().lookup(&query, limit)
            };
            println!("{}", serde_json::to_string_pretty(&hits)?);
        }
        Commands::Prove {
            project,
            theorem,
            goal,
            endpoint,
            model,
            max_rounds,
            pantograph_bin,
            out,
        } => {
            let prover = OpenAiCompatProver::new(endpoint, model);
            let config = MctsSearchConfig {
                max_repair_rounds: max_rounds,
                ..MctsSearchConfig::default()
            };
            let result = if let Some(pbin) = pantograph_bin {
                let engine = MctsProver {
                    prover,
                    lean_env: SubprocessPantographEnv::new(
                        pbin,
                        project,
                        vec!["Drypoint".to_string()],
                    ),
                    loogle: LoogleIndex::default(),
                    config,
                };
                engine.search(&theorem, &goal)?
            } else {
                let lake_bin = KernelBinaryPaths::discover().lake.ok_or_else(|| {
                    DrypointError::NotFound(
                        "lake binary not found on PATH or ~/.elan/bin/lake".to_string(),
                    )
                })?;
                let engine = MctsProver {
                    prover,
                    lean_env: SubprocessLeanEnv {
                        lake_bin,
                        project_dir: project,
                    },
                    loogle: LoogleIndex::default(),
                    config,
                };
                engine.search(&theorem, &goal)?
            };

            if let (Some(dest), Some(script)) = (out, &result.proof_script) {
                if let Some(parent) = dest.parent()
                    && !parent.as_os_str().is_empty()
                {
                    fs::create_dir_all(parent)?;
                }
                fs::write(dest, script.as_bytes())?;
            }
            println!("{}", serde_json::to_string_pretty(&result)?);
            if !result.proved {
                return Err(DrypointError::ProverBackend(
                    result
                        .last_error
                        .unwrap_or_else(|| "proof search exhausted rounds".to_string()),
                ));
            }
        }
    }

    Ok(())
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match run(cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(DrypointError::BestEffortForbidden) => {
            eprintln!(
                "drypoint error (BEST_EFFORT_FORBIDDEN): {}",
                DrypointError::BestEffortForbidden
            );
            ExitCode::from(2)
        }
        Err(err) => {
            eprintln!("drypoint error ({}): {err}", err.code());
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn best_effort_flag_is_rejected_with_forbidden_error() {
        let cli = Cli::try_parse_from([
            "drypoint",
            "--best-effort",
            "loogle",
            "--query",
            "lipschitz",
        ])
        .unwrap();
        assert!(matches!(run(cli), Err(DrypointError::BestEffortForbidden)));
    }

    #[test]
    fn generates_measured_tv_solution_and_parses_durer_v1_format() {
        let dir = tempfile::tempdir().unwrap();
        let metrics_path = dir.path().join("tv_metrics.json");
        let sol_path = dir.path().join("MeasuredSolution.lean");
        fs::write(
            &metrics_path,
            serde_json::json!({
                "measured_spectral_bound": 0.01,
                "eta_spectral_max": 0.05,
                "null_space_residual": 0.0,
                "eps_null_max": 0.00001,
                "round_tv": 0.045,
                "per_round_tv_cap": 0.068,
                "total_tv": 0.074,
                "total_drift_tv_cap": 0.205,
                "rounds_completed": 3,
                "max_rounds": 3,
                "n_anchors": 512,
                "min_anchors": 512,
                "adapter_digest_blake3": "a".repeat(64),
                "eval_cone_blake3": "b".repeat(64)
            })
            .to_string(),
        )
        .unwrap();

        let cli = Cli::try_parse_from([
            "drypoint",
            "generate-solution",
            "--metrics",
            metrics_path.to_str().unwrap(),
            "--measured-tv",
            "--out",
            sol_path.to_str().unwrap(),
        ])
        .unwrap();
        run(cli).unwrap();
        let generated = fs::read_to_string(&sol_path).unwrap();
        assert!(generated.contains("SafeMeasuredTVCommit"));
        assert!(generated.contains("total_tv_le_measured_chain"));

        // Incompatible flags fail closed.
        let bad_cli = Cli::try_parse_from([
            "drypoint",
            "generate-solution",
            "--metrics",
            metrics_path.to_str().unwrap(),
            "--measured-tv",
            "--strict-logit",
        ])
        .unwrap();
        assert!(matches!(run(bad_cli), Err(DrypointError::InvalidInput(_))));

        // --format durer-v1 parses and requires --sign-key.
        let check_cli = Cli::try_parse_from([
            "drypoint",
            "check",
            "--project",
            ".",
            "--comparator",
            "comparator.json",
            "--solution",
            sol_path.to_str().unwrap(),
            "--theorem",
            "Drypoint.Solution.candidate_measured_tv_safe",
            "--format",
            "durer-v1",
        ])
        .unwrap();
        assert!(matches!(
            run(check_cli),
            Err(DrypointError::InvalidInput(_))
        ));
    }
}
