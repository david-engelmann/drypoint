//! Fail-closed Lean 4.36.0 static gate, multi-kernel `--paranoid` verifier,
//! Landlock/bwrap sandbox runner, and Ed25519 `LeanParanoid` witness attestation library.
//!
//! # Example
//!
//! ```rust
//! use drypoint_gate::{AuditPolicy, MAX_LEAN_TOKENS, audit_solution_source};
//!
//! let src = "import Drypoint.Challenge\ntheorem ok : (1 : Int) + 1 = 2 := by decide";
//! let res = audit_solution_source(src, MAX_LEAN_TOKENS, false);
//! assert!(res.passed);
//! assert_eq!(AuditPolicy::default().max_tokens, MAX_LEAN_TOKENS);
//! ```

pub mod attestation;
pub mod codegen;
pub mod comparator;
pub mod envelope;
pub mod error;
pub mod kernel;
pub mod lexer;
pub mod prover;
pub mod sandbox;

pub use attestation::{
    ATTESTATION_SCHEMA, AttestationFormat, CanonicalDirDigest, DURER_ATTESTATION_SCHEMA,
    DURER_LEAN_PARANOID_DOMAIN_SEP, ExternalLeanAttestation, LeanParanoidPayload,
    SignedWitnessAttestation, WITNESS_DOMAIN_SEP, WitnessRole, blake3_hex,
    canonical_attestation_message, canonical_durer_attestation_message, check_expected_theorems,
    compute_artifact_digest,
    compute_canonical_dir_digest, enforce_keyfile_permissions, generate_ed25519_signing_key,
    hash_payload_directory, load_ed25519_signing_key, save_ed25519_signing_key,
    sign_domain_separated_bytes, sign_durer_lean_attestation, sign_paranoid_attestation,
    validate_hex_32, verify_durer_lean_attestation, verify_paranoid_attestation,
};
pub use codegen::{
    CertificateMetrics, MeasuredTVCertificateMetrics, SolutionGenOptions, float_to_rational_expr,
    generate_measured_tv_solution_lean, generate_solution_lean,
};
pub use comparator::{
    ComparatorConfig, FORBIDDEN_AXIOMS, KernelKind, PARANOID_KERNELS, PERMITTED_AXIOMS,
    VerificationProfile, audit_comparator_config, audit_comparator_json,
};
pub use envelope::{
    BINARY32_UNIT_ROUNDOFF, CommitEnvelopeCert, DRIFT_REGIME_PRESETS, DriftRegime,
    DriftRegimePreset, EValueGateResult, MatrixF32, MeasuredTVEnvelopeCert, MeasuredTVGateResult,
    verify_commit_envelope_numerics, verify_evalue_sequence, verify_lossless_rejection_sampling,
    verify_measured_tv_envelope,
};
pub use error::DrypointError;
pub use kernel::{
    KernelBinaryPaths, KernelVerdict, LakeEnvSnapshot, ParanoidReport, ParanoidRunConfig,
    compile_solution_olean, extract_theorem_statements_blake3, parse_print_axioms_output,
    query_lake_env, query_lake_lean_path,
    render_nanoda_config_json, run_paranoid_verification,
};
pub use lexer::{
    AuditPolicy, BatchLeanAuditItem, BatchLeanAuditReport, MAX_LEAN_TOKENS, StaticAuditResult,
    audit_lean_directory, audit_lean_source, audit_solution_source, render_audit_sarif,
};
pub use prover::{
    LoogleIndex, MctsProver, MctsSearchConfig, OpenAiCompatProver, PantographRequest,
    PantographResponse, PantographSession, PremiseEntry, ProofSearchResult, ProverBackend,
    SubprocessLeanEnv, SubprocessPantographEnv, TacticEnv, extract_lean_code_blocks,
};
pub use sandbox::{
    BwrapCommandSpec, ConfinementMode, MIN_LANDLOCK_ABI, apply_landlock_ruleset,
    find_binary_on_path, query_kernel_landlock_abi, reject_best_effort,
    run_preflight_eacces_canary, validate_abi_version, verify_strict_confinement_ready,
};
