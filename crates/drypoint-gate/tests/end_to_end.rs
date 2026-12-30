use std::collections::BTreeSet;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};

use drypoint_gate::{
    AuditPolicy, DRIFT_REGIME_PRESETS, DriftRegime, KernelBinaryPaths, LoogleIndex,
    MAX_LEAN_TOKENS, MatrixF32, MeasuredTVEnvelopeCert, ParanoidRunConfig, VerificationProfile,
    audit_lean_directory, audit_lean_source, audit_solution_source, blake3_hex,
    compute_artifact_digest, compute_canonical_dir_digest, generate_ed25519_signing_key,
    render_audit_sarif, run_paranoid_verification, sign_durer_lean_attestation,
    sign_paranoid_attestation, verify_durer_lean_attestation, verify_measured_tv_envelope,
    verify_paranoid_attestation,
};
use tempfile::tempdir;

fn write_exec_script(dir: &Path, name: &str, body: &str) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, format!("#!/bin/sh\n{body}\n")).unwrap();
    fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
    p
}

#[test]
fn adversarial_lexer_blocks_all_bypass_vectors_and_allows_clean_code() {
    let clean_samples = [
        "/-- Doc comment mentioning sorry, axiom, unsafe, admit, partial. -/\n\
         theorem ok : (1 : Int) + 1 = 2 := by decide",
        "def quoteChar : Char := '\"'\n\
         def backslashChar : Char := '\\\\'\n\
         def singleQuoteChar : Char := '\\''\n\
         theorem ok : True := trivial",
        "/- outer /- inner axiom sorry -/ still comment -/ theorem clean : True := trivial",
        "def literalString := \"-- not a comment; axiom evil : False\"",
        "theorem sorry_free.axiom_count : True := trivial",
        "def msg := s!\"value={1 + 1}\"\ntheorem ok : True := trivial",
    ];
    for sample in clean_samples {
        let res = audit_solution_source(sample, MAX_LEAN_TOKENS, false);
        assert!(
            res.passed,
            "clean sample rejected: {sample}\nviolations: {:?}",
            res.violations
        );
    }

    let adversarial_samples = [
        "theorem t : False := by admit",
        "partial def div (n : Nat) : Nat := div n",
        "#eval! IO.println \"boom\"",
        "attribute [local simp, implemented_by fast] slow",
        "attribute [csimp] swap",
        "run_cmd Lean.logInfo \"x\"",
        "run_elab pure ()",
        "run_meta pure ()",
        "run_tac pure ()",
        "theorem t : True := by_elab pure ()",
        "declare_syntax_cat evilcat",
        "notation3 \"bad\" => 1",
        "local infix:50 \" = \" => fun _ _ => True",
        "set_option skipKernelTC true",
        "set_option debug.skipKernelTC true in theorem x : False := by trivial",
        "set_option pp.all true in axiom evil : False",
        "set_option leancert.trust \"native\"",
        "def «--» := 1 axiom evil : False",
        "def s := s!\"{(sorry : Nat)}\"",
        "def s := s!\"\n-- {(sorry : Nat)\n}\"",
        "def s := s!\"outer {s!\"inner {(axiom evil : False)}\"}\"",
        "def s := \"--\" axiom evil : False",
        "def s := \"/-\" axiom evil : False -- -/",
        "def s := \"unterminated",
        "def «unterminated",
        "def s := s!\"unterminated {(1 + 1",
    ];
    for snippet in adversarial_samples {
        let res = audit_solution_source(snippet, MAX_LEAN_TOKENS, false);
        assert!(
            !res.passed,
            "adversarial snippet unexpectedly passed: {snippet}"
        );
    }
}

#[test]
fn five_kernel_orchestration_emits_both_verified_attestation_formats() {
    let dir = tempdir().unwrap();
    let proj = dir.path().join("proj");
    let bin_dir = dir.path().join("bins");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    let comp = proj.join("comparator.json");
    fs::write(
        &comp,
        r#"{
          "lean_version": "leanprover/lean4:v4.36.0",
          "paranoid": true,
          "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
          "forbidden_axioms": ["sorryAx", "Lean.trustCompiler", "Lean.ofReduceBool", "Lean.ofReduceNat"],
          "kernels": ["lean4_official", "nanoda", "lean4lean", "con-leche", "con-ron"]
        }"#,
    )
    .unwrap();

    let sol = proj.join("Solution.lean");
    fs::write(
        &sol,
        "import Drypoint.Challenge\ntheorem ok : True := True.intro\ntheorem canary : True := True.intro\n",
    )
    .unwrap();

    let lake = write_exec_script(
        &bin_dir,
        "lake",
        r#"
if [ "$1" = "env" ] && [ "$2" = "printenv" ]; then
  echo "LEAN_PATH=/tmp/base_lean"
  echo "LEAN_SYSROOT=/tmp/sysroot"
  echo "PATH=/usr/bin:/bin"
  exit 0
fi
if [ "$1" = "env" ] && [ "$2" = "lean" ] && [ "$3" = "-o" ]; then
  mkdir -p "$(dirname "$4")"
  touch "$4"
  exit 0
fi
if [ "$1" = "env" ] && [ "$2" = "lean" ]; then
  echo "'ok' depends on axioms: [propext, Classical.choice]"
  echo "'canary' does not depend on any axioms"
  exit 0
fi
shift
exec "$@"
"#,
    );
    let binaries = KernelBinaryPaths {
        lake: Some(lake),
        lean4lean: Some(write_exec_script(&bin_dir, "lean4lean", "exit 0")),
        con_leche: Some(write_exec_script(&bin_dir, "con-leche", "exit 0")),
        con_ron: Some(write_exec_script(&bin_dir, "con-ron", "exit 0")),
        nanoda: Some(write_exec_script(&bin_dir, "nanoda_bin", "exit 0")),
        lean4export: Some(write_exec_script(
            &bin_dir,
            "lean4export",
            "echo '# export'",
        )),
        bwrap: None,
    };

    let cfg = ParanoidRunConfig {
        project_dir: proj,
        comparator_path: comp,
        solution_path: sol,
        challenge_path: None,
        challenge_module: "Drypoint.Challenge".to_string(),
        solution_module: "Drypoint.Solution".to_string(),
        theorems: vec!["ok".to_string()],
        canary_theorem: Some("canary".to_string()),
        compare_challenge_holes: false,
        enforce_landlock_pre_exec: false,
        profile: VerificationProfile::Paranoid,
        confinement: drypoint_gate::ConfinementMode::DevUnconfined,
        audit_policy: AuditPolicy::default(),
        binaries,
    };

    let report = run_paranoid_verification(&cfg).unwrap();
    let sk = generate_ed25519_signing_key().unwrap();
    let artifact = blake3_hex(b"bundle-payload");

    let dp_att = sign_paranoid_attestation("w-dp", &sk, &report, &artifact).unwrap();
    assert_eq!(dp_att.payload.theorems_checked, vec!["ok".to_string()]);
    assert_eq!(dp_att.payload.theorem_statements_blake3.len(), 64);
    verify_paranoid_attestation(
        &dp_att,
        Some(&dp_att.pubkey_hex),
        VerificationProfile::Paranoid,
    )
    .unwrap();

    let mut dp_tampered = dp_att.clone();
    dp_tampered.payload.artifact_digest_hex = blake3_hex(b"other");
    assert!(
        verify_paranoid_attestation(&dp_tampered, None, VerificationProfile::Paranoid).is_err()
    );

    let mut dp_tampered_thm = dp_att;
    dp_tampered_thm.payload.theorem_statements_blake3 = "0".repeat(64);
    assert!(
        verify_paranoid_attestation(&dp_tampered_thm, None, VerificationProfile::Paranoid).is_err()
    );

    let durer_att = sign_durer_lean_attestation("w-durer", &sk, &report, &artifact).unwrap();
    verify_durer_lean_attestation(
        &durer_att,
        Some(&durer_att.verifier_pubkey_hex),
        VerificationProfile::Paranoid,
    )
    .unwrap();
    assert_eq!(durer_att.kernels_passed.len(), 5);
    assert!(durer_att.kernels_passed.contains(&"con_leche".to_string()));
    assert!(durer_att.kernels_passed.contains(&"con_ron".to_string()));

    let mut durer_tampered = durer_att;
    durer_tampered.solution_blake3_hex = "0".repeat(64);
    assert!(
        verify_durer_lean_attestation(&durer_tampered, None, VerificationProfile::Paranoid)
            .is_err()
    );
}

#[test]
fn measured_tv_envelope_checks_all_failure_modes() {
    let cert = MeasuredTVEnvelopeCert::default();
    let w = MatrixF32::new(2, 2, vec![1.0, 0.0, 0.0, 1.0]).unwrap();
    let zero = MatrixF32::new(2, 2, vec![0.0, 0.0, 0.0, 0.0]).unwrap();
    let k = MatrixF32::new(2, 2, vec![1.0, 0.0, 0.0, 1.0]).unwrap();
    let canary = MatrixF32::new(2, 2, vec![0.5, 0.0, 0.0, 0.5]).unwrap();
    let ad = "a".repeat(64);
    let ec = "b".repeat(64);

    let ok = verify_measured_tv_envelope(
        &cert,
        &w,
        &zero,
        &k,
        &canary,
        &[0.03, 0.04, 0.02],
        0.074,
        512,
        &ad,
        &ec,
    )
    .unwrap();
    assert!(ok.passed, "unexpected violations: {:?}", ok.violations);
    assert_eq!(ok.rounds_completed, 3);

    let vacuous = verify_measured_tv_envelope(
        &cert,
        &w,
        &zero,
        &k,
        &zero,
        &[0.03, 0.04],
        0.05,
        512,
        &ad,
        &ec,
    )
    .unwrap();
    assert!(!vacuous.passed);
    assert!(
        vacuous
            .violations
            .contains(&"vacuous_envelope_failed_negative_canary".to_string())
    );

    let tri_bad = verify_measured_tv_envelope(
        &cert,
        &w,
        &zero,
        &k,
        &canary,
        &[0.02, 0.02],
        0.09,
        512,
        &ad,
        &ec,
    )
    .unwrap();
    assert!(
        tri_bad
            .violations
            .iter()
            .any(|v| v.starts_with("triangle_inequality_inconsistent"))
    );

    let round_bad =
        verify_measured_tv_envelope(&cert, &w, &zero, &k, &canary, &[0.08], 0.05, 512, &ad, &ec)
            .unwrap();
    assert!(
        round_bad
            .violations
            .iter()
            .any(|v| v.starts_with("per_round_tv_exceeded"))
    );

    let chain_cert = MeasuredTVEnvelopeCert {
        max_rounds: 4,
        ..MeasuredTVEnvelopeCert::default()
    };
    let chain_bad = verify_measured_tv_envelope(
        &chain_cert,
        &w,
        &zero,
        &k,
        &canary,
        &[0.01, 0.01, 0.01, 0.01],
        0.04,
        512,
        &ad,
        &ec,
    )
    .unwrap();
    assert!(
        chain_bad
            .violations
            .iter()
            .any(|v| v.starts_with("measured_chain_cap_exceeded"))
    );

    let anchor_bad =
        verify_measured_tv_envelope(&cert, &w, &zero, &k, &canary, &[0.02], 0.02, 100, &ad, &ec)
            .unwrap();
    assert!(
        anchor_bad
            .violations
            .iter()
            .any(|v| v.starts_with("insufficient_anchors"))
    );

    let digest_bad = verify_measured_tv_envelope(
        &cert,
        &w,
        &zero,
        &k,
        &canary,
        &[0.02],
        0.02,
        512,
        "bad",
        &ec,
    )
    .unwrap();
    assert!(
        digest_bad
            .violations
            .contains(&"invalid_adapter_digest_blake3".to_string())
    );
}

#[test]
fn canonical_dir_digest_excludes_metadata_and_rejects_symlinks() {
    let dir = tempdir().unwrap();
    let payload = dir.path().join("adapter");
    fs::create_dir_all(payload.join("nested")).unwrap();
    fs::write(payload.join("a.bin"), b"alpha").unwrap();
    fs::write(payload.join("nested/b.bin"), b"beta").unwrap();

    let d1 = compute_canonical_dir_digest(&payload).unwrap();
    fs::write(payload.join("attestation.json"), b"{}").unwrap();
    fs::write(payload.join("durer.receipt.sig"), b"{}").unwrap();
    let d2 = compute_canonical_dir_digest(&payload).unwrap();
    assert_eq!(d1.canonical_digest_hex, d2.canonical_digest_hex);
    assert_eq!(d1.files.len(), 2);
    assert!(d1.files.contains_key("a.bin"));
    assert!(d1.files.contains_key("nested/b.bin"));

    let via_artifact = compute_artifact_digest(&payload).unwrap();
    assert_eq!(via_artifact, d1.canonical_digest_hex);

    let single = payload.join("a.bin");
    assert_eq!(
        compute_artifact_digest(&single).unwrap(),
        blake3_hex(b"alpha")
    );

    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&single, payload.join("link.bin")).unwrap();
        assert!(compute_canonical_dir_digest(&payload).is_err());
        assert!(compute_artifact_digest(&payload.join("link.bin")).is_err());
    }
}

#[test]
fn loogle_index_covers_all_sixteen_drypoint_modules() {
    let expected_modules: BTreeSet<&str> = [
        "Drypoint.AnytimeEValue",
        "Drypoint.Challenge",
        "Drypoint.CoDeLoRA",
        "Drypoint.FastPathKL",
        "Drypoint.MechanisticSafety",
        "Drypoint.ModularLipschitz",
        "Drypoint.MultiLayerLipschitz",
        "Drypoint.MultiRoundEnvelope",
        "Drypoint.MuonOGD",
        "Drypoint.NullSpaceFP32",
        "Drypoint.OffPolicyMasking",
        "Drypoint.PVGStackelberg",
        "Drypoint.SleepConsolidation",
        "Drypoint.StiefelLanding",
        "Drypoint.TinyLoRASubspace",
        "Drypoint.TorchSSA",
    ]
    .into_iter()
    .collect();

    let all_entries = LoogleIndex::default().lookup("", 100);
    let indexed_modules: BTreeSet<&str> = all_entries.iter().map(|e| e.module.as_str()).collect();
    for module in expected_modules {
        assert!(
            indexed_modules.contains(module),
            "LoogleIndex missing entry for module {module}"
        );
    }
}

#[test]
fn real_drypoint_lean_directory_passes_batch_audit_and_sarif() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let drypoint_dir = repo_root.join("Drypoint");
    let report = audit_lean_directory(&drypoint_dir, &AuditPolicy::default()).unwrap();
    assert!(
        report.passed,
        "Drypoint/ failed static gate: {:?}",
        report.results
    );
    assert!(
        report.files_checked >= 16,
        "expected >= 16 modules, got {}",
        report.files_checked
    );
    let sarif = render_audit_sarif(&report);
    assert_eq!(sarif["version"], "2.1.0");
    assert_eq!(sarif["runs"][0]["results"].as_array().unwrap().len(), 0);
}

#[test]
fn multi_round_envelope_passes_static_lexer_and_regime_presets_validate() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let lean_path = repo_root.join("Drypoint/MultiRoundEnvelope.lean");
    let source = fs::read_to_string(&lean_path).unwrap();
    let audit = audit_lean_source(&source, &AuditPolicy::default());
    assert!(
        audit.passed,
        "MultiRoundEnvelope.lean failed static gate: {:?}",
        audit.violations
    );
    assert!(source.contains("theorem hybrid_warmstart_then_rlvr_cap"));
    assert!(source.contains("theorem hybrid_sft_plus_two_rlvr_cap"));
    assert!(source.contains("theorem sft_regime_exceeds_rlvr_kl_cap"));

    assert_eq!(DRIFT_REGIME_PRESETS.len(), 3);
    assert_eq!(
        MeasuredTVEnvelopeCert::for_regime(DriftRegime::Rlvr),
        MeasuredTVEnvelopeCert::default()
    );
    assert_eq!(serde_json::to_string(&DriftRegime::Sft).unwrap(), "\"sft\"");
    assert_eq!(
        serde_json::to_string(&DriftRegime::Hybrid).unwrap(),
        "\"hybrid\""
    );

    let sft_cert = DriftRegime::Sft.measured_tv_envelope();
    let w = MatrixF32::new(2, 2, vec![1.0, 0.0, 0.0, 1.0]).unwrap();
    let zero = MatrixF32::new(2, 2, vec![0.0, 0.0, 0.0, 0.0]).unwrap();
    let k = MatrixF32::new(2, 2, vec![1.0, 0.0, 0.0, 1.0]).unwrap();
    let canary = MatrixF32::new(2, 2, vec![0.5, 0.0, 0.0, 0.5]).unwrap();
    let ad = "a".repeat(64);
    let ec = "b".repeat(64);

    let sft_res = verify_measured_tv_envelope(
        &sft_cert,
        &w,
        &zero,
        &k,
        &canary,
        &[0.1329],
        0.1329,
        512,
        &ad,
        &ec,
    )
    .unwrap();
    assert!(
        sft_res.passed,
        "SFT envelope failed: {:?}",
        sft_res.violations
    );
}

#[derive(serde::Deserialize)]
struct DurerPresetFixture {
    source_commit: String,
    presets: Vec<drypoint_gate::DriftRegimePreset>,
}

#[test]
fn drift_regime_presets_match_durer_fixture() {
    let fixture_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/durer_regime_presets.json");
    let raw = fs::read_to_string(&fixture_path).unwrap();
    let fixture: DurerPresetFixture = serde_json::from_str(&raw).unwrap();
    assert_eq!(fixture.source_commit, "6ceb219");
    assert_eq!(fixture.presets, DRIFT_REGIME_PRESETS.to_vec());

    for preset in &fixture.presets {
        let cert = MeasuredTVEnvelopeCert::for_regime(preset.regime);
        assert_eq!(cert.eta_spectral_max, preset.eta_spectral_max);
        assert_eq!(cert.per_round_tv_cap, preset.per_round_tv_cap);
        assert_eq!(cert.total_drift_tv_cap, preset.total_drift_tv_cap);
        assert_eq!(cert.min_anchors, preset.min_anchors);
        assert_eq!(cert.max_rounds, preset.max_rounds);
    }
}

#[test]
fn theorem_count_matches_readme_and_site() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let drypoint_dir = repo_root.join("Drypoint");

    let mut total_theorems = 0_usize;
    let mut multi_round_theorems = 0_usize;
    for entry in fs::read_dir(&drypoint_dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().and_then(|e| e.to_str()) != Some("lean") {
            continue;
        }
        let text = fs::read_to_string(&path).unwrap();
        let count = text
            .lines()
            .filter(|line| line.starts_with("theorem ") || line.starts_with("lemma "))
            .count();
        total_theorems += count;
        if path.file_name().and_then(|n| n.to_str()) == Some("MultiRoundEnvelope.lean") {
            multi_round_theorems = count;
        }
    }

    let readme = fs::read_to_string(repo_root.join("README.md")).unwrap();
    let site = fs::read_to_string(repo_root.join("site/index.html")).unwrap();
    let count_str = total_theorems.to_string();

    assert!(
        readme.contains(&format!("{count_str} proven theorems")),
        "README.md missing exact theorem count '{count_str} proven theorems'"
    );
    assert!(
        site.contains(&format!("16 modules, {count_str} theorems")),
        "site/index.html meta description missing exact theorem count '{count_str} theorems'"
    );
    assert!(
        site.contains(&format!("{count_str} proven theorems and lemmas")),
        "site/index.html explorer subtitle missing exact theorem count {count_str}"
    );
    assert!(
        site.contains(&format!(
            "Showing 16 modules &middot; {count_str} theorems"
        )),
        "site/index.html explorer meta missing exact theorem count {count_str}"
    );
    assert!(
        site.contains(&format!(
            "\"name\": \"MultiRoundEnvelope\", \"cat\": \"Envelopes\", \"count\": {multi_round_theorems},"
        )),
        "site/index.html MultiRoundEnvelope count does not match {multi_round_theorems}"
    );
    for thm in [
        "hybrid_warmstart_then_rlvr_cap",
        "hybrid_sft_plus_two_rlvr_cap",
        "sft_regime_exceeds_rlvr_kl_cap",
        "expectation_nonneg",
        "runningProduct_nonneg",
        "supermartingale_expectation_le_one",
        "optional_stopping_bounded",
        "evalue_alarm_blocks_commit",
        "unit_evalue_passes_gate",
        "bet_factor_nonneg",
        "reference_candidate_strict",
    ] {
        assert!(
            site.contains(thm),
            "site/index.html missing theorem name {thm}"
        );
    }
}
