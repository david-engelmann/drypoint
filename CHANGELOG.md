# Changelog

All notable changes to `drypoint` are documented in this file.

## [0.4.0] - 2026-12-29

### Fixed
- **Issue #3 (fail-closed canary + theorem binding in signed attestations):**
  - `run_paranoid_verification` now sets `canary_verified = false` and `passed = false` when `--canary-theorem` is omitted (changed `None => true` to `None => false` in `crates/drypoint-gate/src/kernel.rs`).
  - `drypoint check` refuses `--sign-key` or `--out-attestation` whenever `--canary-theorem` is omitted or `canary_verified == false`, and exits non-zero if `passed == false`.
  - Added `theorems_checked: Vec<String>` and `theorem_statements_blake3: String` to `ParanoidReport` and `LeanParanoidPayload` (signed in canonical payload bytes and validated on verification).
  - Added repeatable `--expected-theorem <NAME>` to `drypoint verify-attestation`, enforcing `canary_verified == true` and membership in `payload.theorems_checked` (failing closed on `durer-lean-paranoid-v1` when `--expected-theorem` is requested since that wire schema omits `theorems_checked`).
- **Drypoint Studio demo schema (`durer #25` item 3):**
  - Renamed browser-signed Studio envelopes in `site/index.html` from `"durer-lean-paranoid-v1"` to `"drypoint-studio-demo-v1"` with an explicit UI warning badge stating demo envelopes are rejected by production `durer` verifiers.
- **Issue #4 (all 87 theorems searchable in Drypoint Studio + README corrections):**
  - Added `scripts/sync_studio_theorems.py` (with `--check`) to extract all 87 theorems/lemmas and signatures from all 16 `Drypoint/*.lean` modules into `site/index.html`.
  - Corrected `README.md` to reference `durer/train/gate.py` (`REGIME_DRIFT_CAPS`, lines 31-50) instead of nonexistent `fixtures/durer_regime_presets.json`, and updated pinned version examples to `v0.4.0` / `drypoint-gate = "0.4"`.
- Added `.wrangler/` to `.gitignore` and removed untracked local `.wrangler/` artifacts.

## [0.3.1] - 2026-12-21

### Added
- **Hero banner & 2x retina dark/light figures** (`docs/assets/` + reproducible `scripts/generate_assets.py` reading live theorem counts, kernel lists, and drift constants directly from disk): `drypoint-banner.jpg`, `five-kernel-pipeline-{dark,light}.png`, `measured-tv-envelope-{dark,light}.png`, `static-gate-defense-{dark,light}.png`, and `theorem-library-map-{dark,light}.png`.
- **Interactive GitHub Pages Demo — Drypoint Studio** (`site/index.html` + `.github/workflows/pages.yml`): zero-dependency live browser playground featuring a faithful client-side static gate lexer, interactive measured-TV envelope & `Solution.lean` generator, 5-kernel unanimous replay & wire-schema inspector, and searchable 16-module (84-theorem) explorer.
- Completely redesigned visual `README.md` with hero banner, above-the-fold pipeline diagram, `<picture>` dark/light theme figures, live demo callout, and full CLI/schema reference tables.

## [0.3.0] - 2026-12-21

### Added
- `Drypoint.MultiRoundEnvelope` zero-`sorry` Lean 4.36.0 module (`PinskerRound`, `round_tv_le`, `sum_range_le`, `multi_round_tv_envelope`, `default_budget_rho`, `default_total_drift_cap`, `total_tv_le_measured_chain`, `measured_total_drift_cap`, `measured_three_round_cap`, `amendment_budget_exceeds_pinsker_cap`), wired into `Drypoint.lean`, CI axiom checks, and 5-kernel replay.
- Backward-compatible measured-TV commit envelope in `Drypoint.Challenge` (`MeasuredTVEnvelope`, `MeasuredTVCandidate`, `SafeMeasuredTVCommit`, `DefaultMeasuredTVEnvelope`, `ReferenceMeasuredTVCandidate`, `BadMeasuredTVCanary`, `reference_measured_tv_safe`, `specification_rejects_bad_tv_canary`).
- `MeasuredTVCertificateMetrics`, `generate_measured_tv_solution_lean`, and `drypoint generate-solution --measured-tv` emitting static-gate-compliant `SafeMeasuredTVCommit` + `Drypoint.MultiRoundEnvelope.total_tv_le_measured_chain` `Solution.lean` certificates.
- Durer `v1.0` interoperable `durer-lean-paranoid-v1` attestation support (`ExternalLeanAttestation`, `sign_durer_lean_attestation`, `verify_durer_lean_attestation`, `canonical_durer_attestation_message`, `drypoint check --format durer-v1`), matching Durer's `verify_external_lean_attestation` schema and Ed25519 domain separation bit-for-bit, plus auto-detection in `drypoint verify-attestation`.
- `LoogleIndex` entries for `Drypoint.Gate.reference_measured_tv_safe`, `Drypoint.MultiRoundEnvelope.total_tv_le_measured_chain`, `Drypoint.MechanisticSafety.igs_reparam_invariant`, `Drypoint.OffPolicyMasking.clipped_is_ratio_bounded`, and `Drypoint.SleepConsolidation.episodic_never_baked_parametrically` (covering all 16 `Drypoint.*` modules).
- Expanded pure-Lean 4.36.0 library from 13 to 16 zero-`sorry` modules by adding `Drypoint.MechanisticSafety`, `Drypoint.OffPolicyMasking`, and `Drypoint.SleepConsolidation`, and extending `Drypoint.AnytimeEValue` with mixture-betting martingale theorems (`eProduct`, `bet_factor_nonneg`, `single_step_supermartingale`, `convex_mixture_evalue_le_one`, `eproduct_nonneg`).
- Hardened static Lean 4 lexer (`crates/drypoint-gate/src/lexer.rs`) to close `set_option` rest-of-line swallowing, guillemet identifiers (`«...»`), char literals (`'"'`), unterminated strings/interpolations, recursive `s!"..."`/`m!"..."` interpolation scanning, `#eval!`, `admit`, `partial`, bare `extern`/`implemented_by`/`csimp`, `debug.skipKernelTC`/`skipKernelTC`, `declare_syntax_cat`, `notation3`, `infix`, and `run_cmd`/`run_elab`/`run_meta`/`run_tac`/`by_elab`.
- Added measured-TV numerical envelope verifier (`MeasuredTVEnvelopeCert`, `MeasuredTVGateResult`, `verify_measured_tv_envelope`) and `drypoint verify-measured-tv`.
- Added canonical symlink-rejecting BLAKE3 directory/file digests (`CanonicalDirDigest`, `hash_payload_directory`, `compute_canonical_dir_digest`, `compute_artifact_digest`), `drypoint digest`, `drypoint check --artifact-path`, and `drypoint verify-attestation --expected-artifact-digest` / `--expected-solution-digest`.
- Added integration test suite in `crates/drypoint-gate/tests/end_to_end.rs`.
- Launch-readiness polish: canonical Apache-2.0 `LICENSE` + `NOTICE` attribution, `homepage`/`documentation` Cargo metadata, checked-in `examples/*.json` fixtures, zero-warning `Drypoint.AnytimeEValue` Lean 4.36.0 cleanup, Node 24 GitHub Actions (`actions/checkout@v7`, `actions/cache@v6`), Dependabot config, issue/PR templates, expanded `SECURITY.md`, and README badges/schema/CLI reference tables.

## [0.2.0] - 2026-12-15

### Added
- Full 5-kernel `--paranoid` `.olean` and `lean4export` orchestration in `drypoint-gate` (`lean4_official`, `lean4lean`, `con-leche`, `con-ron`, `nanoda_bin`) with `query_lake_lean_path`, `compile_solution_olean`, and `--compare-challenge-holes`.
- Linux Landlock `ABI >= 4` + pre-flight `EACCES` canary enforcement via `drypoint sandbox-exec` and `CommandExt::pre_exec` (`--enforce-landlock`).
- Live neural prover backends in `drypoint_gate::prover` and `drypoint prove`:
  - Persistent interactive `PantographSession` (`goal.start`, `goal.tactic`, `load_sorry`).
  - Expanded `LoogleIndex` across all 12 `Drypoint.*` modules plus `LoogleIndex::query_cli` for local `loogle --json`.
  - Zero-dependency HTTP/1.1 `OpenAiCompatProver` client for local vLLM / Goedel-Prover-V2-8B/32B servers.
- Deepened `extensions/floatlib/DrypointFloat.lean` (`float_decide` Binary32 orthogonal dot-product & roundoff bounds), `extensions/leancert/DrypointCert.lean` (`trust := kernel` `0.082` KL enclosure bounds), and fixed `extensions/torchlean/DrypointTorch.lean` (`TorchLean.Verify.Tensor`).
- Added 5-kernel `paranoid-multi-kernel` CI job building and running `lean4_official`, `lean4lean`, `con-leche`, `con-ron`, and `nanoda_bin` on `ubuntu-latest`.

## [0.1.0] - 2026-12-14

### Added
- Extracted and vendor-neutralized the 10-module Lean 4.36.0 + Mathlib `v4.36.0` ML safety foundation under `Drypoint/`.
- Added `Drypoint.AnytimeEValue` (finite-horizon optional stopping, Ville's inequality, sequential e-value gate) and `Drypoint.TorchSSA` (pure-Lean SSA tensor graph lowering).
- Added isolated `extensions/` sub-workspaces for `FloatLib` (`float_decide`), `LeanCert` (`trust := kernel`), and `TorchLean`.
- Added Rust workspace crates `drypoint-gate`, `drypoint`, and `drypoint-cli` (`edition = "2024"`).
