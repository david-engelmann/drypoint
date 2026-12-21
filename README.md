# drypoint

[![CI](https://github.com/david-engelmann/drypoint/actions/workflows/ci.yml/badge.svg)](https://github.com/david-engelmann/drypoint/actions/workflows/ci.yml)
[![Lean Formal Verification](https://github.com/david-engelmann/drypoint/actions/workflows/lean.yml/badge.svg)](https://github.com/david-engelmann/drypoint/actions/workflows/lean.yml)
[![Crates.io](https://img.shields.io/crates/v/drypoint-gate.svg)](https://crates.io/crates/drypoint-gate)
[![docs.rs](https://docs.rs/drypoint-gate/badge.svg)](https://docs.rs/drypoint-gate)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/lean-4.36.0-blueviolet.svg)](lean-toolchain)
[![Rust 1.85+ (2024)](https://img.shields.io/badge/rust-1.85%2B%20(2024)-orange.svg)](Cargo.toml)

**drypoint** is a standalone, vendor-neutral **Lean 4.36.0 proof-carrying ML theorem library and fail-closed Rust `--paranoid` multi-kernel verifier**, licensed under **Apache-2.0**.

Named after Albrecht Dürer's signature intaglio technique—a needle incising the copper plate directly—`drypoint` provides a minimal-TCB Lake + Cargo foundation for formally certifying bounded neural weight updates, sequential statistical safety gates, and floating-point null-space invariants.

## Architecture

- **Pure Lean 4.36.0 + Mathlib `v4.36.0` (`Drypoint/`)**: 16 zero-`sorry` modules using only the three standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- **Isolated Lean Extensions (`extensions/`)**: `v4.36.0` sub-workspaces bridging `FloatLib` (`float_decide`), `LeanCert` (`trust := kernel`), and `TorchLean` (`TorchLean.Verify.Tensor`) without injecting `@[extern]` or C FFI into the pure `Drypoint` core.
- **Rust Paranoid Gate (`drypoint-gate`, `drypoint-cli`, `drypoint`)**: Pure Rust (`edition = "2024"`), comment-, string-, interpolation-, char-, and guillemet-aware Lean token scanner, Binary32 `CommitEnvelope`, measured-TV multi-round verifier, and e-value verifier, canonical symlink-rejecting BLAKE3 directory/file digests, Linux Landlock `ABI >= 4` + `bwrap` confinement (`sandbox-exec` + `--enforce-landlock`, zero `--best-effort` fallbacks), 5-kernel `.olean`/`lean4export` `--paranoid` replay (`lean4_official`, `nanoda`, `lean4lean`, `con-leche`, `con-ron`), Ed25519 `drypoint-lean-paranoid-v1` and Durer `v1.0`-interoperable `durer-lean-paranoid-v1` witness attestations (`--format durer-v1`, `--artifact-path`, digest pinning), and `PantographSession` + `Loogle` + `OpenAiCompatProver` MCTS repair hooks.

## Lean 4.36.0 Library (`Drypoint/`)

| Module | Guarantees |
| :--- | :--- |
| `Drypoint.Challenge` | Rational `CommitEnvelope`, `SafeWeightCommit`, `StrictLogitEnvelope`, `MeasuredTVEnvelope`, `MeasuredTVCandidate`, `SafeMeasuredTVCommit`, and mandatory anti-vacuity negative canaries (`specification_rejects_bad_canary`, `specification_rejects_bad_tv_canary`) |
| `Drypoint.MultiRoundEnvelope` | Pinsker per-round TV bound (`round_tv_le`), multi-round drift envelope (`multi_round_tv_envelope`), measured-TV triangle-inequality chain (`total_tv_le_measured_chain`, `measured_total_drift_cap`, `measured_three_round_cap`), and `amendment_budget_exceeds_pinsker_cap` |
| `Drypoint.ModularLipschitz` | Geometric step-budget decay bounded by asymptotic logit & KL ceilings |
| `Drypoint.MultiLayerLipschitz` | Residual chain Lipschitz composition `prod_l (1 + alpha_l * L_l)` and paired promotion/retention gates |
| `Drypoint.NullSpaceFP32` | Binary32 (`2^-24`) vs BF16 (`2^-8`) Higham rounding bounds |
| `Drypoint.FastPathKL` | Quadratic softmax logit-shift KL bound and lossless speculative rejection sampling identity |
| `Drypoint.CoDeLoRA` | Orthogonal subspace Pythagorean accumulation and harmonic Frobenius drift bound |
| `Drypoint.MuonOGD` | Primal-dual subspace orthogonality and weak duality |
| `Drypoint.StiefelLanding` | Q-linear Stiefel landing contraction (`gamma = 1/3`) and defect reduction |
| `Drypoint.PVGStackelberg` | Prover-Verifier Game completeness/soundness equivalence to Stackelberg equilibrium |
| `Drypoint.TinyLoRASubspace` | Low-rank subspace linear scaling and Cauchy-Schwarz entry bounds |
| `Drypoint.AnytimeEValue` | Finite-horizon optional stopping, Ville's inequality, sequential e-value gate, and mixture-betting product martingales (`eProduct`, `single_step_supermartingale`, `convex_mixture_evalue_le_one`, `eproduct_nonneg`) |
| `Drypoint.MechanisticSafety` | Reparameterization-invariant Fisher-Rao IGS (`igs_reparam_invariant`), Delta-Crosscoder unit interval bound (`delta_norm_in_unit_interval`), and EAP-IG CPR monotonicity |
| `Drypoint.OffPolicyMasking` | Batch-32 speculation shutoff (`batch_concurrency_shutoff`), DAPO clipped IS ratio bounds (`clipped_is_ratio_bounded`, `clipped_dapo_positive`), and stale sequence KL masking |
| `Drypoint.SleepConsolidation` | Quadratic IPO loss (`ipo_loss_nonneg`, `ipo_zero_at_optimal_margin`), sleep reset cycle budget (`sleep_reset_restores_cycle_budget`), deflation monotonicity, and episodic-vs-parametric memory routing (`episodic_never_baked_parametrically`) |
| `Drypoint.TorchSSA` | Pure-Lean SSA tensor graph lowering to residual Lipschitz chains and cumulative FP32 residuals |

## Quickstart

Build and verify the Lean 4.36.0 library:

```bash
lake exe cache get
lake build Drypoint
```

Run the Rust static gate, unit/integration tests, and supply-chain checks:

```bash
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --locked
cargo deny check advisories bans licenses sources
```

Install the CLI from crates.io:

```bash
cargo install drypoint-cli
```

Run the CLI directly against the checked-in fixtures in [`examples/`](examples/):

```bash
drypoint audit-lean --file Drypoint/Challenge.lean
drypoint audit-comparator --file comparator.json --profile paranoid
drypoint digest --path ./adapter
drypoint verify-measured-tv --input examples/verify_measured_tv_input.json
drypoint generate-solution --metrics examples/metrics_v02.json --strict-logit --include-evalue --out Solution.lean
drypoint generate-solution --metrics examples/metrics_measured_tv.json --measured-tv --out MeasuredSolution.lean
drypoint keygen --out witness.key
drypoint check \
  --project . \
  --comparator comparator.json \
  --solution MeasuredSolution.lean \
  --challenge Drypoint/Challenge.lean \
  --theorem Drypoint.Solution.candidate_measured_tv_safe \
  --theorem Drypoint.Solution.candidate_measured_tv_chain_bound \
  --canary-theorem Drypoint.Solution.candidate_rejects_bad_tv_canary \
  --paranoid \
  --sign-key witness.key \
  --artifact-path ./adapter \
  --format durer-v1 \
  --out-attestation durer_attestation.json
drypoint verify-attestation \
  --file durer_attestation.json \
  --expected-artifact-digest <blake3-hex> \
  --expected-solution-digest <blake3-hex> \
  --profile paranoid
```

## Wire Attestation Schemas

| Schema | CLI Flag | Domain Separator | Kernel IDs | Digest Pinning |
| :--- | :--- | :--- | :--- | :--- |
| `drypoint-lean-paranoid-v1` | `--format drypoint-lean-paranoid-v1` (default) | `DRYPOINT-WITNESS-V1\0` + JSON bytes | `lean4_official`, `nanoda`, `lean4lean`, `con-leche`, `con-ron` | `verify-attestation --expected-artifact-digest` / `--expected-solution-digest` |
| `durer-lean-paranoid-v1` | `--format durer-v1` | `durer-lean-paranoid-v1:` + BLAKE3 hex of canonical sorted JSON | `lean4_official`, `nanoda`, `lean4lean`, `con_leche`, `con_ron` | Compatible bit-for-bit with Durer's `verify_external_lean_attestation` |

## CLI Reference

| Subcommand | Purpose |
| :--- | :--- |
| `audit-lean` | Hardened static AST & token gate on a Lean 4 file |
| `audit-comparator` | Validate `comparator.json` axioms, compiler bans, and kernel list |
| `verify-envelope` | Check Binary32 `CommitEnvelope`, negative canary, and optional e-values |
| `verify-measured-tv` | Check multi-round measured-TV caps, triangle inequality, null-space residual, digests, and canary |
| `digest` | Compute symlink-rejecting canonical BLAKE3 digest for a file or payload directory |
| `generate-solution` | Emit static-gate-compliant `Solution.lean` (`v0.2` or `--measured-tv`) |
| `check` | Run static gate, comparator audit, anti-vacuity canary, multi-kernel replay, and optional signing |
| `verify-attestation` | Auto-detect and strictly verify `drypoint-lean-paranoid-v1` or `durer-lean-paranoid-v1` with optional digest pinning |
| `keygen` | Generate an OS-entropy Ed25519 witness key (mode `0600` on Unix) |
| `sandbox-check` | Verify Linux Landlock `ABI >= 4` and pre-flight `EACCES` canary |
| `sandbox-exec` | Execute a command inside fail-closed Linux Landlock confinement |
| `loogle` | Query the 16-module `v4.36.0` Loogle premise index (in-memory or external CLI) |
| `prove` | Run compiler-error-guided proof search against an OpenAI-compatible prover server |

## Downstream Consumption (`lakefile.toml` & `Cargo.toml`)

Pin `drypoint` in Lake:

```toml
[[require]]
name = "drypoint"
git = "https://github.com/david-engelmann/drypoint.git"
rev = "v0.3.0"
```

And in Cargo:

```toml
[dependencies]
drypoint-gate = "0.3"
```

## License

Licensed under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE) for copyright attribution.
