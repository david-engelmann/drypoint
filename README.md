# drypoint

**drypoint** is a standalone, vendor-neutral **Lean 4.36.0 proof-carrying ML theorem library and fail-closed Rust `--paranoid` multi-kernel verifier**, licensed under **Apache-2.0**.

Named after Albrecht Dürer's signature intaglio technique—a needle incising the copper plate directly—`drypoint` provides a minimal-TCB Lake + Cargo foundation for formally certifying bounded neural weight updates, sequential statistical safety gates, and floating-point null-space invariants.

## Architecture

- **Pure Lean 4.36.0 + Mathlib `v4.36.0` (`Drypoint/`)**: 13 zero-`sorry` modules using only the three standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- **Isolated Lean Extensions (`extensions/`)**: `v4.36.0` sub-workspaces bridging `FloatLib` (`float_decide`), `LeanCert` (`trust := kernel`), and `TorchLean` (`TorchLean.Verify.Tensor`) without injecting `@[extern]` or C FFI into the pure `Drypoint` core.
- **Rust Paranoid Gate (`drypoint-gate`, `drypoint-cli`, `drypoint`)**: Pure Rust (`edition = "2024"`), comment- and string-aware Lean token scanner, Binary32 `CommitEnvelope` & e-value verifier, Linux Landlock `ABI >= 4` + `bwrap` confinement (`sandbox-exec` + `--enforce-landlock`, zero `--best-effort` fallbacks), 5-kernel `.olean`/`lean4export` `--paranoid` replay (`lean4_official`, `nanoda`, `lean4lean`, `con-leche`, `con-ron`), Ed25519 `drypoint-lean-paranoid-v1` and Durer `v1.0`-interoperable `durer-lean-paranoid-v1` witness attestations (`--format durer-v1`), and `PantographSession` + `Loogle` + `OpenAiCompatProver` MCTS repair hooks.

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
| `Drypoint.AnytimeEValue` | Finite-horizon optional stopping, Ville's inequality, and sequential e-value gating |
| `Drypoint.TorchSSA` | Pure-Lean SSA tensor graph lowering to residual Lipschitz chains and cumulative FP32 residuals |

## Quickstart

Build and verify the Lean 4.36.0 library:

```bash
lake exe cache get
lake build Drypoint
```

Run the Rust static gate, unit tests, and supply-chain checks:

```bash
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --locked
cargo deny check advisories bans licenses sources
```

Run the CLI (5-kernel paranoid replay, Landlock confinement, or MCTS proving):

```bash
drypoint audit-lean --file Drypoint/Challenge.lean
drypoint audit-comparator --file comparator.json --profile paranoid
drypoint generate-solution --metrics tv_metrics.json --measured-tv --out MeasuredSolution.lean
drypoint check \
  --project . \
  --comparator comparator.json \
  --solution Solution.lean \
  --theorem Drypoint.Solution.candidate_commit_safe \
  --canary-theorem Drypoint.Solution.candidate_rejects_bad_canary \
  --paranoid \
  --sign-key witness.key \
  --format durer-v1 \
  --out-attestation durer_attestation.json
drypoint prove \
  --project . \
  --theorem my_thm \
  --goal "theorem my_thm : (1 : Nat) + 1 = 2" \
  --endpoint 127.0.0.1:8000 \
  --model Goedel-Prover-V2-8B
```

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

Licensed under the [Apache License, Version 2.0](LICENSE).
