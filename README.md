<p align="center">
  <img src="https://raw.githubusercontent.com/david-engelmann/drypoint/main/docs/assets/drypoint-banner.jpg" alt="drypoint -- Lean 4.36.0 Formal ML Proofs &amp; 5-Kernel Paranoid Rust Verifier" width="100%"/>
</p>

<h1 align="center">drypoint</h1>

<p align="center">
  <strong>Proof-carrying ML safety theorems in Lean 4.36.0, verified by a fail-closed 5-kernel Rust gate.</strong>
</p>

<p align="center">
  <a href="https://github.com/david-engelmann/drypoint/actions/workflows/ci.yml"><img src="https://github.com/david-engelmann/drypoint/actions/workflows/ci.yml/badge.svg" alt="CI"/></a>
  <a href="https://github.com/david-engelmann/drypoint/actions/workflows/lean.yml"><img src="https://github.com/david-engelmann/drypoint/actions/workflows/lean.yml/badge.svg" alt="Lean Formal Verification"/></a>
  <a href="https://drypoint.durer.online/"><img src="https://img.shields.io/badge/demo-Drypoint%20Studio-e0935d.svg" alt="Live Demo: Drypoint Studio"/></a>
  <a href="https://crates.io/crates/drypoint-gate"><img src="https://img.shields.io/crates/v/drypoint-gate.svg" alt="Crates.io"/></a>
  <a href="https://docs.rs/drypoint-gate"><img src="https://docs.rs/drypoint-gate/badge.svg" alt="docs.rs"/></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0-blue.svg" alt="License: Apache-2.0"/></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/lean-4.36.0-blueviolet.svg" alt="Lean 4.36.0"/></a>
  <a href="Cargo.toml"><img src="https://img.shields.io/badge/rust-1.85%2B%20(2024)-orange.svg" alt="Rust 1.85+ (2024)"/></a>
</p>

<p align="center">
  <a href="https://drypoint.durer.online/"><strong>Live Demo</strong></a> &nbsp;&middot;&nbsp;
  <a href="#interactive-drypoint-studio">Studio</a> &nbsp;&middot;&nbsp;
  <a href="#how-it-works">How It Works</a> &nbsp;&middot;&nbsp;
  <a href="#measured-tv-drift-envelope">Measured-TV Envelope</a> &nbsp;&middot;&nbsp;
  <a href="#hardened-static-gate">Static Gate</a> &nbsp;&middot;&nbsp;
  <a href="#16-module-lean-4360-library">Theorem Library</a> &nbsp;&middot;&nbsp;
  <a href="#documentation--runnable-examples">Docs &amp; Examples</a> &nbsp;&middot;&nbsp;
  <a href="#install--quickstart">Quickstart</a>
</p>

---

**drypoint** is a standalone, vendor-neutral **Lean 4.36.0 + Mathlib `v4.36.0` theorem library** (16 zero-`sorry` modules, 87 proven theorems) paired with a **fail-closed Rust `--paranoid` verifier**. Before any proof certificate receives an Ed25519 witness attestation, it must clear a hardened static lexer, prove an anti-vacuity negative canary, run inside Linux Landlock `ABI >= 4` + `bwrap` confinement, and be accepted unanimously by **five independent Lean 4 kernels** (`lean4_official`, `nanoda_bin`, `lean4lean`, `con-leche`, and `con-ron`).

Named after Albrecht Durer's signature intaglio technique -- a steel needle incising the copper plate directly -- `drypoint` removes compiler trust and `sorry` loopholes from ML weight-update certification.

---

## Interactive Drypoint Studio

<p align="center">
  <a href="https://drypoint.durer.online/">
    <img src="docs/assets/money-shot-studio.png" alt="Interactive Drypoint Studio -- live Lean 4 static lexer workbench, measured-TV certificate generator, 5-kernel Ed25519 witness signer, offline verifier, and 16-module theorem explorer" width="100%"/>
  </a>
</p>

> **Try it in your browser -- no install required:** [**Drypoint Studio**](https://drypoint.durer.online/) lets you attack the live static Lean 4 lexer, drag measured-TV sliders to generate exact-rational `Solution.lean` certificates, sign real WebCrypto Ed25519 + pure-JS BLAKE3 witness attestations across all 5 kernels, verify any `drypoint-lean-paranoid-v1` or `durer-lean-paranoid-v1` JSON offline, and search all 87 theorems across all 16 modules.

---

## How It Works

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/david-engelmann/drypoint/main/docs/assets/five-kernel-pipeline-dark.png"/>
  <img src="https://raw.githubusercontent.com/david-engelmann/drypoint/main/docs/assets/five-kernel-pipeline-light.png" alt="Fail-closed 5-kernel paranoid verification pipeline: Stage 1 Hardened Static Gate, Stage 2 Comparator and Anti-Vacuity Canary, Stage 3 Strict Linux Landlock ABI >= 4 and bwrap Confinement, Stage 4 Unanimous 5-Kernel Replay (lean4_official, nanoda_bin, lean4lean, con-leche, con-ron), Stage 5 3-Axiom Allowlist, Stage 6 Signed Ed25519 Witness Attestation with BLAKE3 pinning." width="100%"/>
</picture>

Every stage fails closed: a single lexer violation, missing kernel binary, unverified negative canary, disallowed axiom, symlinked payload file, or `--best-effort` flag aborts verification before signing.

---

## Measured-TV Drift Envelope

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/david-engelmann/drypoint/main/docs/assets/measured-tv-envelope-dark.png"/>
  <img src="https://raw.githubusercontent.com/david-engelmann/drypoint/main/docs/assets/measured-tv-envelope-light.png" alt="Measured-TV multi-round drift envelope vs. Pinsker bound: at KL budget 0.107584 nats, single-round Pinsker reaches 0.232 (> 0.205 cap), while measured per-round TV capped at 0.068 stays strictly inside 3 x 0.068 = 0.204 <= 0.205 via triangle inequality, with a reference 3-round trajectory peaking at 0.074." width="100%"/>
</picture>

At large per-round KL budgets (`0.107584` nats), Pinsker alone allows a single round to drift past `0.205` in total variation (`amendment_budget_exceeds_pinsker_cap`). [`Drypoint.MultiRoundEnvelope`](Drypoint/MultiRoundEnvelope.lean) proves the exact triangle-inequality envelope `total_tv_le_measured_chain` and `measured_three_round_cap` (`3 * 0.068 = 0.204 <= 0.205`), while [`Drypoint.Challenge`](Drypoint/Challenge.lean) binds per-round TV, total TV, anchor count (`>= 512`), and 64-char BLAKE3 digests into `SafeMeasuredTVCommit` alongside the mandatory anti-vacuity theorem `specification_rejects_bad_tv_canary`.

In Rust, `MeasuredTVEnvelopeCert::for_regime` exposes `DriftRegime` presets (`rlvr`, `sft`, and `hybrid`) pinned verbatim against `durer/train/gate.py` (`REGIME_DRIFT_CAPS`, lines 31-50).

---

## Hardened Static Gate

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/david-engelmann/drypoint/main/docs/assets/static-gate-defense-dark.png"/>
  <img src="https://raw.githubusercontent.com/david-engelmann/drypoint/main/docs/assets/static-gate-defense-light.png" alt="Hardened static Lean 4 gate defense matrix blocking 6 categories of attacks out-of-process: Placeholder and Axiom Forgery, Compiler and FFI Escapes, Parser and Macro Hijacks, Meta-Execution Hooks, Lexer Smuggling Vectors, and Arithmetic and Partiality Traps." width="100%"/>
</picture>

Unlike naive regex scanners, [`drypoint_gate::lexer`](crates/drypoint-gate/src/lexer.rs) parses Lean 4 comments (nested `/- ... -/`), char literals (`'"'`, `'\''`), guillemet identifiers (`«--»`), and string interpolations (`s!"..."` / `m!"..."` scanned recursively). It never skips the remainder of a line after `set_option` and rejects unterminated comments, strings, guillemets, or interpolations fail-closed. Verified against 26 adversarial bypass samples plus clean controls in [`crates/drypoint-gate/tests/end_to_end.rs`](crates/drypoint-gate/tests/end_to_end.rs).

---

## 16-Module Lean 4.36.0 Library

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/david-engelmann/drypoint/main/docs/assets/theorem-library-map-dark.png"/>
  <img src="https://raw.githubusercontent.com/david-engelmann/drypoint/main/docs/assets/theorem-library-map-light.png" alt="Map of all 16 pure Lean 4.36.0 modules (87 proven theorems) grouped into Commit Envelopes and Drift (25), Subspace and FP32 Geometry (28), and Statistical and Safety Gates (34), plus isolated extensions for FloatLib, LeanCert, and TorchLean." width="100%"/>
</picture>

| Module | Theorems | Guarantees |
| :--- | :---: | :--- |
| [`Drypoint.Challenge`](Drypoint/Challenge.lean) | 5 | Rational `CommitEnvelope`, `SafeWeightCommit`, `StrictLogitEnvelope`, `MeasuredTVEnvelope`, `SafeMeasuredTVCommit`, and negative canaries |
| [`Drypoint.MultiRoundEnvelope`](Drypoint/MultiRoundEnvelope.lean) | 12 | Pinsker per-round bound, `multi_round_tv_envelope`, `total_tv_le_measured_chain`, `measured_three_round_cap`, `amendment_budget_exceeds_pinsker_cap`, `hybrid_warmstart_then_rlvr_cap`, `hybrid_sft_plus_two_rlvr_cap`, `sft_regime_exceeds_rlvr_kl_cap` |
| [`Drypoint.ModularLipschitz`](Drypoint/ModularLipschitz.lean) | 4 | Geometric step-budget decay bounded by asymptotic logit (`0.082`) and KL (`0.003362`) ceilings |
| [`Drypoint.MultiLayerLipschitz`](Drypoint/MultiLayerLipschitz.lean) | 4 | Residual chain Lipschitz composition `prod_l (1 + alpha_l * L_l)` and paired promotion/retention gates |
| [`Drypoint.NullSpaceFP32`](Drypoint/NullSpaceFP32.lean) | 4 | Exact rational Binary32 (`2^-24`) vs BF16 (`2^-8`) Higham rounding separation |
| [`Drypoint.CoDeLoRA`](Drypoint/CoDeLoRA.lean) | 7 | Orthogonal subspace Pythagorean accumulation and harmonic Frobenius drift bounds |
| [`Drypoint.MuonOGD`](Drypoint/MuonOGD.lean) | 4 | Primal-dual subspace orthogonality and weak duality |
| [`Drypoint.StiefelLanding`](Drypoint/StiefelLanding.lean) | 5 | Q-linear Stiefel landing contraction (`gamma = 1/3`) and defect reduction |
| [`Drypoint.TinyLoRASubspace`](Drypoint/TinyLoRASubspace.lean) | 4 | Low-rank subspace linear scaling and Cauchy-Schwarz entry bounds |
| [`Drypoint.TorchSSA`](Drypoint/TorchSSA.lean) | 4 | Pure-Lean SSA tensor graph lowering to residual Lipschitz chains and cumulative FP32 residuals |
| [`Drypoint.AnytimeEValue`](Drypoint/AnytimeEValue.lean) | 12 | Finite-horizon optional stopping, Ville's inequality, sequential e-value gate, and mixture-betting martingales |
| [`Drypoint.FastPathKL`](Drypoint/FastPathKL.lean) | 4 | Quadratic softmax logit-shift KL bound and lossless speculative rejection sampling identity |
| [`Drypoint.PVGStackelberg`](Drypoint/PVGStackelberg.lean) | 3 | Prover-Verifier Game completeness/soundness equivalence to Stackelberg equilibrium |
| [`Drypoint.MechanisticSafety`](Drypoint/MechanisticSafety.lean) | 5 | Reparameterization-invariant Fisher-Rao IGS, Delta-Crosscoder unit-interval bound, CPR monotonicity |
| [`Drypoint.OffPolicyMasking`](Drypoint/OffPolicyMasking.lean) | 5 | Batch-32 speculation shutoff, DAPO clipped IS ratio bounds, and stale sequence KL masking |
| [`Drypoint.SleepConsolidation`](Drypoint/SleepConsolidation.lean) | 5 | Quadratic IPO loss, sleep reset cycle budget, deflation monotonicity, and episodic-vs-parametric routing |

External solver bridges live in isolated `v4.36.0` workspaces under [`extensions/`](extensions/): `FloatLib` (`float_decide`), `LeanCert` (`trust := kernel`), and `TorchLean` (`TorchLean.Verify.Tensor`). Zero `@[extern]` or C FFI enters core `Drypoint/`.

---

## Documentation & Runnable Examples

| Resource | Path | Contents |
| :--- | :--- | :--- |
| Architecture Guide | [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) | 6-stage fail-closed pipeline, lexer defenses &amp; 26 bypass samples, Landlock `ABI >= 4` + `bwrap`, 5-kernel replay, 3-axiom allowlist, wire schemas |
| Theorem Library Guide | [`docs/THEOREM_GUIDE.md`](docs/THEOREM_GUIDE.md) | Plain-English tour of all 16 modules &amp; 87 theorems across 3 pillars plus isolated `FloatLib`, `LeanCert`, and `TorchLean` extensions |
| Operator Verification Guide | [`docs/VERIFICATION_GUIDE.md`](docs/VERIFICATION_GUIDE.md) | Step-by-step guide for `audit-lean --sarif`, `audit-comparator`, `verify-measured-tv`, `generate-solution`, `check --paranoid`, `verify-attestation`, and pinning |
| Examples Index | [`examples/README.md`](examples/README.md) | Index of checked-in JSON fixtures (`metrics_measured_tv.json`, `metrics_v02.json`, `verify_measured_tv_input.json`) and runnable scripts |
| Static Gate &amp; Measured-TV Script | [`examples/01_static_gate_and_measured_tv.sh`](examples/01_static_gate_and_measured_tv.sh) | Runs `audit-lean --dir Drypoint`, `audit-comparator`, `verify-measured-tv`, and `generate-solution --measured-tv` |
| Digest &amp; Keygen Script | [`examples/02_digest_and_keygen.sh`](examples/02_digest_and_keygen.sh) | Computes canonical BLAKE3 `digest` and generates a mode-`0600` Ed25519 witness key |

---

## Install & Quickstart

```bash
# Install the Rust CLI from crates.io
cargo install drypoint-cli

# Or build the Lean 4.36.0 theorem library from source
lake exe cache get
lake build Drypoint
```

Run the CLI directly against the checked-in fixtures in [`examples/`](examples/):

```bash
# 1. Static gate & comparator policy audit (batch directory + optional SARIF 2.1.0)
drypoint audit-lean --dir Drypoint
drypoint audit-lean --dir Drypoint --sarif > drypoint.sarif
drypoint audit-comparator --file comparator.json --profile paranoid

# 2. Verify measured-TV multi-round numerics & generate a Lean certificate
drypoint verify-measured-tv --input examples/verify_measured_tv_input.json
drypoint generate-solution --metrics examples/metrics_v02.json --strict-logit --include-evalue --out Solution.lean
drypoint generate-solution --metrics examples/metrics_measured_tv.json --measured-tv --out MeasuredSolution.lean

# 3. Run unanimous 5-kernel --paranoid verification & emit Durer v1.0 attestation
drypoint digest --path ./adapter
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

# 4. Strictly verify signature, kernel quorum, and pinned BLAKE3 digests
drypoint verify-attestation \
  --file durer_attestation.json \
  --expected-artifact-digest <blake3-hex> \
  --expected-solution-digest <blake3-hex> \
  --profile paranoid
```

---

## Wire Attestation Schemas

| Schema | CLI Flag | Domain Separator | Kernel IDs | Interop |
| :--- | :--- | :--- | :--- | :--- |
| `drypoint-lean-paranoid-v1` | `--format drypoint-lean-paranoid-v1` *(default)* | `DRYPOINT-WITNESS-V1\0` + JSON payload | `lean4_official`, `nanoda`, `lean4lean`, `con-leche`, `con-ron` | Native `drypoint` attestation with optional digest pinning |
| `durer-lean-paranoid-v1` | `--format durer-v1` | `durer-lean-paranoid-v1:` + BLAKE3 hex of canonical sorted JSON | `lean4_official`, `nanoda`, `lean4lean`, `con_leche`, `con_ron` | Verified bit-for-bit by Durer's `verify_external_lean_attestation` |

## CLI Reference

| Subcommand | Purpose |
| :--- | :--- |
| `audit-lean` | Hardened static AST & token gate on a Lean 4 file or `--dir` tree (with optional `--sarif` 2.1.0 output) |
| `audit-comparator` | Validate `comparator.json` axioms, compiler bans, and kernel list |
| `verify-envelope` | Check Binary32 `CommitEnvelope`, negative canary, and optional e-values |
| `verify-measured-tv` | Check multi-round measured-TV caps, triangle inequality, null-space residual, digests, and canary |
| `digest` | Compute symlink-rejecting canonical BLAKE3 digest for a file or payload directory |
| `generate-solution` | Emit static-gate-compliant `Solution.lean` (`v0.2` or `--measured-tv`) |
| `check` | Run static gate, comparator audit, anti-vacuity canary, concurrent 5-kernel replay, and optional signing |
| `verify-attestation` | Auto-detect and strictly verify `drypoint-lean-paranoid-v1` or `durer-lean-paranoid-v1` with optional digest pinning |
| `keygen` | Generate an OS-entropy Ed25519 witness key (mode `0600` on Unix) |
| `sandbox-check` | Verify Linux Landlock `ABI >= 4` and pre-flight `EACCES` canary |
| `sandbox-exec` | Execute a command inside fail-closed Linux Landlock confinement |
| `loogle` | Query the 16-module `v4.36.0` Loogle premise index (in-memory or external CLI) |
| `prove` | Run compiler-error-guided proof search against an OpenAI-compatible prover server |

## Downstream Consumption

Pin `drypoint` in `lakefile.toml`:

```toml
[[require]]
name = "drypoint"
git = "https://github.com/david-engelmann/drypoint.git"
rev = "v0.4.0"
```

And in `Cargo.toml`:

```toml
[dependencies]
drypoint-gate = "0.4"
```

## Open-Weight RSI Ecosystem

| Repository | Version | Site | Role |
| :--- | :--- | :--- | :--- |
| [`hardground`](https://github.com/david-engelmann/hardground) | `v1.1.0` | [hardground.durer.online](https://hardground.durer.online/) | Pre-loop verifiable task bundles, 8-world SQL vacuity filtering, adversarial grader fuzzing, DSSE attestations |
| [`durer`](https://github.com/david-engelmann/durer) | `v1.0.0` | [durer.online](https://durer.online/) | Four-ring gated compounding RL, Rust Ring-0 Merkle commit daemon, Lean 4.36.0 measured-TV proofs |
| [`schlieren`](https://github.com/david-engelmann/schlieren) | `v0.5.1` | [schlieren.durer.online](https://schlieren.durer.online/) | Zero-copy weight diffs, factorized LoRA chain interference, TV vs. Pinsker optical cards |
| **`drypoint`** | `v0.4.0` | [drypoint.durer.online](https://drypoint.durer.online/) | Standalone Lean 4.36.0 theorem library (16 modules, 87 theorems) &amp; 5-kernel paranoid Rust verifier |
| [`trialproof`](https://github.com/david-engelmann/trialproof) | `suite-v1` (41 runs) | [trialproof.dev](https://trialproof.dev/) | Open-weight model malleability &amp; refinability benchmark across 23 CN/US/EU models (TPL-1 zero-contamination DSL) |

## Contributing & Security

- Regenerate README figures locally via `python3 scripts/generate_assets.py` (see [`docs/assets/README.md`](docs/assets/README.md)).
- Engineering standards and CI checks are documented in [`CONTRIBUTING.md`](CONTRIBUTING.md).
- Report soundness holes, lexer bypasses, or confinement escapes privately via [`SECURITY.md`](SECURITY.md).

## License

Licensed under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE) for copyright attribution.
