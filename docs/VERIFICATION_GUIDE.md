# Drypoint Operator Verification Guide

This guide walks through every verification workflow supported by `drypoint-cli`, from fast local static checks to unanimous 5-kernel `--paranoid` replay, Ed25519 signing, offline attestation verification, and downstream pinning.

---

## Prerequisites

- **Rust 1.85+ (Edition 2024)** for `drypoint-cli` and `drypoint-gate` (`cargo install drypoint-cli` or `cargo run -p drypoint-cli -- ...`).
- **Lean 4.36.0** (`leanprover/lean4:v4.36.0` via `elan`) to compile `Drypoint/` or run `check`.
- **Full paranoid replay (Linux)**: `lean4lean`, `nanoda_bin` (or `nanoda`), `con-leche`, `con-ron`, `lean4export`, `bwrap`, and a Linux kernel supporting Landlock `ABI >= 4`.
- **Offline attestation verification** (`verify-attestation`) has zero Lean, sandbox, or network dependencies and runs on any platform.

Passing `--best-effort` on any subcommand fails immediately with exit code 2.

---

## 1. Static Gate and SARIF Export (`audit-lean`)

Scan a single Lean file or recursively scan a directory tree (symlinks and empty directories are rejected):

```bash
# Audit all 16 core modules in JSON
drypoint audit-lean --dir Drypoint

# Audit a single candidate certificate
drypoint audit-lean --file Solution.lean

# Emit SARIF 2.1.0 for GitHub Code Scanning / CI annotations
drypoint audit-lean --dir Drypoint --sarif > drypoint.sarif
```

Optional flags: `--max-tokens <N>` (default `5000000`) and `--allow-axioms` (permits `axiom`/`sorry`/`admit` keywords only when explicitly auditing challenge/spec fixtures; never use for candidate proofs).

---

## 2. Comparator Policy Audit (`audit-comparator`)

Validate `comparator.json` against the 3-axiom allowlist, 4 mandatory forbidden axioms, Lean version pin (`leanprover/lean4:v4.36.0`), and required kernel list:

```bash
# Strict 5-kernel paranoid policy (default)
drypoint audit-comparator --file comparator.json --profile paranoid

# Single-kernel official-only policy for fast local iteration
drypoint audit-comparator --file comparator.official.json --profile official-only
```

---

## 3. Numerical Measured-TV Verification (`verify-measured-tv`)

Check IEEE-754 Binary32 null-space residual, spectral norm bound, per-round and total TV caps, triangle inequality consistency, anchor count (`>= 512`), round limit, 64-char BLAKE3 digests, and the mandatory negative canary:

```bash
drypoint verify-measured-tv --input examples/verify_measured_tv_input.json
```

For legacy `v0.2` KL-budgeted envelopes (plus optional speculative rejection sampling and anytime e-value sequences), use:

```bash
drypoint verify-envelope --input path/to/envelope_input.json
```

---

## 4. Generating Static-Gate-Compliant Certificates (`generate-solution`)

Generate exact-rational Lean 4 certificates from measured JSON metrics:

```bash
# Measured-TV certificate (SafeMeasuredTVCommit + total_tv_le_measured_chain)
drypoint generate-solution \
  --metrics examples/metrics_measured_tv.json \
  --measured-tv \
  --out MeasuredSolution.lean

# Legacy v0.2 certificate with strict logit ceiling and sequential e-value gate
drypoint generate-solution \
  --metrics examples/metrics_v02.json \
  --strict-logit \
  --include-evalue \
  --out Solution.lean
```

Note: `--measured-tv` cannot be combined with `--strict-logit` or `--include-evalue`.

### Drift Regime Presets (`durer` Parity)

`MeasuredTVEnvelopeCert::for_regime` exposes three presets verified against `durer/train/gate.py` (`crates/drypoint-gate/tests/fixtures/durer_regime_presets.json`):

| Regime (`DriftRegime`) | KL Budget (nats) | Per-Round TV Cap | Total Drift TV Cap | Max Rounds | Min Anchors |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `rlvr` | `0.430336` | `0.068` | `0.205` | `3` | `512` |
| `sft` | `2.0` | `0.20` | `0.35` | `1` | `512` |
| `hybrid` | `2.0` | `0.20` (RLVR: `0.068`) | `0.40` | `3` | `512` |

---

## 5. Digests and Signing Keys (`digest`, `keygen`)

Compute canonical symlink-rejecting BLAKE3 digests (excluding root `attestation.json` and `durer.receipt.sig` to match Durer `v1.0` manifests) and generate a mode-`0600` Ed25519 signing key:

```bash
# Hash a regular file or canonical payload directory
drypoint digest --path ./adapter

# Generate an OS-entropy Ed25519 witness key (enforced 0600 on Unix)
drypoint keygen --out witness.key
```

---

## 6. Unanimous 5-Kernel Paranoid Replay (`check --paranoid`)

Run all six verification stages, enforce Linux Landlock `ABI >= 4` + `bwrap` confinement, verify the anti-vacuity negative canary, and emit a signed witness attestation:

```bash
# Durer v1.0 interoperable wire format (durer-lean-paranoid-v1)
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
```

Key flags:

- `--format drypoint-lean-paranoid-v1` (default) emits the native schema including `theorems_checked` and `theorem_statements_blake3`.
- `--format durer-v1` emits `durer-lean-paranoid-v1` (requires `--sign-key`).
- `--canary-theorem` is mandatory whenever `--sign-key` or `--out-attestation` is passed.
- `--artifact-digest <hex>` and `--artifact-path <path>` are mutually exclusive.
- `--official-only` restricts replay to `lean4_official` (mutually exclusive with `--paranoid`).
- `--dev-allow-unconfined` disables strict Linux Landlock/`bwrap` enforcement for local non-Linux development only; never use in production CI or signing.

To probe Linux sandbox readiness directly before running `check`:

```bash
drypoint sandbox-check --canary-path /etc/drypoint-denied-canary
```

---

## 7. Offline Attestation Verification (`verify-attestation`)

`verify-attestation` auto-detects both `drypoint-lean-paranoid-v1` and `durer-lean-paranoid-v1`, verifies the Ed25519 signature strictly, enforces the 3-axiom allowlist and kernel quorum, and optionally pins the witness pubkey, artifact digest, solution digest, and theorem names:

```bash
# Verify a Durer v1.0 attestation with pinned BLAKE3 digests
drypoint verify-attestation \
  --file durer_attestation.json \
  --pubkey-hex <64-char-ed25519-pubkey-hex> \
  --expected-artifact-digest <64-char-blake3-hex> \
  --expected-solution-digest <64-char-blake3-hex> \
  --profile paranoid

# Verify a native drypoint attestation and pin required theorem names
drypoint verify-attestation \
  --file drypoint_attestation.json \
  --expected-theorem Drypoint.Solution.candidate_measured_tv_safe \
  --expected-theorem Drypoint.Solution.candidate_measured_tv_chain_bound \
  --profile paranoid
```

Note: `--expected-theorem` is supported on `drypoint-lean-paranoid-v1` attestations only; `durer-lean-paranoid-v1` does not include `theorems_checked` and fails closed if `--expected-theorem` is passed.

---

## 8. Downstream Pinning

### Lean 4 (`lakefile.toml`)

```toml
[[require]]
name = "drypoint"
git = "https://github.com/david-engelmann/drypoint.git"
rev = "v0.4.0"
```

### Rust (`Cargo.toml`)

```toml
[dependencies]
drypoint-gate = "0.4"
```

Check `crates/drypoint-gate/src/lib.rs` for the full exported API surface, including `audit_lean_directory`, `verify_measured_tv_envelope`, `DriftRegime`, `run_paranoid_verification`, `sign_durer_lean_attestation`, and `verify_durer_lean_attestation`.

---

## 9. See Also

- [`docs/ARCHITECTURE.md`](ARCHITECTURE.md) -- pipeline internals, lexer defenses, confinement, and wire schemas
- [`docs/THEOREM_GUIDE.md`](THEOREM_GUIDE.md) -- guided tour of all 16 Lean modules and 87 theorems
- [`examples/README.md`](../examples/README.md) -- checked-in JSON fixtures and runnable shell scripts
