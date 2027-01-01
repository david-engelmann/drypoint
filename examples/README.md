# Drypoint Runnable Examples

This directory contains checked-in JSON fixtures and self-contained shell scripts exercising `drypoint-cli` end-to-end without requiring Lean compilation or Linux Landlock.

## Fixtures

| File | Schema / Purpose | Used By |
| :--- | :--- | :--- |
| `metrics_measured_tv.json` | Sample multi-round measured-TV metrics (`3` rounds, `round_tv = 0.045`, `total_tv = 0.074`, `n_anchors = 512`, 64-char BLAKE3 digests) | `generate-solution --measured-tv`, `digest` |
| `metrics_v02.json` | Sample `v0.2` KL-budgeted metrics (`kl_budget = 0.003362`, `eps_logit_inf_max = 0.082`, `evalue_product = 1.0`) | `generate-solution --strict-logit --include-evalue` |
| `verify_measured_tv_input.json` | Complete Binary32 matrix, negative canary, per-round TV array (`[0.03, 0.04, 0.02]`), total TV (`0.074`), and anchor/digest payload | `verify-measured-tv` |

## Runnable Scripts

Run either script from anywhere; both resolve the repository root automatically.

| Script | Steps Executed |
| :--- | :--- |
| `01_static_gate_and_measured_tv.sh` | Runs `audit-lean --dir Drypoint`, `audit-comparator --file comparator.json --profile paranoid`, `verify-measured-tv --input examples/verify_measured_tv_input.json`, and `generate-solution --metrics examples/metrics_measured_tv.json --measured-tv --out "$TMPDIR/MeasuredSolution.lean"` |
| `02_digest_and_keygen.sh` | Computes canonical BLAKE3 `digest` on `examples/metrics_measured_tv.json` and generates a mode-`0600` Ed25519 witness key via `keygen` inside a temporary directory |

```bash
./examples/01_static_gate_and_measured_tv.sh
./examples/02_digest_and_keygen.sh
```
