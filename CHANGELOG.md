# Changelog

All notable changes to `drypoint` are documented in this file.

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
