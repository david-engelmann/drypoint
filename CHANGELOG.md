# Changelog

All notable changes to `drypoint` are documented in this file.

## [0.1.0] - 2026-12-14

### Added
- Extracted and vendor-neutralized the 10-module Lean 4.36.0 + Mathlib `v4.36.0` ML safety foundation under `Drypoint/`.
- Added `Drypoint.AnytimeEValue` (finite-horizon optional stopping, Ville's inequality, sequential e-value gate) and `Drypoint.TorchSSA` (pure-Lean SSA tensor graph lowering).
- Added isolated `extensions/` sub-workspaces for `FloatLib` (`float_decide`), `LeanCert` (`trust := kernel`), and `TorchLean`.
- Added Rust workspace crates `drypoint-gate`, `drypoint`, and `drypoint-cli` (`edition = "2024"`):
  - Comment- and string-aware Lean token gate (`audit_lean_source`) blocking `#eval`, `#reduce`, `initialize`, `builtin_initialize`, `@[extern]`, `@[implemented_by]`, `@[csimp]`, `sorry`, `sorryAx`, `native_decide`, compiler-trust axioms, `unsafe`, `opaque`, syntax/macro hijacks, and `Nat` monus `∸`.
  - Strict 5-kernel `comparator.json` validator and multi-kernel `--paranoid` verifier (`lean4_official`, `nanoda`, `lean4lean`, `con-leche`, `con-ron`) with Landlock `ABI >= 4` / `bwrap` confinement and banned `--best-effort`.
  - Ed25519 `drypoint-lean-paranoid-v1` witness attestation signer & verifier.
  - `Pantograph` JSON-RPC + local `v4.36.0` `Loogle` MCTS 5-round compiler-error repair hooks.
