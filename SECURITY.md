# Security Policy

## Reporting a Vulnerability

Please report soundness holes in Lean specifications, static-gate lexer bypasses, confinement escapes, or cryptographic verification flaws privately to the maintainer rather than opening a public issue with exploit payloads.

## Threat Model & Fail-Closed Guarantees

- **Static Gate**: Blocks `sorry`, `sorryAx`, `native_decide`, `Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `#eval`, `#reduce`, `initialize`, `@[extern]`, `@[implemented_by]`, `@[csimp]`, `opaque`, `unsafe`, macro/notation hijacks, `set_option debug.skipKernelTC`, and `Nat` monus `∸`.
- **Anti-Vacuity**: Every envelope specification must prove a negative refutation canary (`specification_rejects_bad_canary`) before `drypoint` will emit an Ed25519 `LeanParanoid` attestation.
- **Confinement**: Production verification on Linux enforces Landlock `ABI >= 4`, pre-flight `EACCES` canary validation, and unshared `bwrap` namespaces; passing `--best-effort` terminates with exit code `2`.
