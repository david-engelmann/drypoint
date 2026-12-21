# Security Policy

## Reporting a Vulnerability

Please report soundness holes in Lean specifications, static-gate lexer bypasses, confinement escapes, or cryptographic verification flaws privately via [GitHub Private Vulnerability Reporting](https://github.com/david-engelmann/drypoint/security/advisories/new) rather than opening a public issue with exploit payloads.

## Threat Model & Fail-Closed Guarantees

- **Hardened Static Gate (`drypoint_gate::lexer`)**: Comment-, string-, char-literal-, guillemet- (`«...»`), and interpolation-aware (`s!"..."` / `m!"..."` scanned recursively) token gate. Fails closed on unterminated comments, strings, guillemets, or interpolations, and blocks `sorry`, `admit`, `sorryAx`, `native_decide`, `Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `#eval`, `#eval!`, `#reduce`, `initialize`, `builtin_initialize`, `extern`, `implemented_by`, `csimp` (both `@[...]` and bare `attribute [...]`), `partial`, `opaque`, `unsafe`, macro/syntax/notation hijacks (`macro`, `macro_rules`, `syntax`, `declare_syntax_cat`, `elab`, `elab_rules`, `notation`, `notation3`, `infix`, `infixl`, `infixr`, `prefix`, `postfix`), meta-execution (`run_cmd`, `run_elab`, `run_meta`, `run_tac`, `by_elab`), `debug.skipKernelTC` / `skipKernelTC`, token-lookahead `leancert.trust "native"`, `Nat.sub`, and `Nat` monus `∸`. Does not skip the remainder of a line after `set_option`.
- **Anti-Vacuity Canaries**: Envelope specifications must prove negative refutation canaries (`specification_rejects_bad_canary`, `specification_rejects_bad_tv_canary`) and numerical envelope checks (`verify_commit_envelope_numerics`, `verify_measured_tv_envelope`) must reject a bad canary before `drypoint` emits an Ed25519 attestation.
- **Canonical Digests & Strict Signatures**: Directory hashing (`hash_payload_directory`, `compute_canonical_dir_digest`) and `compute_artifact_digest` reject symlinks fail-closed via `symlink_metadata`, exclude root `attestation.json` and `durer.receipt.sig`, enforce strict 64-char hex digests with no whitespace, and verify Ed25519 signatures with `verify_strict`. Private key files must be mode `0600` or stricter on Unix.
- **Confinement**: Production verification on Linux enforces Landlock `ABI >= 4`, pre-flight `EACCES` canary validation, and unshared `bwrap` namespaces; passing `--best-effort` terminates immediately with exit code `2`.
