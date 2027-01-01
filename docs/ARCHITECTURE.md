# Drypoint Architecture

`drypoint` is a standalone, vendor-neutral **Lean 4.36.0 + Mathlib `v4.36.0` theorem library** paired with a **fail-closed Rust `--paranoid` verifier** (`drypoint-gate` + `drypoint-cli`). Every candidate proof certificate must pass six sequential fail-closed stages before an Ed25519 witness attestation is signed.

```text
Candidate Solution.lean + comparator.json + artifact payload
  |
  v
[Stage 1] Hardened Static Gate          (crates/drypoint-gate/src/lexer.rs)
  |
  v
[Stage 2] Comparator & Negative Canary  (crates/drypoint-gate/src/comparator.rs, kernel.rs)
  |
  v
[Stage 3] Strict Linux Confinement      (crates/drypoint-gate/src/sandbox.rs)
  |
  v
[Stage 4] Unanimous 5-Kernel Replay     (crates/drypoint-gate/src/kernel.rs)
  |
  v
[Stage 5] 3-Axiom Allowlist & Cone Hash (crates/drypoint-gate/src/kernel.rs)
  |
  v
[Stage 6] Signed Ed25519 Witness        (crates/drypoint-gate/src/attestation.rs)
```

Passing `--best-effort` anywhere on the CLI is unconditionally rejected via `reject_best_effort` (`DrypointError::BestEffortForbidden`).

---

## Six-Stage Fail-Closed Verification Pipeline

### Stage 1: Hardened Static Gate (`lexer.rs`)

Before any Lean process is spawned, `drypoint_gate::audit_lean_source` parses the candidate source out-of-process with a dedicated Lean 4 lexer (`lex_lean_tokens`). Unlike regex scanners, it tracks:

- Line comments (`-- ...`) and arbitrarily nested block comments (`/- ... /- ... -/ ... -/`).
- Guillemet-quoted identifiers (`<<...>>`, Unicode U+00AB / U+00BB) so tokens such as `<<-->>` or `<< /- >>` cannot open fake comments.
- Character literals (`'a'`, `'\n'`, `'\''`, `'\x41'`, `'\u0041'`) so `'"'` cannot desync string tracking.
- String literals (`"..."`) with escape handling, plus recursive lexing of `{...}` bodies inside interpolated strings (`s!"..."` and `m!"..."`), including nested interpolations.
- Attribute blocks (`@[...]`) with bracket-depth tracking, inspecting for `extern`, `implemented_by`, and `csimp` words.
- Unterminated block comments, string literals, guillemet identifiers, attribute blocks, and string interpolations, all of which fail closed immediately.
- Token budget enforcement (`MAX_LEAN_TOKENS = 5_000_000` by default) and non-empty source checks.
- No line-skipping after `set_option`: `set_option pp.all true in axiom evil : False` is fully scanned.

For directory audits (`audit_lean_directory`), symlinks anywhere in the target tree are rejected via `symlink_metadata`, and empty directories fail closed. Results can be exported as SARIF 2.1.0 via `render_audit_sarif`.

#### Blocked Attack Surface Categories

1. **Placeholder and axiom forgery**: `sorry`, `admit`, `sorryAx`, raw `axiom` declarations (unless explicitly allowed by policy).
2. **Compiler and FFI escapes**: `native_decide`, `extern`, `implemented_by`, `csimp` (caught both as standalone words and inside `@[...]` / `attribute [...]`), `Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `debug.skipKernelTC`, `skipKernelTC`, `leancert.trust "native"` / `native`.
3. **Parser and macro hijacks**: `macro`, `macro_rules`, `syntax`, `declare_syntax_cat`, `elab`, `elab_rules`, `notation`, `notation3`, `infix`, `infixl`, `infixr`, `prefix`, `postfix`.
4. **Meta-execution hooks**: `#eval`, `#eval!`, `#reduce`, `initialize`, `builtin_initialize`, `run_cmd`, `run_elab`, `run_meta`, `run_tac`, `by_elab`.
5. **Lexer smuggling vectors**: `set_option ... in`, interpolated `s!"{(sorry : Nat)}"`, nested interpolations, multiline interpolations with `--`, guillemet comments `<<-->>`, quote strings `"--"` / `"/-"`, and unterminated delimiters.
6. **Arithmetic and partiality traps**: `Nat.sub`, truncated monus operator (U+2238), `partial`, `opaque` (when `forbid_opaque = true`, the default), and `unsafe`.

The end-to-end test suite in `crates/drypoint-gate/tests/end_to_end.rs` (`adversarial_lexer_blocks_all_bypass_vectors_and_allows_clean_code`) verifies **26 adversarial bypass samples** alongside 6 clean doc-comment, nested-comment, char-literal, string-literal, dotted-identifier, and benign interpolation controls.

---

### Stage 2: Comparator Policy and Anti-Vacuity Canary (`comparator.rs`, `kernel.rs`)

`audit_comparator_config` validates `comparator.json` fail-closed:

- Requires `paranoid: true`.
- If `lean_version` is present, requires `"leanprover/lean4:v4.36.0"`.
- Requires `permitted_axioms` to equal exactly `{"Classical.choice", "Quot.sound", "propext"}`.
- Requires `forbidden_axioms` to include all four banned axioms: `sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool`, and `Lean.ofReduceNat`.
- Under `VerificationProfile::Paranoid`, requires all five kernels: `lean4_official`, `nanoda`, `lean4lean`, `con-leche`, and `con-ron`. Under `VerificationProfile::OfficialOnly`, requires `lean4_official`.
- Rejects any unknown kernel identifier.

When signing or writing an attestation, `drypoint check` strictly requires `--canary-theorem` and refuses to sign unless `report.canary_verified == true`. This prevents vacuous specifications that trivially accept corrupt candidates (for example, `Drypoint.Gate.specification_rejects_bad_canary` and `Drypoint.Gate.specification_rejects_bad_tv_canary`).

---

### Stage 3: Strict Linux Confinement (`sandbox.rs`)

In `ConfinementMode::StrictLinux` (the default for `drypoint check`):

- **Landlock ABI >= 4** (`MIN_LANDLOCK_ABI = 4`): `apply_landlock_ruleset` invokes `SYS_LANDLOCK_CREATE_RULESET` (444), `SYS_LANDLOCK_ADD_RULE` (445), `prctl(PR_SET_NO_NEW_PRIVS, 1)`, and `SYS_LANDLOCK_RESTRICT_SELF` (446), scoping both filesystem access (`EXEC`, `READ`, `WRITE`) and TCP network access (`handled_access_net = (1 << 0) | (1 << 1)`). Missing Landlock or ABI < 4 fails closed (`LandlockUnavailable` / `LandlockAbiTooLow`).
- **Bubblewrap (`bwrap`) isolation**: `BwrapCommandSpec::build_args` enforces `--unshare-pid`, `--unshare-net`, `--unshare-ipc`, `--new-session`, `--die-with-parent`, `--clearenv`, fresh `--proc /proc`, `--dev /dev`, `--tmpfs /tmp`, explicit `--ro-bind` / `--bind` mounts, and explicit `--setenv` pairs.
- **Pre-flight `EACCES` canary**: `run_preflight_eacces_canary` attempts to open a denied path for writing/creation and requires `EACCES`, `EROFS`, or `EPERM` (`PermissionDenied`). If file creation succeeds, the stray file is removed and verification aborts with `DrypointError::CanaryEscapeDetected`.

Non-Linux hosts return `DrypointError::UnsupportedPlatform` in strict mode; local development outside Linux requires passing `--dev-allow-unconfined` explicitly.

---

### Stage 4: Unanimous 5-Kernel Replay (`kernel.rs`)

`KernelBinaryPaths::discover` locates `lake` (on `PATH` or `~/.elan/bin/lake`), `lean4lean`, `con-leche`, `con-ron`, `nanoda_bin` (falling back to `nanoda`), `lean4export`, and `bwrap`.

Under `VerificationProfile::Paranoid`, every candidate artifact must be accepted unanimously by all five independent Lean 4 kernels:

| Kernel ID (`drypoint` / `comparator.json`) | Kernel ID (`durer-v1`) | Binary | Role |
| :--- | :--- | :--- | :--- |
| `lean4_official` | `lean4_official` | `lake env lean` | Official C++ Lean 4 kernel |
| `nanoda` | `nanoda` | `nanoda_bin` / `nanoda` | Independent Rust kernel (via `lean4export`) |
| `lean4lean` | `lean4lean` | `lean4lean` | Self-hosted Lean 4 kernel |
| `con-leche` | `con_leche` | `con-leche` | Independent external checker |
| `con-ron` | `con_ron` | `con-ron` | Independent external checker |

A single kernel failure, timeout, or missing binary sets `report.passed = false` and blocks signing.

---

### Stage 5: 3-Axiom Allowlist and Statement Pinning (`kernel.rs`)

Every checked theorem and the negative canary are inspected via `#print axioms` (`parse_print_axioms_output`). Only the three standard Lean axioms are permitted:

- `propext`
- `Quot.sound`
- `Classical.choice`

Any other axiom (including `sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, or user-declared axioms) fails verification. `extract_theorem_statements_blake3` hashes the checked theorem declarations into `theorem_statements_blake3` so verifiers can detect theorem-statement tampering independently of file formatting.

---

### Stage 6: Signed Ed25519 Witness Attestation (`attestation.rs`)

Signing keys are generated from OS entropy (`getrandom`) and saved with strict `0600` permissions on Unix (`enforce_keyfile_permissions` rejects any group/other permission bits, `mode & 0o077 != 0`).

Canonical artifact digests (`compute_canonical_dir_digest` / `compute_artifact_digest`):

- Reject symlinks anywhere in the target path or directory tree via `fs::symlink_metadata`.
- Hash every regular payload file with BLAKE3, sorted by forward-slash relative path, skipping root `attestation.json` and `durer.receipt.sig` to match Durer `v1.0` canonical manifests.
- Serialize the sorted `BTreeMap<String, String>` as JSON and compute its BLAKE3 hex digest.

Both wire schemas use `#[serde(deny_unknown_fields)]` and strict Ed25519 signature verification (`VerifyingKey::verify_strict`).

#### Wire Schema Comparison

| Property | `drypoint-lean-paranoid-v1` | `durer-lean-paranoid-v1` |
| :--- | :--- | :--- |
| CLI flag | `--format drypoint-lean-paranoid-v1` (default) | `--format durer-v1` |
| Signed message | `DRYPOINT-WITNESS-V1\0` + compact JSON of `LeanParanoidPayload` | `durer-lean-paranoid-v1:` + lowercase 64-char BLAKE3 hex of canonical sorted JSON |
| Kernel identifiers | `lean4_official`, `nanoda`, `lean4lean`, `con-leche`, `con-ron` | `lean4_official`, `nanoda`, `lean4lean`, `con_leche`, `con_ron` |
| Key fields | `payload` (`schema`, `witness_id`, `role`, `lean_version`, `artifact_digest_hex`, `comparator_blake3`, `solution_blake3`, `challenge_blake3`, `canary_verified`, `theorems_checked`, `theorem_statements_blake3`, `axioms_observed`, `kernels_passed`), `pubkey_hex`, `signature_hex` | `schema`, `verifier_id`, `verifier_pubkey_hex`, `lean_toolchain`, `artifact_digest_hex`, `solution_blake3_hex`, `kernels_passed`, `axioms_used`, `negative_canary_rejected`, `overall_pass`, `signature_hex` |
| Downstream interop | Native `drypoint verify-attestation` with `--expected-theorem` support | Bit-for-bit compatible with Durer's `verify_external_lean_attestation` |

Note that `durer-lean-paranoid-v1` does not carry `theorems_checked`, so passing `--expected-theorem` when verifying a `durer-v1` file fails closed with `AttestationRejected`.

---

## Crate Layout

| Crate | Path | Responsibility |
| :--- | :--- | :--- |
| `drypoint` | `crates/drypoint` | Umbrella crate re-exporting `drypoint-gate` |
| `drypoint-gate` | `crates/drypoint-gate` | Lexer, SARIF emitter, comparator auditor, envelopes & `DriftRegime` presets, codegen, Landlock/bwrap sandbox, 5-kernel orchestrator, Ed25519 attestation, Loogle & prover client |
| `drypoint-cli` | `crates/drypoint-cli` | `drypoint` CLI exposing all 13 subcommands |

Core Lean modules live under `Drypoint/` (16 pure Lean 4.36.0 files, 87 theorems, zero `sorry`, zero `@[extern]`). External solver bridges stay isolated under `extensions/`.
