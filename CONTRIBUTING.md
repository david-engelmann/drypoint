# Contributing to drypoint

Contributions are welcome under the [Apache-2.0](LICENSE) license.

## Engineering Standards

1. **Zero `sorry` / Minimal Axioms**: Every declaration under `Drypoint/` must compile on `leanprover/lean4:v4.36.0` using only `propext`, `Quot.sound`, and `Classical.choice`.
2. **Rust Hygiene**: All crates target Rust `edition = "2024"` and must pass:
   - `cargo fmt --all -- --check`
   - `cargo clippy --workspace --all-targets -- -D warnings`
   - `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps`
   - `cargo test --workspace --locked`
   - `cargo deny check advisories bans licenses sources`
3. **Fail-Closed Discipline**: Never introduce `--best-effort` confinement fallbacks, `Nat` truncated subtraction `∸` in specifications, or `@[extern]` FFI inside core `Drypoint/`.
4. **Repository Hygiene**: Keep all paths ASCII-only and never commit editor/agent sidecar files (`.agents/`, `.claude/`, `.grok/`, `.opencode/`, `.pi/`, `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `GROK.md`).
