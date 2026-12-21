## Summary
Brief description of what this PR changes and why.

## Checklist
- [ ] Pure `Drypoint/` modules contain zero `sorry`, zero custom axioms, and no `@[extern]` / C FFI.
- [ ] Any new envelope specification includes a provable anti-vacuity negative canary.
- [ ] `lake build Drypoint` succeeds cleanly.
- [ ] `cargo fmt --all -- --check` passes.
- [ ] `cargo clippy --workspace --all-targets -- -D warnings` passes.
- [ ] `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps` passes.
- [ ] `cargo test --workspace --locked` passes.
- [ ] `cargo deny check advisories bans licenses sources` passes.
- [ ] All tracked paths are ASCII-only with no editor/agent sidecar files.
