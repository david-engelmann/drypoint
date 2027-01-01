#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

TMP_WORK="$(mktemp -d "${TMPDIR:-/tmp}/drypoint-ex01.XXXXXX")"
trap 'rm -rf "$TMP_WORK"' EXIT

OUT_LEAN="$TMP_WORK/MeasuredSolution.lean"

echo "[1/4] audit-lean --dir Drypoint"
cargo run --quiet -p drypoint-cli -- audit-lean --dir Drypoint > "$TMP_WORK/audit_lean.json"
echo "  passed: $(grep -m1 '"passed"' "$TMP_WORK/audit_lean.json" | tr -d ' ,')"

echo "[2/4] audit-comparator --file comparator.json --profile paranoid"
cargo run --quiet -p drypoint-cli -- audit-comparator --file comparator.json --profile paranoid > "$TMP_WORK/audit_comp.json"
echo "  passed: $(grep -m1 '"passed"' "$TMP_WORK/audit_comp.json" | tr -d ' ,')"

echo "[3/4] verify-measured-tv --input examples/verify_measured_tv_input.json"
cargo run --quiet -p drypoint-cli -- verify-measured-tv --input examples/verify_measured_tv_input.json > "$TMP_WORK/verify_tv.json"
echo "  passed: $(grep -m1 '"passed"' "$TMP_WORK/verify_tv.json" | tr -d ' ,')"

echo "[4/4] generate-solution --metrics examples/metrics_measured_tv.json --measured-tv --out $OUT_LEAN"
cargo run --quiet -p drypoint-cli -- generate-solution \
  --metrics examples/metrics_measured_tv.json \
  --measured-tv \
  --out "$OUT_LEAN" > /dev/null

test -s "$OUT_LEAN"
echo "  wrote: $OUT_LEAN ($(wc -l < "$OUT_LEAN" | tr -d ' ') lines)"
echo "OK: static gate, comparator audit, measured-TV check, and codegen succeeded."
