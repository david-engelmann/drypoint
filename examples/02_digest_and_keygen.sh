#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

TMP_WORK="$(mktemp -d "${TMPDIR:-/tmp}/drypoint-ex02.XXXXXX")"
trap 'rm -rf "$TMP_WORK"' EXIT

KEY_PATH="$TMP_WORK/witness.key"

echo "[1/2] digest --path examples/metrics_measured_tv.json"
cargo run --quiet -p drypoint-cli -- digest --path examples/metrics_measured_tv.json

echo "[2/2] keygen --out $KEY_PATH"
cargo run --quiet -p drypoint-cli -- keygen --out "$KEY_PATH"

MODE=""
if stat -f '%Lp' "$KEY_PATH" >/dev/null 2>&1; then
  MODE="$(stat -f '%Lp' "$KEY_PATH")"
else
  MODE="$(stat -c '%a' "$KEY_PATH")"
fi
echo "  keyfile mode: $MODE"
test "$MODE" = "600"
echo "OK: deterministic BLAKE3 digest and mode-0600 Ed25519 keygen succeeded."
