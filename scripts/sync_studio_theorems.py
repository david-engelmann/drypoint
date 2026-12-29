#!/usr/bin/env python3
"""Synchronize all Lean theorems/lemmas from Drypoint/*.lean into site/index.html.

Parses all 16 Lean modules under Drypoint/ (stripping line/block comments),
extracts every `theorem` and `lemma` name plus a concise declaration signature,
and injects the generated `MODULES` array into site/index.html between the
`// BEGIN:GENERATED_MODULES` and `// END:GENERATED_MODULES` markers.

Usage:
    python3 scripts/sync_studio_theorems.py          # rewrite site/index.html
    python3 scripts/sync_studio_theorems.py --check  # verify 100% sync without writing
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "Drypoint"
INDEX_HTML = REPO_ROOT / "site" / "index.html"

BEGIN_MARKER = "// BEGIN:GENERATED_MODULES"
END_MARKER = "// END:GENERATED_MODULES"

# Curated category + summary metadata per module; theorem lists and counts are
# always generated directly from Drypoint/*.lean.
MODULE_META: dict[str, tuple[str, str]] = {
    "Challenge": (
        "Envelopes",
        "Rational CommitEnvelope, SafeWeightCommit, StrictLogitEnvelope, MeasuredTVEnvelope, and anti-vacuity negative canaries.",
    ),
    "MultiRoundEnvelope": (
        "Envelopes",
        "Pinsker per-round TV bound, linear multi-round drift envelope, measured-TV chain cap (3 x 0.068 <= 0.205), Amendment 1 breach proof, and regime-scoped hybrid/SFT caps.",
    ),
    "ModularLipschitz": (
        "Envelopes",
        "Geometric step-budget decay bounded by asymptotic logit ceiling (0.082) and KL ceiling (0.003362).",
    ),
    "MultiLayerLipschitz": (
        "Envelopes",
        "Residual chain Lipschitz composition prod(1 + alpha_l * L_l) and paired promotion/retention gates.",
    ),
    "NullSpaceFP32": (
        "Geometry",
        "Exact rational Binary32 (2^-24) vs BF16 (2^-8) Higham inner-product rounding separation.",
    ),
    "CoDeLoRA": (
        "Geometry",
        "Orthogonal subspace Pythagorean accumulation and harmonic Frobenius drift bounds.",
    ),
    "MuonOGD": (
        "Geometry",
        "Primal-dual subspace orthogonality and weak duality for spectral RMS steps.",
    ),
    "StiefelLanding": (
        "Geometry",
        "Q-linear Stiefel landing contraction (gamma = 1/3) and orthogonality defect reduction.",
    ),
    "TinyLoRASubspace": (
        "Geometry",
        "Low-rank subspace linear scaling and Cauchy-Schwarz entry bounds.",
    ),
    "TorchSSA": (
        "Geometry",
        "Pure-Lean SSA tensor graph lowering to residual Lipschitz chains and cumulative FP32 residuals.",
    ),
    "AnytimeEValue": (
        "Safety",
        "Finite-horizon optional stopping, Ville inequality, sequential e-value gate, and mixture-betting product martingales.",
    ),
    "FastPathKL": (
        "Safety",
        "Quadratic softmax logit-shift KL bound and exact lossless speculative rejection sampling identity.",
    ),
    "PVGStackelberg": (
        "Safety",
        "Prover-Verifier Game completeness/soundness equivalence to Stackelberg equilibrium.",
    ),
    "MechanisticSafety": (
        "Safety",
        "Reparameterization-invariant Fisher-Rao IGS, Delta-Crosscoder unit interval bound, and CPR monotonicity.",
    ),
    "OffPolicyMasking": (
        "Safety",
        "Batch-32 speculation shutoff, DAPO clipped IS ratio bounds, and stale sequence KL masking.",
    ),
    "SleepConsolidation": (
        "Safety",
        "Quadratic IPO loss, sleep reset cycle budget, deflation monotonicity, and episodic-vs-parametric memory routing.",
    ),
}

# Preferred display order matching README table.
MODULE_ORDER: list[str] = list(MODULE_META.keys())

REQUIRED_SPOT_CHECKS: tuple[str, ...] = (
    "expectation_nonneg",
    "runningProduct_nonneg",
    "supermartingale_expectation_le_one",
    "optional_stopping_bounded",
    "evalue_alarm_blocks_commit",
    "unit_evalue_passes_gate",
    "bet_factor_nonneg",
    "reference_candidate_strict",
)

DECL_RE = re.compile(
    r"(?m)^(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.']+)"
)


def strip_lean_comments(src: str) -> str:
    """Strip Lean line (`--`) and nested block (`/- ... -/`) comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                i += 2
                if depth == 0:
                    out.append(" ")
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
            continue
        if src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if ch == '"':
            in_str = True
        out.append(ch)
        i += 1
    return "".join(out)


def extract_module_theorems(path: Path) -> list[dict[str, str]]:
    """Extract all theorem/lemma names and compact signatures from a Lean file."""
    cleaned = strip_lean_comments(path.read_text(encoding="utf-8"))
    results: list[dict[str, str]] = []
    for match in DECL_RE.finditer(cleaned):
        name = match.group(1)
        start = match.end()
        # Scan up to top-level `:=` or `where` for a concise signature preview.
        depth = 0
        in_str = False
        end = len(cleaned)
        pos = start
        while pos < len(cleaned):
            ch = cleaned[pos]
            if in_str:
                if ch == "\\" and pos + 1 < len(cleaned):
                    pos += 2
                    continue
                if ch == '"':
                    in_str = False
                pos += 1
                continue
            if ch == '"':
                in_str = True
                pos += 1
                continue
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0 and cleaned.startswith(":=", pos):
                end = pos
                break
            elif depth == 0 and cleaned.startswith("where", pos):
                before_ok = pos == 0 or not (cleaned[pos - 1].isalnum() or cleaned[pos - 1] in "_.'")
                after = pos + 5
                after_ok = after >= len(cleaned) or not (cleaned[after].isalnum() or cleaned[after] in "_.'")
                if before_ok and after_ok:
                    end = pos
                    break
            pos += 1
        sig = " ".join(cleaned[start:end].split())
        results.append({"name": name, "sig": sig})
    return results


def collect_modules() -> tuple[list[dict[str, object]], list[str]]:
    lean_files = {p.stem: p for p in sorted(LEAN_DIR.glob("*.lean"))}
    ordered_names = [m for m in MODULE_ORDER if m in lean_files]
    for name in sorted(lean_files):
        if name not in ordered_names:
            ordered_names.append(name)

    modules: list[dict[str, object]] = []
    all_theorems: list[str] = []
    for name in ordered_names:
        cat, desc = MODULE_META.get(name, ("Safety", f"Lean 4.36.0 module Drypoint.{name}."))
        entries = extract_module_theorems(lean_files[name])
        thms = [e["name"] for e in entries]
        sigs = {e["name"]: e["sig"] for e in entries}
        all_theorems.extend(thms)
        modules.append(
            {
                "name": name,
                "cat": cat,
                "count": len(thms),
                "desc": desc,
                "thms": thms,
                "sigs": sigs,
            }
        )
    return modules, all_theorems


def render_modules_js(modules: list[dict[str, object]]) -> str:
    lines = [BEGIN_MARKER, "const MODULES = ["]
    for i, mod in enumerate(modules):
        comma = "," if i < len(modules) - 1 else ""
        payload = json.dumps(mod, ensure_ascii=True, separators=(", ", ": "))
        lines.append(f"  {payload}{comma}")
    lines.append("];")
    lines.append(END_MARKER)
    return "\n".join(lines)


def replace_generated_block(html: str, block: str) -> str:
    pattern = re.compile(
        re.escape(BEGIN_MARKER) + r".*?" + re.escape(END_MARKER),
        re.DOTALL,
    )
    if not pattern.search(html):
        raise SystemExit(
            f"error: markers {BEGIN_MARKER!r} .. {END_MARKER!r} not found in {INDEX_HTML}"
        )
    return pattern.sub(lambda _: block, html, count=1)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify site/index.html is strictly in sync with Drypoint/*.lean without modifying it.",
    )
    args = parser.parse_args()

    modules, all_theorems = collect_modules()
    block = render_modules_js(modules)
    html = INDEX_HTML.read_text(encoding="utf-8")

    if args.check:
        pattern = re.compile(
            re.escape(BEGIN_MARKER) + r".*?" + re.escape(END_MARKER),
            re.DOTALL,
        )
        m = pattern.search(html)
        if not m:
            print(f"FAIL: missing markers in {INDEX_HTML}", file=sys.stderr)
            return 1
        current = m.group(0)
        missing = [t for t in all_theorems if json.dumps(t, ensure_ascii=True) not in current]
        spot_missing = [t for t in REQUIRED_SPOT_CHECKS if json.dumps(t, ensure_ascii=True) not in current]
        if missing or spot_missing:
            print(f"FAIL: missing theorems in site/index.html: {missing}", file=sys.stderr)
            if spot_missing:
                print(f"FAIL: missing spot-check theorems: {spot_missing}", file=sys.stderr)
            return 1
        if current != block:
            print(
                "FAIL: site/index.html generated MODULES block differs from Drypoint/*.lean; "
                "run `python3 scripts/sync_studio_theorems.py`",
                file=sys.stderr,
            )
            return 1
        found = len(all_theorems) - len(missing)
        print(f"OK: {len(modules)} modules, {found}/{len(all_theorems)} theorems synced in site/index.html")
        print(f"Spot-check verified ({len(REQUIRED_SPOT_CHECKS)}/{len(REQUIRED_SPOT_CHECKS)}): {', '.join(REQUIRED_SPOT_CHECKS)}")
        return 0

    updated = replace_generated_block(html, block)
    INDEX_HTML.write_text(updated, encoding="utf-8")
    print(f"Updated {INDEX_HTML}: {len(modules)} modules, {len(all_theorems)} theorems")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
