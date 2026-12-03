#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/tabularasa_verify.XXXXXX")"
cleanup() {
  rm -rf "$TMP_DIR"
}
trap cleanup EXIT

echo "=== [1/6] Protected File Integrity Check (SHA-256) ==="
EXPECTED_EPB="1d2aeb68e76bf176610405264d206d671347340a1306290a870422678ae99496"
EXPECTED_NCR="0fb3b6b1045188e840e39b5914dd09f58325228cc005cc5434c9fc0ad96ecdfd"
ACTUAL_EPB="$(shasum -a 256 Discovered/ExactPhaseBoundary.lean | awk '{print $1}')"
ACTUAL_NCR="$(shasum -a 256 Discovered/NonCyclotomicRingCertifier.lean | awk '{print $1}')"
if [[ "$ACTUAL_EPB" != "$EXPECTED_EPB" ]]; then
  echo "FAIL: Discovered/ExactPhaseBoundary.lean SHA-256 mismatch: $ACTUAL_EPB" >&2
  exit 1
fi
if [[ "$ACTUAL_NCR" != "$EXPECTED_NCR" ]]; then
  echo "FAIL: Discovered/NonCyclotomicRingCertifier.lean SHA-256 mismatch: $ACTUAL_NCR" >&2
  exit 1
fi
echo "PASS: ExactPhaseBoundary.lean and NonCyclotomicRingCertifier.lean match baseline SHA-256."

echo "=== [2/6] Theorem Guard Coverage & Hygiene Check ==="
python3 - <<'PY'
import re, sys

modules = [
    ("Discovered/ExactPhaseBoundary.lean", 26),
    ("Discovered/NonCyclotomicRingCertifier.lean", 46),
    ("Discovered/PrimeDegreeIrreducibility.lean", 85),
    ("Discovered/SntrupCorrectness.lean", 26),
    ("Discovered/NistSpGaloisRigidity.lean", 15),
    ("Discovered/BalancedTrinomialPhaseTransition.lean", 33),
]
forbidden_re = re.compile(r"\b(sorry|native_decide|omega|Classical\.choice|Quot\.sound|funext|set_option|Mathlib)\b")

def strip_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

total = 0
for path, expected_count in modules:
    with open(path, encoding="utf-8") as f:
        text = f.read()
    pub = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_]+)", text, re.M)
    guarded = set(re.findall(r"#guard_msgs in #print axioms ([A-Za-z0-9_]+)", text))
    missing = [t for t in pub if t not in guarded]
    if len(pub) != expected_count or missing:
        print(f"FAIL: {path}: pub={len(pub)} (expected {expected_count}), missing={missing}", file=sys.stderr)
        sys.exit(1)
    code = strip_comments(text)
    bad = forbidden_re.findall(code)
    if bad:
        print(f"FAIL: {path}: forbidden tokens in executable code: {bad}", file=sys.stderr)
        sys.exit(1)
    total += len(pub)
    print(f"PASS: {path} ({len(pub)}/{len(pub)} guarded, zero forbidden tokens)")
print(f"PASS: All {total}/{total} public theorems guarded and clean.")
PY

echo "=== [3/6] Lean 4 Kernel Build (lake build --wfail) ==="
lake build --wfail

echo "=== [4/6] Soundness & Regression Test Suite (lake exe tabularasa test) ==="
lake exe tabularasa test

echo "=== [5/6] Standalone CLI Ring Certifier Live Kernel Tests ==="
python3 -B tools/ring-certifier/certify_ring.py \
  --poly=-1,0,-1,0,0,1 --with-galois --out "$TMP_DIR/cert_ntru5.lean" --verify
python3 -B tools/ring-certifier/certify_ring.py \
  --trinomial 23 157 --sntrup-w 9 --out "$TMP_DIR/cert_ntru23.lean" --verify
python3 -B tools/ring-certifier/certify_ring.py \
  --trinomial 101 491 --sntrup-w 30 --out "$TMP_DIR/cert_ntru101.lean" --verify

echo "=== [6/6] Release Bundle Tectonic Build Checks ==="
if ! command -v tectonic >/dev/null 2>&1; then
  echo "FAIL: tectonic not found on PATH." >&2
  exit 1
fi
mkdir -p "$TMP_DIR/arxiv_bundle" "$TMP_DIR/eprint_bundle"
tar -xzf release/arxiv_exact_phase_boundary.tar.gz -C "$TMP_DIR/arxiv_bundle"
(cd "$TMP_DIR/arxiv_bundle" && tectonic main.tex >/dev/null)
test -s "$TMP_DIR/arxiv_bundle/main.pdf"
echo "PASS: release/arxiv_exact_phase_boundary.tar.gz compiled cleanly."

tar -xzf release/eprint_ntru_prime_certifier.tar.gz -C "$TMP_DIR/eprint_bundle"
(cd "$TMP_DIR/eprint_bundle" && tectonic main.tex >/dev/null)
test -s "$TMP_DIR/eprint_bundle/main.pdf"
echo "PASS: release/eprint_ntru_prime_certifier.tar.gz compiled cleanly."

mkdir -p "$TMP_DIR/eprint_chiral_bundle"
tar -xzf release/eprint_chiral.tar.gz -C "$TMP_DIR/eprint_chiral_bundle"
(cd "$TMP_DIR/eprint_chiral_bundle" && tectonic main.tex >/dev/null)
test -s "$TMP_DIR/eprint_chiral_bundle/main.pdf"
echo "PASS: release/eprint_chiral.tar.gz compiled cleanly."

echo "=== ALL 6 VERIFICATION STAGES PASSED ==="
