#!/usr/bin/env bash
set -euo pipefail

# Paper 4 verification against a prebuilt OAI harness (28 vendored companion deps + 19 Paper 4 Lean v4.34.1 modules + optional --plane)
# Usage:
#   OAI_HARNESS=/path/to/oai_v4341_harness bash scripts/verify_all.sh [--plane]

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WITH_PLANE=0
for arg in "$@"; do
  case "$arg" in
    --plane) WITH_PLANE=1 ;;
    *) echo "Unknown option: $arg" >&2; exit 2 ;;
  esac
done

DEP_ORDER=(Angles Average CrownJewel1OAIBridge Rate SiteBridge Strong Target Cover Flatten LimitTarget Rectangle Goal Moves Plane Simple Split Columns Wire Graphs Transfer Balanced Limit Weight Obstruction Amplify Select Interpolate Discharge)
MAIN_ORDER=(PentagramSOS BergNikolaev PentagramOAIBridge PentagramGeometry PentagramOperational PentagramTreeBlindness PentagramOperationalRate FiveGoal AlgebraGoal OneGoal CycleForms FiveSites Independence Waves TraceCurve Separate ClassEval DiagonalLaw Generic)
echo "=== [1/4] Comment-stripped forbidden-token scan across lean/ (incl. lean/deps/) ==="
python3 - "$ROOT/lean" "${DEP_ORDER[@]/#/deps/}" "${MAIN_ORDER[@]}" UnconditionalClose <<'PY'
import re, sys
from pathlib import Path
root = Path(sys.argv[1])
pat = re.compile(r"\b(sorry|admit|axiom|implemented_by|extern|native_decide|unsafe)\b")
def strip_lean_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n": i += 1
        elif src[i:i+2] == "/-":
            out.append(" "); depth += 1; i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1; i += 2
        else:
            out.append(src[i] if depth == 0 else ("\n" if src[i] == "\n" else ""))
            i += 1
    return "".join(out)
bad = []
files = sorted(root.rglob("*.lean"))
expected = {root / (m + ".lean") for m in sys.argv[2:]}
if len(expected) != 48 or set(files) != expected:
    sys.exit(f"FAIL: unexpected Lean inventory, differences: {set(files) ^ expected}")
for p in files:
    for ln, line in enumerate(strip_lean_comments(p.read_text(encoding="utf-8")).splitlines(), 1):
        m = pat.search(line)
        if m: bad.append(f"{p.relative_to(root)}:{ln}: {m.group(0)}")
if bad:
    print("\n".join(bad), file=sys.stderr); sys.exit(1)
print(f"OK: Zero forbidden tokens across {len(files)} Lean files.")
PY

echo "=== [2/4] Exact Python verification suites ==="
(
  cd "$ROOT/python"
  python3 -O -E -B verify_pentagram_c5.py
  python3 -O -E -B verify_semiring.py
)

echo "=== [3/4] Pinned Lean build (-DwarningAsError=true) ==="
HARNESS="${OAI_HARNESS:-$HOME/openai-math-lab/oai_v4341/plane_harness}"
if [[ ! -d "$HARNESS" ]]; then
  echo "Set OAI_HARNESS to the prebuilt Lake project described in README.md" >&2
  exit 1
fi
HARNESS="$(cd "$HARNESS" && pwd)"
unset LEAN_PATH
check_checkout() {
  local head
  head="$(git -C "$1" rev-parse HEAD)"
  if [[ "$head" != "$2" ]] || ! git -C "$1" diff --quiet HEAD -- .; then
    echo "Expected clean tracked sources at $2 in $1 (found $head)" >&2
    exit 1
  fi
  echo "  $3 $head"
}
check_checkout "$HARNESS/OAI" 0a7d702ba75db81ba09de7600adeefcd637588c1 openai/math
check_checkout "$HARNESS/.lake/packages/mathlib" d13f23b723b8a846827a245b89c10fc7d3f11612 mathlib
VERSION="$(cd "$HARNESS" && lean --version)"
echo "  $VERSION"
[[ "$VERSION" == "Lean (version 4.34.1,"* ]] || { echo "Expected Lean 4.34.1" >&2; exit 1; }

# Lake must keep the entire OAI namespace in one search root.
OAI_LIB="$HARNESS/.lake/build/lib/lean/OAI"
if [[ "$WITH_PLANE" -eq 1 && ! -f "$OAI_LIB/Hierarchy/Flat.olean" ]]; then
  echo "Missing OAI.Hierarchy.Flat. Build this target in OAI_HARNESS first." >&2
  exit 1
fi
if [[ ! -f "$OAI_LIB/Computability/VPVNP/FlatteningWires.olean" ]]; then
  (cd "$HARNESS" && lake build OAI.Computability.VPVNP.FlatteningWires)
fi
BUILD_TMP="$(mktemp -d)"
trap 'rm -rf "$BUILD_TMP"' EXIT
LP="$(cd "$HARNESS" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$BUILD_TMP:$LP"

build_module() {
  local dir="$1" mod="$2" log="$BUILD_TMP/$2.stdout"
  if ! (cd "$HARNESS" && lean -DwarningAsError=true -R "$dir" -o "$BUILD_TMP/$mod.olean" "$dir/$mod.lean") > "$log"; then
    cat "$log" >&2
    exit 1
  fi
}
for mod in "${DEP_ORDER[@]}"; do
  build_module "$ROOT/lean/deps" "$mod"
done
echo "  Built 28/28 vendored companion dependencies cleanly."

EXPECTED=83
if [[ "$WITH_PLANE" -eq 1 ]]; then
  MAIN_ORDER+=(UnconditionalClose)
  EXPECTED=87
fi
AXIOM_LOG="$BUILD_TMP/axioms.stdout"
for mod in "${MAIN_ORDER[@]}"; do
  echo "  lean $mod.lean"
  build_module "$ROOT/lean" "$mod"
  cat "$BUILD_TMP/$mod.stdout" >> "$AXIOM_LOG"
done

echo "=== [4/4] Axiom receipt check ==="
python3 - "$AXIOM_LOG" "$EXPECTED" <<'PY'
import re, sys
from hashlib import sha256
from pathlib import Path
txt = Path(sys.argv[1]).read_text(encoding="utf-8")
expected = int(sys.argv[2])
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = set()
for line in re.sub(r"\n[ \t]+", " ", txt).splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
    if not m:
        sys.exit(f"FAIL: malformed receipt or unexpected output: {line}")
    name, body = m.groups()
    if name in names:
        sys.exit(f"FAIL: duplicate receipt for {name}")
    names.add(name)
    axioms = [a.strip() for a in body.split(",")]
    required = {"propext"} if name == "FiveProof.proper" else allowed
    if set(axioms) != required or len(axioms) != len(required):
        sys.exit(f"FAIL: unexpected axioms for {name}: {axioms}")
if len(names) != expected or "FiveProof.proper" not in names:
    sys.exit(f"FAIL: expected {expected} unique receipts including FiveProof.proper, got {len(names)}")
plane = {"OAI.Hierarchy.HasSpectralFlat.plane",
         "Paper4Closed.closed_pentagram_exact_limit",
         "Paper4Closed.closed_pentagram_two_sided_limit",
         "Paper4Closed.closed_free_semiring_and_catalytic"}
if names & plane != (plane if expected == 87 else set()):
    sys.exit("FAIL: wrong plane receipts")
# Lock the selected core theorem names independently of the output log.
# The digest is SHA-256 of their sorted UTF-8 names joined by LF (no final LF).
roster = "\n".join(sorted(names - plane)).encode("utf-8")
if sha256(roster).hexdigest() != "649fc861919102456cd67d39dc8976aa0964e3dfd5716430d10688449385d290":
    sys.exit("FAIL: unexpected core theorem names")
print(f"OK: {len(names)}/{expected} unique receipts with the expected standard axioms.")
PY
if [[ -n "${SAVE_AXIOM_LOG:-}" ]]; then
  cp "$AXIOM_LOG" "$SAVE_AXIOM_LOG"
fi
echo "=== ALL CHECKS PASSED ==="
