#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run on Linux x86-64 after building sinterc.
set -euo pipefail
cli="$PWD/.lake/build/bin/sinterc"
out=$(mktemp -d .lake/cone-prune.XXXXXXXX)
trap 'rm -rf "$out"' EXIT
lib=$(lean --print-libdir)
lean --run tests/real_apps_bench/Imports.lean > "$out/Init.list"
(
cd "$out"
ulimit -c 0
cat > Panic.lean <<'LEAN'
def arrayBang (n : Nat) := (#[0, 1, 2] : Array Nat)[n]!
def optionBang (n : Nat) := (if n == 7 then none else some n).get!
def active (n : Nat) := if n == 7 then panic! "on purpose" else n
def customMessage (n : Nat) := "error " ++ toString n
def unformatted (n : Nat) := if n == 7 then panic (customMessage n) else n
def delayed (n : Nat) := let f := @panic Nat inferInstance; if n == 7 then f "on purpose" else n
theorem justProof : True := by trivial
def withProof (_ : True) (n : Nat) := n
def keepLive (n : Nat) := Nat.add n 2
def testProof (n : Nat) := withProof justProof (keepLive n)
def slow (n : Nat) := n
def quick (n : Nat) := n
theorem bridge : slow = quick := Eq.refl slow
@[csimp] theorem rewrite : slow = quick := bridge
def bad (n : Nat) := n
def target (n : Nat) := Nat.add n 1
axiom invalid : bad = target
theorem badBridge : bad = target := invalid
@[csimp] theorem unsound : bad = target := badBridge
LEAN
lean -o Panic.olean Panic.lean
for entry in active unformatted delayed arrayBang optionBang; do
  for mode in normal fast; do
    opts=()
    if [[ "$mode" == fast ]]; then opts=(--fast-panic); fi
    "$cli" compile-olean --lib-list Init.list Panic.olean --entry "$entry" --exe \
      -o panic-run --verify "${opts[@]}" > "$entry-$mode.log"
    python3 - "$entry" "$mode" <<'PY'
import re
import signal
import subprocess
import sys
from pathlib import Path
entry, mode = sys.argv[1:]
for x in (2, 7):
    result = subprocess.run(["./panic-run", str(x)], capture_output=True, timeout=10)
    # The native Array Nat fixture already traps on an out-of-bounds read.
    if x == 7 and (mode == "fast" or entry == "arrayBang"):
        assert result.returncode == -signal.SIGILL and not result.stdout, result
    else:
        assert result.returncode == 0 and int(result.stdout) == (0 if x == 7 else x), result
if entry == "unformatted" and mode == "fast":
    def demanded(policy):
        log = Path(f"{entry}-{policy}.log").read_text()
        return int(re.search(r"(\d+) demanded", log)[1])
    assert demanded("fast") < demanded("normal")
PY
  done
done
for path in cursor catalog; do
  opts=("$lib/Init/Prelude.olean")
  if [[ "$path" == catalog ]]; then opts=(--lib-list Init.list); fi
  for entry in slow bad testProof; do
    if "$cli" compile-olean "${opts[@]}" Panic.olean --entry "$entry" --exe --verify \
        -o witness --profile > "w-$entry" 2>&1; then
      case "$entry" in
        bad) echo "accepted an axiomatic rewrite"; exit 1 ;;
        slow) [[ $(./witness 4) == 4 ]] ;;
        testProof) [[ $(./witness 4) == 6 ]] ;;
      esac
    else
      [[ "$entry" == bad ]] && grep -q unprovedCsimp "w-$entry" || { cat "w-$entry"; exit 1; }
    fi
  done
done
echo "PASS panic policies, partial application, transitive rewrite audits and live arguments"
)
