#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run from lake env after building sinter-build and sinterc on Linux x86-64.
set -euo pipefail
cd "$(dirname "$0")/.."
builder=${SINTER_BUILD:-.lake/build/bin/sinter-build}
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
mkdir -p "$d/src"
cat >"$d/src/Leaf.lean" <<'LEAN'
def leaf (n : Nat) := n + 3
initialize leafState : IO.Ref Nat ← IO.mkRef (leaf 4)
LEAN
cat >"$d/src/Left.lean" <<'LEAN'
import Leaf
def leftBranch (n : Nat) := leaf n + 5
LEAN
cat >"$d/src/Right.lean" <<'LEAN'
import Leaf
#eval show IO Unit from do
  unless (← leafState.get) == 7 do throw (IO.userError "missing initializer")
def rightBranch (n : Nat) := leaf n * 2
LEAN
cat >"$d/src/Client.lean" <<'LEAN'
import Left
import Right
def entry (n : Nat) := leftBranch n + rightBranch n
#guard entry 3 == 23
LEAN
common=(--entry entry --brief --report "$d/plan.json" -o "$d/bin")
for mode in default eager; do
  flags=()
  if [[ $mode == eager ]]; then flags+=(--full-ir); fi
  "$builder" "$d/src" Client "${flags[@]}" "${common[@]}"
  [[ $(timeout 10 "$d/bin" 123) == 383 ]]
  grep -q '"sharedEdges":[1-9]' "$d/plan.json"
  [[ $(grep -o '"module":"Leaf"' "$d/plan.json" | wc -l) == 1 ]]
  objcopy -j .text -O binary "$d/bin" "$d/$mode"
done
cmp "$d/default" "$d/eager"
refuse() {
  if "$builder" "$d/src" Client "${common[@]}" >"$d/result" 2>&1; then
    echo "unexpected success for $1" >&2
    exit 1
  fi
  grep -q "$2" "$d/result" || { cat "$d/result" >&2; exit 1; }
  [[ $(timeout 10 "$d/bin" 123) == 383 ]]
}
# A name in a sibling module must remain invisible.
echo 'def leak := leftBranch 0' >>"$d/src/Right.lean"
refuse sibling leftBranch
echo 'import Client' >"$d/src/Right.lean"
refuse cycle 'cyclic import'
# An asynchronous kernel error must prevent the old application being replaced.
echo 'theorem unsound : False := by exact True.intro' >"$d/src/Right.lean"
refuse proof 'True.intro'
cat >"$d/src/Math.lean" <<'LEAN'
module
def hiddenValue := 4
public def addValue (n : Nat) := n + hiddenValue
LEAN
cat >"$d/src/Bridge.lean" <<'LEAN'
module
public import Math
public def twiceValue (n : Nat) := addValue (addValue n)
LEAN
cat >"$d/src/Client.lean" <<'LEAN'
import Bridge
def entry (n : Nat) := twiceValue n
LEAN
"$builder" "$d/src" Client "${common[@]}"
[[ $(timeout 10 "$d/bin" 123) == 131 ]]
echo 'public def bad := hiddenValue' >>"$d/src/Bridge.lean"
if "$builder" "$d/src" Client "${common[@]}" >"$d/visibility" 2>&1; then
  echo 'module import exposed a private declaration' >&2
  exit 1
fi
grep -q hiddenValue "$d/visibility"
[[ $(timeout 10 "$d/bin" 123) == 131 ]]
[[ -z $(find "$d/src" -name '*.olean*' -print -quit) ]]
echo 'PASS fresh source imports, initializer, private build outputs and refusal controls'
