#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run from lake env after building sinter-build and sinterc on Linux x86-64.
set -euo pipefail
cd "$(dirname "$0")/.."
builder=${SINTER_BUILD:-.lake/build/bin/sinter-build}
compiler=${SINTERC:-.lake/build/bin/sinterc}
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
mkdir -p "$d/src"
# The same source and plan must survive the typed in-process handoff,
# a serial host without preloading, and an explicit worker override.
cp tests/observations/Dispatch.lean "$d/src/Dispatch.lean"
handoff=( "$d/src" Dispatch --entry Dispatch.run --explore --compare-native --brief )
for mode in host serial worker; do
  flags=()
  case $mode in
    host) flags=(--jobs 2);;
    serial) flags=(--jobs 1);;
    worker) flags=(--sinterc "$compiler");;
  esac
  env -u SINTERC "$builder" "${handoff[@]}" "${flags[@]}" --report "$d/$mode.json" -o "$d/$mode.exe"
  test "$(timeout 10 "$d/$mode.exe" 3)" = 178
  objcopy -j .text -O binary "$d/$mode.exe" "$d/$mode.text"
done
grep -q '"nativeHost":true' "$d/host.json"
grep -q '"publicModules":[1-9]' "$d/host.json"
grep -q '"nativeHost":true' "$d/serial.json"
if grep -q '"publicModules":[1-9]' "$d/serial.json"; then exit 1; fi
grep -q '"nativeHost":false' "$d/worker.json"
cmp "$d/host.text" "$d/serial.text"
cmp "$d/host.text" "$d/worker.text"
# Closed dictionaries can specialize independently. Captured arguments and
# an operational replacement must survive under the same process entry.
cat >"$d/src/Methods.lean" <<'LEAN'
structure ReaderOps (m : Type → Type) where
  lift : Nat → m Nat
structure Methods (m : Type → Type) extends ReaderOps m
abbrev ReaderN (α : Type) := Nat → α
def readWith {m : Type → Type} (ops : Methods m) (x : Nat) := ops.lift x
def left : Methods ReaderN := ⟨⟨fun x y => x + 2*y⟩⟩
def right : Methods ReaderN := ⟨⟨fun x y => 3*x + y⟩⟩
@[implemented_by right] def installed : Methods ReaderN := left
def main (args : List String) : IO Unit := do
  let n := (args.headD "0").toNat!
  let captured : Methods ReaderN := ⟨⟨fun x y => x+y+n⟩⟩
  let f := readWith left n
  let g := readWith installed n
  let h := readWith captured n
  IO.println (f 5 + 7 * g 3 + 11 * h 1)
LEAN
"$builder" "$d/src" Methods --entry main --allow-partial --attempts 0 --brief -o "$d/methods"
for n in 0 1 17 1000; do
  [[ $(timeout 10 "$d/methods" "$n") == $((44*n+42)) ]]
done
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
"$builder" "$d/src" Client --defer-imports "${common[@]}"
[[ $(timeout 10 "$d/bin" 123) == 383 ]]
grep -q '"requestedDeferral":true' "$d/plan.json"
grep -q '"deferredDecls":0,[^}]*"module":"Leaf"' "$d/plan.json"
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
grep -Eq '"prefixMs":[1-9]|"prefixMs":0\.[0-9]*[1-9]' "$d/plan.json"
objcopy -j .text -O binary "$d/bin" "$d/full"
"$builder" "$d/src" Client --defer-imports --jobs 1 "${common[@]}"
grep -q '"prefixMs":0[.,]' "$d/plan.json"
grep -Eq '"deferredDecls":[1-9][0-9]*,[^}]*"module":"Math"' "$d/plan.json"
objcopy -j .text -O binary "$d/bin" "$d/deferred"
cmp "$d/full" "$d/deferred"
echo '#eval twiceValue 5' >>"$d/src/Client.lean"
"$builder" "$d/src" Client --defer-imports "${common[@]}"
grep -q '"deferredDecls":0,[^}]*"module":"Math"' "$d/plan.json"
[[ $(timeout 10 "$d/bin" 123) == 131 ]]
echo 'public def bad := hiddenValue' >>"$d/src/Bridge.lean"
if "$builder" "$d/src" Client "${common[@]}" >"$d/visibility" 2>&1; then
  echo 'module import exposed a private declaration' >&2
  exit 1
fi
grep -q hiddenValue "$d/visibility"
[[ $(timeout 10 "$d/bin" 123) == 131 ]]
[[ -z $(find "$d/src" -name '*.olean*' -print -quit) ]]
app=(. tests.observations.Dispatch --entry Dispatch.run --brief --compare-native)
"$builder" "${app[@]}" --require-change --report "$d/yes" -o "$d/selected"
[[ $(timeout 10 "$d/selected" 3) == 178 ]]
grep -q '"comparison":{[^}]*"sameText":false' "$d/yes"
[[ $(grep -o '"workers":[1-9]' "$d/yes" | wc -l) == 2 ]]
for count in workerBuilds workerReuses workerImports workerDeferrals; do
  [[ $(grep -o "\"$count\":[0-9]" "$d/yes" | wc -l) == 2 ]]
done
[[ $(grep -o '"lowered":[1-9]' "$d/yes" | wc -l) == 2 ]]
[[ $(grep -o '"backend.prepare":[1-9]' "$d/yes" | wc -l) == 2 ]]
"$builder" "${app[@]}" --attempts 0 --report "$d/no" -o "$d/unchanged"
grep -q '"comparison":{[^}]*"sameText":true' "$d/no"
[[ $(grep -o '"workers":[1-9]' "$d/no" | wc -l) == 1 ]]
# Give the driver two identical instruction streams under different entries.
# A successful source rewrite must not satisfy the native change request.
cat >"$d/same" <<'SH'
#!/usr/bin/env bash
set -eu
while (($#)); do
  if [[ $1 == -o ]]; then cp "$(dirname "$0")/unchanged" "$2"; exit 0; fi
  shift
done
exit 1
SH
chmod +x "$d/same"
cp "$d/selected" "$d/kept"
if "$builder" "${app[@]}" --require-change --sinterc "$d/same" \
    --report "$d/identical" -o "$d/selected" >"$d/log" 2>&1; then exit 1; fi
grep -q 'did not change the original .text' "$d/log"
cmp "$d/kept" "$d/selected"
echo 'PASS fresh source imports, initializer, private build outputs and refusal controls'
