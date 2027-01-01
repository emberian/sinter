#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64, after lake build sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake
export SINTERC="${SINTERC:-.lake/build/bin/sinterc}"
out=$(mktemp -d .lake/live-XXXXXXXX)
echo "Live test artifacts in $out"
for i in {0..511}; do
  echo "def leaf$i (x : Nat) : Nat := Nat.add (Nat.mul x 3) $i"
done > "$out/Base.lean"
echo 'def root (x : Nat) : Nat := Nat.mul (leaf0 x) 2' >> "$out/Base.lean"
echo 'def leaf0 (x : Nat) : Nat := Nat.mul x 5' > "$out/Edit.lean"
echo 'def leaf0 (x y : Nat) : Nat := Nat.add x y' > "$out/Bad.lean"
cat > "$out/Caller.lean" <<'LEAN'
def leaf0 (_ : Nat) : Nat := 99
def root (x : Nat) : Nat := Nat.add (leaf0 x) 3
LEAN
cat > "$out/Flag.lean" <<'LEAN'
def zeroArgs : Nat := 123
def fiveArgs (a b c d e : Nat) : Nat := Nat.add a (Nat.add (Nat.mul b 2) (Nat.add (Nat.mul c 3) (Nat.add (Nat.mul d 4) (Nat.mul e 5))))
def flag (x : Bool) : Bool := !x
def viaFlag (n : Nat) : Nat := Bool.casesOn (motive := fun _ => Nat) (flag (Nat.beq n 0)) 7 9
LEAN
echo 'def flag (x : Bool) : Bool := x' > "$out/Change.lean"
# The daemon reserves code pages from each initial row. Use a separate
# wide row for the 199 and 200-limb literals and shrinking-slot check.
{
  echo "def wide (x0 : Nat) : Nat :="
  for i in {1..80}; do
    echo "  let x$i := Nat.add x$((i-1)) x$((i-1))"
  done
  echo "  x80"
} >> "$out/Flag.lean"
for f in Base Edit Bad Caller Flag Change; do
  lean -R "$out" -o "$out/$f.olean" "$out/$f.lean"
done
LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}.lake/build/lib/lean" \
  lean --run tests/LiveDaemonGate.lean "$out" "$(lean --print-prefix)/lib/lean/Init/Prelude.olean"
