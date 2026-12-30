#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64, after lake build sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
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
def flag (x : Bool) : Bool := !x
def viaFlag (n : Nat) : Nat := Bool.casesOn (motive := fun _ => Nat) (flag (Nat.beq n 0)) 7 9
LEAN
echo 'def flag (x : Bool) : Bool := x' > "$out/Change.lean"
for f in Base Edit Bad Caller Flag Change; do
  lean -R "$out" -o "$out/$f.olean" "$out/$f.lean"
done
cat > "$out/Encode.lean" <<'LEAN'
import Sinter.Frontend.OleanGraph
import Sinter.Frontend.KernelBinary
open Sinter.Frontend Sinter.Frontend.OleanPlugin
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "missing fixture directory")
  let .ok data := decodeOleanModuleData (← IO.FS.readBinFile s!"{dir}/Edit.olean")
    | throw (IO.userError "bad edit")
  IO.FS.writeBinFile s!"{dir}/Edit.kv" (encodeKEnvBin data.kenv)
LEAN
lake env lean --run "$out/Encode.lean" "$out"
python3 tests/live_daemon.py "$out" "$(lean --print-prefix)/lib/lean/Init/Prelude.olean"
