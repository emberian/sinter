#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run via lake env after building Sinter.Elab.ObservationDriver and Sinter.Elab.ObservationSession.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out/tests/observations"
lean -DwarningAsError=true -o "$out/tests/ObservationResidual.olean" tests/ObservationResidual.lean
for unit in Difference WakeClient; do
  lean -DwarningAsError=true -o "$out/tests/observations/$unit.olean" "tests/observations/$unit.lean"
done
cat >"$out/PlanFixture.lean" <<'LEAN'
def priced (x : Nat) :=
  (([3,2,7,1] : List Nat).zipIdx (x % 4)).foldl (fun a p => a + p.2 * p.1) 0
def keep (x : Nat) := x
def payload (n : Nat) : Fin (priced n + 1) := ⟨0,Nat.zero_lt_succ _⟩
def readFin (n : Nat) (f : Fin n) := f.val
def locked (n : Nat) := readFin (priced n + 1) (payload n)
def byResidue (x : Nat) := (([3,2,7,1] : List Nat).drop (x%4)).head?.getD 21
def repeated : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => repeated i ((s + byResidue (s+i) + 13) % 1000003)
def looped (n : Nat) := repeated n 17
LEAN
lean -R "$out" -o "$out/PlanFixture.olean" "$out/PlanFixture.lean"

lean --run tests/ObservationSessionGate.lean plan "$out"
