#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run in the compiler checkout on Linux x86-64.
set -euo pipefail
export LEAN_NUM_THREADS=2
root=$PWD
dir=$(mktemp -d .lake/drop-in-XXXXXXXX)
cp lean-toolchain "$dir"
cd "$dir"
cat > lakefile.toml <<TOML
# SPDX-License-Identifier: AGPL-3.0-only
name = "downstream"

[[require]]
name = "sinter"
path = "$root"

[[lean_exe]]
name = "factorial"
root = "Main"
TOML
cat > Main.lean <<'LEAN'
-- SPDX-License-Identifier: AGPL-3.0-only
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def main : IO Unit := IO.println (fact 40)
LEAN
lake build :sinter
exe=.lake/build/bin/factorial
test -x "$exe"
file "$exe"
ldd "$exe" > linkage.txt 2>&1 || true
cat linkage.txt
grep -Eq 'not a dynamic executable|statically linked' linkage.txt
readelf -lW "$exe" > headers.txt
if grep -Eq 'INTERP|DYNAMIC|RWE' headers.txt; then exit 1; fi
"$exe" > actual
cat actual
printf '%s\n' 815915283247897734345611269596115894272000000000 > expected
cmp expected actual

# Reuse the same target to exercise the Lake rebuild trace and argument ABI.
cat > Main.lean <<'LEAN'
-- SPDX-License-Identifier: AGPL-3.0-only
def main (args : List String) : IO UInt32 := do
  for arg in args do
    let n := arg.toNat!
    let cell ← IO.mkRef (Int.negSucc n)
    let old ← cell.swap (Int.ofNat (n + 1))
    IO.println old
    IO.println (← cell.get)
    IO.println n
  return 37
LEAN
lake build :sinter
args=(0 4611686018427387903 9223372036854775808 340282366920938463463374607431768211456)
expectedStatus=0
lean --run Main.lean "${args[@]}" > expected || expectedStatus=$?
status=0
"$exe" "${args[@]}" > actual || status=$?
test "$expectedStatus" = 37
test "$status" = "$expectedStatus"
cmp expected actual
echo 'PASS Lake IO Unit, IO UInt32, argv, static ELF, shared large numbers and references'
