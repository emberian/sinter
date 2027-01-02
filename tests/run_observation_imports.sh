#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run against a Sinter installation, passing its prefix when off PATH.
set -euo pipefail
root=${1:-$(lean --print-prefix)}
root=$(cd "$root" && pwd)
planner=$root/providers/bin/sinter-optimize
worker=$root/providers/bin/sinterc
test -x "$planner" && test -x "$worker"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
export LEAN_SYSROOT="$root" LEAN_PATH="$out" LEAN_NUM_THREADS=2
export LD_LIBRARY_PATH="$root/lib/lean${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
unset LEAN_SINTER_WORKER
compile() {
  "$root/bin/lean" -DwarningAsError=true -o "$1.olean" "$1.lean"
}
reject() {
  local unit=$1 match=$2
  if "$planner" --lake-inputs inputs "$unit" --entry main --require-change --allow-partial \
      --sinterc "$worker" -o unexpected >err 2>&1; then
    echo "Unexpectedly planned $unit" >&2
    exit 1
  fi
  grep -F "$match" err
  test ! -e unexpected && test ! -e ran
}

cat > Producer.lean <<'LEAN'
def price (x : Nat) :=
  (([3,2,7,1] : List Nat).zipIdx (x % 4)).foldl (fun a p => a + p.2 * p.1) 0
def walk : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => walk i ((s + price (s+i) + 13) % 1000003)
LEAN
cat > Main.lean <<'LEAN'
import Producer
def main (args : List String) : IO Unit :=
  IO.println (walk (args.headD "0").toNat! 17)
LEAN
compile Producer
compile Main
: | timeout 15 "$planner" --await-lake >closed
grep -Fx 'SINTER_LAKE_READY 1' closed
packet() {
  printf '["--lake-inputs","inputs","%s","--entry","main","--require-change","--allow-partial","--jobs","2","--brief","-o","early"]' "$1"
}
if packet Main | timeout 15 "$planner" --await-lake >err 2>&1; then exit 1; fi
grep -F 'incomplete Lake request' err
test ! -e early
printf '%s\n' Producer.olean Main.olean > inputs
"$planner" --lake-inputs inputs Main --entry main --require-change --allow-partial \
  --sinterc "$worker" --brief -o selected >log
grep -F '"nativeHost":true' log
test "$(./selected 3)" = 178

echo Main.olean > inputs
reject Main 'untracked planner input'
printf '%s\n' Producer.olean Main.olean Main.lean > inputs
reject Main 'planner input set differs from Lake'
echo Producer.olean > inputs
reject Producer 'no main'
echo 'import Main' > Wrapper.lean
compile Wrapper
printf '%s\n' Producer.olean Main.olean Wrapper.olean > inputs
reject Wrapper 'main is not defined by the executable module'

# Check both legacy module data and module-system IR initializers.
cat > Legacy.lean <<'LEAN'
def main : IO Unit := pure ()
initialize IO.FS.writeFile "ran" "legacy"
LEAN
cat > Modern.lean <<'LEAN'
module
public def main : IO Unit := pure ()
initialize IO.FS.writeFile "ran" "modern"
LEAN
for unit in Legacy Modern; do
  compile "$unit"
  echo "$unit.olean" > inputs
  reject "$unit" "project initializer in $unit"
  if { packet "$unit"; echo; } | timeout 15 "$planner" --await-lake >err 2>&1; then exit 1; fi
  grep -F "project initializer in $unit" err
  test ! -e early && test ! -e ran
done
echo 'PASS Lake planner import manifest, main ownership and initializer audit'
