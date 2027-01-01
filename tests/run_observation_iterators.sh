#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# After lake build sinterc Sinter.Elab.ObservationIterator, pass the
# directory containing the unmodified Work.olean for wide/up_sigma.
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
p=$(cd "${1:?expected the staged up_sigma directory}" && pwd)
cd "$(dirname "$0")/.."
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:$p:$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
lean -DwarningAsError=true -o "$out/IteratorSigma.olean" tests/observations/IteratorSigma.lean
lean -DwarningAsError=true -o "$out/ObservationIterator.olean" tests/ObservationIterator.lean
lean --run tests/real_apps_bench/Imports.lean Std >"$out/init"
for unit in Spine Iterator; do
  lean -DwarningAsError=true -o "$out/Core$unit.olean" "Sinter/Core/Observation$unit.lean"
done
for name in bench IteratorSigma.{standardBench,accelerated} IterTest.{projected,filtered,ranged,generated};do
  flags=()
  case "$name" in
    bench|IteratorSigma.standardBench) flags+=(--allow-partial) ;;
  esac
  "$cli" compile-olean --lib-list "$out/init" "$out"/Core{Spine,Iterator}.olean "$p/Work.olean" \
    "$out"/{IteratorSigma,ObservationIterator}.olean --entry "$name" --no-catalog --jobs 2 --exe --verify \
    "${flags[@]}" -o "$out/$name" | tee "$out/$name.log"
  if (( ${#flags[@]} == 0 )); then grep -q 'containsPartialDefs=false' "$out/$name.log"; fi
done
python3 - "$out" <<'PY'
from pathlib import Path
from subprocess import check_output
import sys
root = Path(sys.argv[1])
def check(name, n, expected):
    out = check_output([root / name, str(n)],timeout=20)
    if out != f'{expected}\n'.encode():
        raise SystemExit(f'{name} at {n} produced {out!r}, expected {expected}')
for n in (0,1,2,3,17,101,5000,1000000,18000000):
    for name in ('bench', 'IteratorSigma.standardBench', 'IteratorSigma.accelerated', 'IterTest.projected'):
        # The direct standard fold exhausts the stack at 18M on the baseline compiler.
        if n > 1000000 and name == "IteratorSigma.standardBench": continue
        check(name,n,n*(n-1)//2)
for n in (0,1,2,3,17,101,5000,100003):
    a=29
    for i in range(1,n,3):
        a=(7*a+i)%100003
    check('IterTest.filtered',n,a)
for n in (0,1,17,1024,300000):
    check('IterTest.generated', n, n)
for n in (0,13,14,15,20,30):
    a=13
    for i in range(14,n):
        a=7*a+2*i
    check('IterTest.ranged',n,a)
print('PASS checked finite folds, conditional Sigma proof and native iteration')
PY
