#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# After lake build Sinter.Elab.ObservationAuto Sinter.Core.ObservationParser sinterc, pass the
# lean4-parseit directory staged by tests/community_zoo.py.
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
p=$(cd "${1:?expected the staged lean4-parseit directory}" && pwd)
cd "$(dirname "$0")/.."
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
lib=${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}
export LEAN_PATH="$out:$p:$lib${LEAN_PATH:+:$LEAN_PATH}"
mods=("$p"/ParseIt/{Prelude,Error,Basic,Combinators}.olean "$p"/{Subject,Driver}.olean
      "$lib"/Sinter/Core/Observation{Parser,Selector,Spine,Block,Reduce}.olean)
for m in ParseLaws Fusion Slice Workload AutoLaws AutoDynamic Dispatch AutoClient Dynamic Batch Ascii Sequence SequenceRules TestSequence; do
  lean -DwarningAsError=true -o "$out/$m.olean" "tests/observations/parseit/$m.lean"
  mods+=("$out/$m.olean")
done
for entry in zooBench autoBench autoRaw autoRawB ParseWork.{raw,one,two,three}{,B} ParseAscii.{raw,fast} SequenceTest.{score,fast}; do
  flags=()
  case "$entry" in
    autoBench|ParseAscii.fast) ;;
    *) flags+=(--allow-partial) ;;
  esac
  "$cli" compile-olean --lib-list "$p/imports.txt" "${mods[@]}" --entry "$entry" --no-catalog \
    --jobs 2 --exe --verify "${flags[@]}" -o "$out/$entry" |tee "$out/$entry.log"
  grep -Eq '(^|[^[:digit:]])0 csimps' "$out/$entry.log"
  if (( ${#flags[@]} == 0 )); then grep -q 'containsPartialDefs=false' "$out/$entry.log"; fi
done
python3 - "$out" <<'PY'
from pathlib import Path
import subprocess, sys
root = Path(sys.argv[1])
def check(entries, n, expected):
    for entry in entries:
        v = subprocess.check_output([root / entry, str(n)],timeout=20)
        if v != f"{expected}\n".encode():
            raise SystemExit(f"{entry} at {n} got {v!r}, expected {expected}")
for n in (0,1,2,13,113,1024,6000,1500000):
    s = 17
    for i in range(n-1,-1,-1):
        s = (s + [98,1,99,98,99,1][(s+i)//17%6] + 13) % 1000003
    check(['zooBench','autoBench'],n,s)
for n in (0,1,2,3,4,10,13,5987):
    s = 17
    for i in range(n-1,-1,-1):
        s = (31*s + [1,1,99,98,1,1,1,98,99,1,1,98][i%12] + 13) % 1000003
    check(['ParseAscii.raw','ParseAscii.fast'],n,s)
for n in (0,1,2,3,21,97,254,1027,4097):
    expected = (5 if n % 3 == 0 else
                sum(256 + j % 100 for j in range(n)) + ord('ζ' if n % 3 == 1 else 'π'))
    check(['SequenceTest.score','SequenceTest.fast'],n,expected)
methods = ['ParseWork.'+m for m in ('raw','one','two','three')]
for n, expected in ((0,17),(10,764774),(31,70393),(113,592839),(1019,664371),(150000,130138)):
    check(methods + ['autoRaw'],n,expected)
for n, expected in ((0,17),(1,563281),(2,598827),(3,74289),(100,185755)):
    check([m+'B' for m in methods] + ['autoRawB'],n,expected)
print('PASS staged ParseIt, checked dispatch, dynamic UTF-8, reused inputs, ASCII and token lists')
PY
