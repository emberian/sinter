#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64, run under lake env after building sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
cli=${SINTERC:-.lake/build/bin/sinterc}
for name in Widths NaN IntCtorPap LiteralTables; do
  lean -DwarningAsError=true -o "$out/$name.olean" -c "$out/$name.c" "tests/$name.lean"
done
leanc -O3 -DNDEBUG "$out/NaN.c" -o "$out/nan-stock"
leanc -O3 -DNDEBUG "$out/Widths.c" -o "$out/reference"
lean --run tests/real_apps_bench/Imports.lean > "$out/init"
python3 - "$out" "$cli" <<'PY'
from pathlib import Path
import subprocess as sp, sys
root, cli = Path(sys.argv[1]), sys.argv[2]
inputs = [*range(18),65,ord('β'),ord('界'),ord('🍋'),255,256,65535,2**32-1,2**32,2**63-1,2**63+1,2**64-1,2**70]

def answers(name, n):
    result = sp.run([root/name, str(n)], check=True, capture_output=True, timeout=5)
    assert not result.stderr, (name,n,result.stderr)
    return list(map(int,result.stdout.splitlines()))

def check(module, entry, ns, want, partial=False):
    flags = ['--allow-partial'] if partial else []
    sp.run([cli, 'compile-olean', '--lib-list', root/'init', root/(module+'.olean'),
            '--entry', entry, '--jobs', '2', '--no-catalog', '--exe', '--verify',
            *flags, '-o', root/'test'], check=True)
    for n in ns:
        got = answers('test',n)
        if got != [want(n)]:
            raise SystemExit(f'{entry} at {n} got {got}, expected {want(n)}')

refs = {n:answers('reference',n) for n in inputs}
for j,name in enumerate('crash u8 u16 u32 f32 u64 f64 from32 fromF32 valid contained'.split()):
    for partial in [False,True]:
        if not partial and name in ('valid','contained'):
            continue
        check('Widths', 'Widths.'+name, inputs, lambda n:refs[n][j], partial)
edges = [*inputs,0x7f800000,0xff800000,0x7f800001,0xff800001,
         0x7fefffffffffffff,0x7ff0000000000000,0xfff0000000000000,
         0x7ff0000000000001,0x7ff8000000000000,0xfff8000000000000,0x7ff8fedcba987654]
nan = {n:answers('nan-stock',n) for n in edges}
for j, name in enumerate('literal live through hidden computed read32'.split()):
    for partial in [False,True]:
        check('NaN','NaN.'+name,edges,lambda n:nan[n][j],partial)
check('IntCtorPap','bench',inputs,lambda n:n+1,True)
for name in ['plain','boxed','changed']:
    check('LiteralTables','LiteralTables.'+name, range(10),
          lambda n:11 if name == 'changed' else [6,7,11,21,10][n%5], True)
print('PASS scalar widths, list/array conversions, integer constructors, UTF-8 positions and literal tables')
PY
