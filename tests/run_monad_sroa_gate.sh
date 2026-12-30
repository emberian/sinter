#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run after lake build Sinter sinterc on Linux x86-64.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=2
ulimit -s unlimited
out=$(mktemp -d .lake/monad-sroa-XXXXXXXX)
echo "Monad SROA artifacts in $out"
cli=${SINTERC:-.lake/build/bin/sinterc}
source_file=tests/MonadSroa.lean
lean -o "$out/stack.olean" "$source_file"
lean --run tests/real_apps_bench/Imports.lean > "$out/modules"
mapfile -t init < "$out/modules"
"$cli" compile-olean "${init[@]}" "$out/stack.olean" --entry main --exe -o "$out/main"
# #tooth Mutating before throw must change only the ref-backed result.
for n in 0 1 2 10000; do
  printf '%d\n' 707 "$((101 * (7 + 3*n)))" "$((700 + 301*n))" "$((n+1))" > "$out/expected"
  lean --run "$source_file" "$n" > "$out/lean"
  cmp "$out/expected" "$out/lean"
  timeout 45 "$out/main" "$n" > "$out/sinter"
  diff -u "$out/lean" "$out/sinter"
  echo "PASS depth $n"
done


"$cli" compile-olean "${init[@]}" "$out/stack.olean" --entry loop=localLoop --name local --out-dir "$out"
python3 - "$out" <<'PY'
import ctypes as c
from pathlib import Path
import sys
word = c.c_uint64
loop = c.CDLL(str(Path(sys.argv[1]) / "liblocal.so")).loop
loop.argtypes = (c.c_void_p, word)
loop.restype = word
for n in (0, 1, 10000):
    heap, scratch = (word * (1 << 20))(), (word * (1 << 15))()
    heap[0], heap[1] = 128, c.sizeof(heap)
    views = (word * 8)(c.addressof(heap), c.sizeof(heap)-1, c.sizeof(heap), 0,
                       c.addressof(scratch), c.sizeof(scratch)-1, c.sizeof(scratch), 0)
    result = loop(views, n*2+1)
    print(f"pair loop n={n} result={result>>1} allocations={heap[3]}", flush=True)
    assert result == (700 + 301*n)*2+1
    assert heap[3] == 0
PY

lake env lean --run tests/MonadWorkers.lean
