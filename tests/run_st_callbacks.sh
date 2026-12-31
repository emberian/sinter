#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
compiler=${SINTERC:-.lake/build/bin/sinterc}
dir=$(mktemp -d)
trap 'rm -r "$dir"' EXIT
lean -o "$dir/Cycles.olean" tests/IncineratorCycles.lean
lean --run tests/real_apps_bench/Imports.lean > "$dir/init"
for name in stCallbackCycles stCallbackArg; do
  "$compiler" compile-olean --lib-list "$dir/init" "$dir/Cycles.olean" \
    --entry "$name" --verify --allow-partial --exe -o "$dir/$name"
done
"$compiler" compile-olean --lib-list "$dir/init" "$dir/Cycles.olean" \
  --entry trial=stCallbackCycles --target x86_64 --allow-partial --name cycles --out-dir "$dir"
python3 - "$dir" <<'PY'
import ctypes as C
import subprocess
import sys
from pathlib import Path

out = Path(sys.argv[1])

def check(name, expected, *args):
    result = subprocess.check_output([out / name, *map(str, args)], timeout=10)
    assert result == f"{expected}\n".encode(), (name, args, expected, result)

for n in [0, 1, 2, 3, 8, 63, 256, 10000]:
    total = n*(n-1)//2
    check("stCallbackCycles", total, n)
    for seed in [0, 37, 2**63+7, 2**64-1, 2**64+1]:
        check("stCallbackArg", total + n*(seed % 2**64), n, seed)

# With the old representation the wrong result also exhausted this heap.
u64 = C.c_uint64
size = 1 << 18
arenas = [(u64 * (n//8))() for n in [size, size, 1024, 65536, 65536]]
views = (u64 * 20)(*(v for a in arenas for v in (C.addressof(a), C.sizeof(a)-1, C.sizeof(a), 0)))
arenas[0][0:2] = 128, size
trial = C.CDLL(str(out / "libcycles.so")).trial
trial.restype = u64
trial.argtypes = [C.c_void_p, u64]
n = 500000
assert trial(views, 2*n+1) == n*(n-1)+1
print("PASS recursive ST callbacks, loop arguments and 64-bit captures")
PY
