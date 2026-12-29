#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail

# Build sinterc once beforehand. Both legs use that same binary.
out=${1:-build/call_arity}
mkdir -p "$out"
sysroot=$(LEAN_NUM_THREADS=2 lean --print-prefix)
LEAN_NUM_THREADS=2 lean -R tests -DwarningAsError=true -o "$out/CallArityReference.olean" \
  -c "$out/ref.c" tests/CallArityReference.lean
LEAN_NUM_THREADS=2 "$sysroot/bin/leanc" -O2 -o "$out/reference" "$out/ref.c"
LEAN_PATH="$out:.lake/build/lib/lean" LEAN_NUM_THREADS=2 lean -R tests -DwarningAsError=true \
  -o "$out/program.olean" tests/call_arity_exitify.lean
compile=(.lake/build/bin/sinterc compile-olean "$sysroot/lib/lean/Init/Prelude.olean"
  "$out/CallArityReference.olean" "$out/program.olean" --entry fold=countedState --entry loop=loopClosure --out-dir "$out")
"${compile[@]}" --no-call-arity --name before
"${compile[@]}" --name after
python3 - "$out" <<'PY'
import ctypes as ct
import os
import platform
import subprocess
import sys

if (sys.platform, platform.machine()) != ("linux", "x86_64"):
    raise SystemExit("requires Linux x86-64")
before, after = (ct.CDLL(os.path.join(sys.argv[1], f"lib{name}.so")) for name in ("before", "after"))
word = ct.c_uint64
size = 1 << 24
heap, work = ((word * (size // 8))() for _ in range(2))
views = (word * 8)(ct.addressof(heap), size-1, size, 0, ct.addressof(work), size-1, size, 0)

def run(lib, name, n, seed, expected):
    fn = getattr(lib, name)
    fn.argtypes = (ct.c_void_p, word, word)
    fn.restype = word
    ct.memset(heap, 0, size)
    ct.memset(work, 0, size)
    heap[0], heap[1] = 128, size
    value = fn(views, 2*n+1, 2*seed+1)
    if value != 2*expected+1:
        raise SystemExit(f"{lib._name} {name}({n},{seed}) returned {value:#x}, expected {2*expected+1:#x}")
    # offAllocCount includes objects freed within the loop.
    return heap[3]

sizes = (0, 1, 4, 1000, 100000)
raw = subprocess.check_output([os.path.join(sys.argv[1], "reference"), *map(str, sizes)], text=True)
values = list(map(int, raw.splitlines()))
if len(values) != len(sizes):
    raise SystemExit("missing List.foldl reference results")
for n, value in zip(sizes, values):
    if value != 11 + n*(n-1)//2 + 7:
        raise SystemExit("unexpected List.foldl reference result")
    for name, expected, counts in (
        ("fold", value, (n+1, 0)),
        ("loop", 3 + 11*n, (n, int(n > 0))),
    ):
        got = tuple(run(lib, name, n, 11, expected) for lib in (before, after))
        print(f"{name} n={n} result={expected} allocations {got[0]} -> {got[1]}", flush=True)
        if got != counts:
            raise SystemExit(f"expected allocation counts {counts}")
PY
