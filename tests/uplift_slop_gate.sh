#!/usr/bin/env bash
# -- SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
out=${1:-build/uplift}
mkdir -p "$out"
if [[ ${SINTERC_BUILT:-0} != 1 ]]; then
  LEAN_NUM_THREADS=2 lake build Sinter.Perceus.UpliftTest sinterc
fi
sysroot=$(LEAN_NUM_THREADS=2 lake env lean --print-prefix)
LEAN_NUM_THREADS=2 "$sysroot/bin/lean" -DwarningAsError=true -o "$out/slop.olean" tests/uplift_slop.lean
cli=.lake/build/bin/sinterc
"$cli" compile-olean "$sysroot/lib/lean/Init/Prelude.olean" "$out/slop.olean" \
  --entry build=buildList --entry pipe=fourStages --entry deep=deepSum \
  --entry copies=countCopies --entry digits=digits --entry control=copyControl \
  --entry stride=strideSum --entry hasfour=hasFour --entry zeros=onlyZero \
  --entry resultlist=outputList --entry evens=evenCount --entry blocks=blocks \
  --entry joined=joined --name slop --out-dir "$out"

python3 -u - "$out/libslop.so" <<'PY'
import ctypes as ct
import mmap
import resource
import statistics
import sys
import time

lib = ct.CDLL(sys.argv[1])
word = ct.c_uint64
size = 1 << 31
# Reserve virtual space for the quadratic control. Only touched pages commit.
storage = [mmap.mmap(-1, size, flags=mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS) for _ in range(2)]
heap, work = [(word * (size // 8)).from_buffer(buf) for buf in storage]
arenas = (word * 8)(ct.addressof(heap), size-1, size, 0, ct.addressof(work), size-1, size, 0)
for name in ("build","pipe","deep","control","copies","digits","stride","hasfour",
             "zeros","resultlist","evens","blocks"):
    fn = getattr(lib, name)
    fn.restype = word
    fn.argtypes = [ct.c_void_p, word]

def check(ok, msg):
    if not ok:
        raise SystemExit("FAIL " + msg)

# Bytes below segment 1 hold domain rows, GC state, interned objects
# and scratch space. Never put synthetic cons cells in that reserved area.
first = 32768

def reset(start):
    ct.memset(ct.addressof(heap), 0, first)
    heap[0], heap[1] = start, size

def measure(name, arg, start=128):
    fn = getattr(lib, name)
    reset(start)
    t = time.perf_counter_ns()
    result = fn(arenas, arg)
    elapsed = time.perf_counter_ns()-t
    check(start <= heap[0] < size, f"{name} heap {heap[0]}")
    return result, heap[3], heap[4], elapsed

def builder(name, n, repeats):
    times = []
    for _ in range(repeats):
        v, alloc, reuse, dt = measure(name, 2*n+1)
        times.append(dt)
        for i in reversed(range(n)):
            check(v % 8 == 0 and 128 <= v <= heap[0]-24, f"{name} pointer {v} at {i}")
            hdr, head, tail = heap[v//8:v//8+3]
            check((hdr >> 32) & 65535 == 1 and head == 2*i+1, f"{name} cell {i} got {head}")
            v = tail
        check(v == 1, f"{name} terminator {v}")
    dt = statistics.median(times)
    print(f"{name} n={n} allocs={alloc} reuse={reuse} median_ms={dt/1e6:.4f}")
    return alloc+reuse, dt

soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (256*1024,hard))
for n in (0,1,5,100000):
    for name, expected in (("pipe", 3*(n//2)*(n//2+1)), ("copies",n),
                           ("digits", max(0, 100-n*(n-1)//2)),
                           ("stride", n*(3*n+1)//2), ("hasfour",int(n>4)),
                           ("zeros",int(n<=1))):
        v, alloc, reuse, dt = measure(name,2*n+1)
        check(v == 2*expected+1, f"{name}({n}) raw={v} expected={2*expected+1}")
        check((alloc,reuse,heap[0]) == (0,0,128), f"{name} allocated {alloc}, reused {reuse}")
        print(f"{name} n={n} result={v//2} allocs=0 ms={dt/1e6:.4f}")

# List Nat uses two scanned fields, a tagged head and a tagged or boxed tail.
tail = 1
for n in range(1000001):
    if n in (0,1,5,1000000):
        v,alloc,reuse,dt = measure("deep",tail,first+24*n)
        check(v == n*(n+1)+1, f"sum({n}) raw={v}")
        check(alloc == reuse == 0 and heap[0] == first+24*n, f"sum({n}) allocated")
        print(f"deep n={n} result={v//2} stack_KiB=256 allocs=0 ms={dt/1e6:.4f}")
        v,alloc,reuse,dt = measure("evens",tail,first+24*n)
        check(v == 2*((n+1)//2)+1 and alloc == reuse == 0, f"evens({n}) raw={v}")
        print(f"evens n={n} result={v//2} allocs=0 ms={dt/1e6:.4f}")
    off = first+24*n
    heap[off//8:off//8+3] = [(2<<48)|(1<<32),2*(n+1)+1,tail]
    tail = off

def check_list(name, v, expected):
    for x in expected:
        check(128 <= v <= heap[0]-24 and v % 8 == 0, f"{name} bad pointer {v}")
        hdr,head,v = heap[v//8:v//8+3]
        check((hdr >> 32) & 65535 == 1 and head == 2*x+1, f"{name} expected {x}, raw={head}")
    check(v == 1, f"{name} bad terminator {v}")

for n in (0,1,5,10000):
    v,alloc,reuse,dt = measure("resultlist",2*n+1)
    check_list("resultlist",v,range(1,n+1,2))
    check(alloc+reuse == (n+1)//2, f"resultlist({n}) cells={alloc+reuse}")
    print(f"resultlist n={n} allocs={alloc} output_cells={(n+1)//2}")
    v,alloc,reuse,dt = measure("blocks",2*n+1)
    check_list("blocks",v,[2]+[3,4]*n)
    check(alloc+reuse <= 2*n+4, f"blocks({n}) cells={alloc+reuse}")
    print(f"blocks n={n} allocs={alloc} reuse={reuse}")

lib.joined.restype = word
lib.joined.argtypes = [ct.c_void_p,word,word,word]
reset(first + 72)
for i,x in enumerate([7,8,9]):
    base = first//8 + 3*i
    heap[base:base+3] = [(2<<48)|(1<<32),2*x+1,1]
check_list("joined",lib.joined(arenas,first,first+24,first+48),[7,8,9])
check(heap[3] == 2, f"reassociation copied {heap[3]} cells")
print("joined allocs=2")
optimized = {}
for n in (0,1,5,2500,5000,10000):
    cells,dt = builder("build",n,5)
    check(cells == n, f"build({n}) constructed {cells} cells")
    optimized[n] = dt
resource.setrlimit(resource.RLIMIT_STACK,(soft,hard))
for n in (2500,5000,10000):
    cells,dt = builder("control",n,3)
    check(cells >= n*(n+1)//2, f"control lost quadratic work at {n}")
    print(f"n={n} speedup={dt/optimized[n]:.2f}x")
    if n == 10000:
        check(dt > optimized[n], "no measured speedup")
print("PASS uplift")
PY
