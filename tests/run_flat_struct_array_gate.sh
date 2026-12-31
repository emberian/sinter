#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Compare one closed Lean workload through leanc and Sinter on Linux x86-64.
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || { echo 'Requires Linux x86-64' >&2; exit 1; }
cd "$(dirname "$0")/.."
if grep -nE '(^|[^[:alnum:]_])(sorry|axiom|native_decide|csimp)([^[:alnum:]_]|$)' \
    Sinter/Core/FlatStructArray{,Test}.lean; then exit 1; fi
lake build Sinter.Core.FlatStructArray Sinter.Core.FlatStructArrayTest
lake env leanchecker --verbose Sinter.Core.FlatStructArray Sinter.Core.FlatStructArrayTest
cli=${SINTERC:-.lake/build/bin/sinterc}
if [[ ! -x $cli ]]; then lake build sinterc; fi
out=$(mktemp -d .lake/flat-struct-XXXXXXXX)
trap 'rm -rf "$out"' EXIT

# Isolate the exact definitions from the test module so both compilers
# see identical source and only Init dependencies.
sed -n '/^-- BEGIN native workload$/,/^-- END native workload$/p' \
    Sinter/Core/FlatStructArrayTest.lean > "$out/Probe.lean"
(cd "$out" && lean -o Probe.olean -c Probe.c -Dcompiler.postponeCompile=false Probe.lean)
lean --run tests/real_apps_bench/Imports.lean Init > "$out/imports"
"$cli" compile-olean --lib-list "$out/imports" "$out/Probe.olean" --target x86_64 \
    --allow-partial --entry fill=fill --entry update=update --entry sweep=sweep \
    --entry overwrite=overwrite --entry grow=grow --out-dir "$out" --name flat | tee "$out/log"
grep -q 'CERTIFIED .*libflat.so' "$out/log"
readelf -h "$out/libflat.so" | grep 'Machine:.*X86-64'

cat > "$out/boxed.c" <<'C'
#include <lean/lean.h>
typedef uint64_t W;

// The separate counting build observes actual constructor allocations,
// including the fallback after the generated reuse check.
#ifdef COUNT
W boxes, buffers;
static lean_object *count_ctor(unsigned tag, unsigned n, unsigned bytes) {
    if (n || bytes != 32) __builtin_trap();
    boxes++;
    return lean_alloc_ctor(tag, n, bytes);
}
static lean_object *count_buffer(lean_object *n) {
    buffers++;
    return lean_mk_empty_array_with_capacity(n);
}
#define lean_alloc_ctor count_ctor
#define lean_mk_empty_array_with_capacity count_buffer
#endif
#include "Probe.c"
C
cat > "$out/driver.c" <<'C'
#include <lean/lean.h>
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
typedef uint64_t W;
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed line %d: %s\n", __LINE__, #x); exit(1); } } while (0)
extern W boxes, buffers;
extern lean_object *initialize_Probe(uint8_t);
extern lean_object *ip10_fill(lean_object *);
extern lean_object *ip10_update(lean_object *, lean_object *);
extern W ip10_sweep(lean_object *);

// perf stat starts disabled. Acknowledge each change before proceeding.
static void counters(const char *cmd) {
    if (!getenv("IP10_CTL")) return;
    int ctl = atoi(getenv("IP10_CTL")), ack = atoi(getenv("IP10_ACK"));
    char buf[16];
    CHECK(write(ctl, cmd, strlen(cmd)) == (ssize_t)strlen(cmd));
    CHECK(read(ack, buf, sizeof(buf)) >= 3 && !memcmp(buf, "ack", 3));
}

static W now(void) {
    struct timespec t;
    CHECK(!clock_gettime(CLOCK_MONOTONIC_RAW, &t));
    return (W)t.tv_sec * 1000000000 + t.tv_nsec;
}
typedef W (*Unary)(W *, W);
typedef W (*Binary)(W *, W, W);
typedef W (*Ternary)(W *, W, W, W);
static W views[8], *heap;
static W *at(W p) { CHECK(p >= 128 && p < views[2] && p % 8 == 0); return heap + p / 8; }
static void layout(W a, W n) {
    CHECK(at(a)[0] == ((4ULL << 56) | (0xfff8ULL << 32) | 1));
    CHECK(at(a)[1] == n && at(a)[2] >= n);
}
static void aliases(void *lib, Unary fill, Unary drop, Unary drain) {
    Unary dup = dlsym(lib, "mach_dup_val");
    Binary alloc = dlsym(lib, "mach_alloc_obj"), grow = dlsym(lib, "grow");
    Ternary writeRow = dlsym(lib, "overwrite");
    CHECK(dup && alloc && grow && writeRow);
    W leaf = alloc(views, 13, 0), a = fill(views, 7); // tagged Nat 3
    layout(a, 3);
    W count = heap[3];
    CHECK(writeRow(views, a, 3, leaf) == a && heap[3] == count);
    W old[] = {2,3,4,5, leaf,100,101,102, 0,1,2,3};
    CHECK(!memcmp(at(a)+3, old, sizeof(old)));
    dup(views, a);
    CHECK(writeRow(views, a, 7, 22) == a && heap[3] == count); // rejected before COW
    W b = writeRow(views, a, 5, 37);
    CHECK(b != a && heap[3] == count+1);
    drain(views, UINT64_MAX);
    layout(a, 3);
    layout(b, 3);
    CHECK(!memcmp(at(a)+3, old, sizeof(old)));
    W edited[] = {2,3,4,5, leaf,100,101,102, 37,100,101,102};
    CHECK(!memcmp(at(b)+3, edited, sizeof(edited)));
    dup(views, b);
    W c = grow(views, b, 58);
    drain(views, UINT64_MAX);
    layout(b, 3);
    layout(c, 4);
    CHECK(c != b && !memcmp(at(b)+3, edited, sizeof(edited)));
    CHECK(!memcmp(at(c)+3, edited, sizeof(edited)));
    CHECK(!memcmp(at(c)+15, (W[]){58,200,201,202}, 32));
    drop(views, a); drop(views, b); drop(views, c);
    CHECK(drain(views, UINT64_MAX) == 3 && *at(leaf) == ((13ULL << 32) | 1));
    drop(views, leaf);
    CHECK(drain(views, UINT64_MAX) == 1);
    puts("PASS stride, unique update, alias set, alias growth, bounds, non-scanning drop");
}

int main(int argc, char **argv) {
    CHECK(argc == 3);
    int flat = strcmp(argv[1], "boxed") != 0;
    W n = strtoull(argv[2], NULL, 10), steps = n == 65536 ? 1000000 : 0;
    CHECK(0 < n && n <= 65536);
    W reps = (1 << 22) / n, a = 0, size = 0;
    Unary fill = NULL, sweep = NULL, drop = NULL, drain = NULL;
    Binary update = NULL;
    lean_object *xs = NULL;
    if (flat) {
        void *lib = dlopen("./libflat.so", RTLD_NOW | RTLD_LOCAL);
        CHECK(lib);
        fill = dlsym(lib, "fill"); update = dlsym(lib, "update"); sweep = dlsym(lib, "sweep");
        drop = dlsym(lib, "mach_drop_lazy"); drain = dlsym(lib, "mach_drain_drops");
        CHECK(fill && update && sweep && drop && drain);
        for (int i = 0; i < 2; i++) {
            W len = 1ULL << (i ? 20 : 26);
            views[4*i] = (W)calloc(1, len + 64);
            CHECK(views[4*i]);
            views[4*i+1] = len-1; views[4*i+2] = len;
        }
        heap = (W *)views[0]; heap[0] = 128; heap[1] = views[2];
        if (!strcmp(argv[1], "alias")) { aliases(lib, fill, drop, drain); return 0; }
    } else {
        lean_object *r = initialize_Probe(1);
        CHECK(lean_io_result_is_ok(r));
        lean_dec(r);
        lean_io_mark_end_initialization();
    }
    W t0 = now();
    if (flat) a = fill(views, 2*n+1);
    else xs = ip10_fill(lean_box(n));
    W t1 = now();
    if (flat) CHECK(update(views, a, 2*steps+1) == a);
    else CHECK(ip10_update(xs, lean_box(steps)) == xs);
    W t2 = now();
    W digest = 0;
    counters("enable\n");
    W t3 = now();
    for (W r = 0; r < reps; r++) {
        if (flat) digest += sweep(views, a);
        else { lean_inc(xs); digest += ip10_sweep(xs); }
    }
    W t4 = now();
    counters("disable\n");
    CHECK(digest == reps * (2*n*(n-1) + 6*n + steps*16));
    if (flat) {
        layout(a, n);
        CHECK(at(a)[2] == n && heap[3] == 1 && heap[4] == 0);
        size = 24 + 32*at(a)[2];
    } else {
        CHECK(lean_array_size(xs) == n && lean_array_capacity(xs) == n);
        size = lean_object_byte_size(xs);
        for (W i = 0; i < n; i++) size += lean_object_byte_size(lean_array_cptr(xs)[i]);
    }
    // Check all four fields separately. Their sum alone cannot detect a
    // permutation or updates directed to the wrong row.
    unsigned hits[65536] = {0};
    for (W k = 0; k < steps; k++) hits[(k * 40503) % 65536]++;
    for (W i = 0; i < n; i++) {
        W *p = flat ? at(a) + 3 + 4*i : (W *)lean_ctor_scalar_cptr(lean_array_cptr(xs)[i]);
        for (W j = 0; j < 4; j++) CHECK(p[j] == n-1-i + j + (2*j+1)*hits[i]);
    }
#ifdef COUNT
    CHECK(boxes == n+steps && buffers == 1);
    printf("boxed row allocations %lu, buffers %lu\n", boxes, buffers);
#else
    printf("%lu %lu %lu %lu %lu %lu %lu\n", t1-t0, t2-t1, t4-t3, digest, size,
           flat ? heap[3] : 0, flat ? heap[0] - 128 : 0);
#endif
    if (flat) { drop(views, a); CHECK(drain(views, UINT64_MAX) == 1 && heap[2] == 0); }
    else lean_dec(xs);
}
C
(
cd "$out"
prefix=$(lean --print-prefix)
export LD_LIBRARY_PATH="$prefix/lib/lean:${LD_LIBRARY_PATH:-}"
for mode in driver count; do
    flags=()
    if [[ $mode == count ]]; then flags+=(-DCOUNT); fi
    leanc -O3 -DNDEBUG -DLEAN_EXPORTING "${flags[@]}" -c boxed.c -o "$mode.o"
    cc -O3 -DNDEBUG -I"$prefix/include" "${flags[@]}" driver.c "$mode.o" \
        -L"$prefix/lib/lean" -lleanshared -ldl -o "$mode"
done
./driver alias 3
./count boxed 65536
python3 - <<'PY'
import os
import statistics
import subprocess

# One warmup, then nine interleaved fresh-process trials on one logical CPU.
available = sorted(os.sched_getaffinity(0))
cpu = available[(len(available)-1)//2]
os.sched_setaffinity(0, {cpu})
print(f"CPU {cpu}, medians of 9 runs, 4194304 rows per sweep batch", flush=True)
for n in (512, 8192, 65536):
    samples = {"boxed": [], "flat": []}
    for trial in range(10):
        for mode in (samples if trial % 2 == 0 else reversed(samples)):
            raw = subprocess.check_output(["./driver", mode, str(n)], timeout=30)
            sample = list(map(int, raw.split()))
            if trial:
                samples[mode].append(sample)
    assert len({s[3] for ss in samples.values() for s in ss}) == 1
    for mode, ss in samples.items():
        fill, update, sweeps, checksum, size, alloc, arena = map(statistics.median, zip(*ss))
        if mode == "flat":
            assert size == 24 + n * 32
        else:
            assert size >= 24 + n * 48
        print(f"{mode:5} N={n:5} fill={fill/1e6:.3f} ms updates={update/1e6:.3f} ms "
              f"sweeps={sweeps/1e6:.3f} ms live={size} checksum={checksum}"
              + (f" allocations={alloc} arena_delta={arena}" if mode == "flat" else ""),
              flush=True)
        if os.getenv("IP10_PERF") == "1":
            # AMD Milan. Enable events around the sweeps only, in a separate process.
            ctl, send = os.pipe()
            receive, ack = os.pipe()
            p = subprocess.run(["perf", "stat", "-D", "-1", "--control", f"fd:{ctl},{ack}",
                                "-x,", "-e", "L1-dcache-loads:u,L1-dcache-load-misses:u,"
                                "l2_cache_misses_from_dc_misses:u", "./driver", mode, str(n)],
                               check=True, capture_output=True, text=True, timeout=30,
                               pass_fds=(ctl, send, receive, ack),
                               env=dict(os.environ, IP10_CTL=str(send), IP10_ACK=str(receive)))
            for fd in (ctl, send, receive, ack):
                os.close(fd)
            print(p.stderr.strip())
            if "<not" in p.stderr:
                raise SystemExit("perf counters unavailable")
PY
)
