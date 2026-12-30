/* SPDX-License-Identifier: AGPL-3.0-only
 * End-to-end native execution harness for zero-C `.so` (Linux x86-64) and
 * `.dylib` (macOS ARM64) binaries compiled directly from `real_lean_prog.lean`
 * via `lean -o` -> `sinterc compile-olean` (0 C runtime, 0 libc, 0 libleanshared).
 */
#include <dlfcn.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t base_ptr;
    uint64_t mask;
    uint64_t byte_len;
    uint64_t pad;
} SinterArenaHdr;

#define TAG_SCALAR(n)   ((((uint64_t)(n)) << 1) | 1ULL)

#define OFF_BUMP_PTR    0
#define OFF_HEAP_LIMIT  8
#define OFF_WORK_HEAD   16
#define OFF_ALLOC_COUNT 24
#define OFF_REUSE_COUNT 32
#define OFF_DROP_STEPS  40

typedef uint64_t (*sinter_fn1_t)(SinterArenaHdr *arenas, uint64_t a0);
typedef uint64_t (*plugin_fn1_t)(uint64_t a0);

static uint64_t rd_ctrl(const uint8_t *heap_base, size_t off) {
    uint64_t v;
    memcpy(&v, heap_base + off, 8);
    return v;
}

static void wr_ctrl(uint8_t *heap_base, size_t off, uint64_t v) {
    memcpy(heap_base + off, &v, 8);
}

static void reset_arenas(uint8_t *heap_buf, size_t heap_pow2,
                         uint8_t *work_buf, size_t work_pow2,
                         SinterArenaHdr arenas[2]) {
    memset(heap_buf, 0, 128);
    wr_ctrl(heap_buf, OFF_BUMP_PTR, 128ULL);
    wr_ctrl(heap_buf, OFF_HEAP_LIMIT, (uint64_t)heap_pow2);
    arenas[0].base_ptr = (uint64_t)(uintptr_t)heap_buf;
    arenas[0].mask     = (uint64_t)(heap_pow2 - 1);
    arenas[0].byte_len = (uint64_t)heap_pow2;
    arenas[0].pad      = 0;

    arenas[1].base_ptr = (uint64_t)(uintptr_t)work_buf;
    arenas[1].mask     = (uint64_t)(work_pow2 - 1);
    arenas[1].byte_len = (uint64_t)work_pow2;
    arenas[1].pad      = 0;
}

/* Exact mathematical reference for `real_scalar_bench(n)`:
 *   triSum(n) + (n + 6) = n*(n+1)/2 + n + 6 */
static uint64_t expected_scalar(uint64_t n) {
    return (n * (n + 1)) / 2 + n + 6;
}

/* Exact mathematical reference for `real_tree_bench(depth)`:
 *   buildTree(d, 1) has 2^d leaves with average value 1 + 1.5*d,
 *   mapLeaves adds +3 to every leaf, swapTree adds +1 to every leaf,
 *   so each leaf contributes (avg + 4) = 5 + 1.5*d, plus countLeaves = 2^d:
 *   total + nodes = 2^d * (6 + 1.5*d) = 2^(d-1) * (12 + 3*d) for d >= 1, and 6 for d == 0. */
static uint64_t expected_tree(uint64_t d) {
    if (d == 0) return 6;
    uint64_t half_leaves = 1ULL << (d - 1);
    return half_leaves * (12 + 3 * d);
}

/* Compare the complete tagged word. Shifting first would hide a wrong tag. */
static void check_scalar(const char *name, uint64_t input, uint64_t got, uint64_t expected) {
    if (got != TAG_SCALAR(expected)) {
        fprintf(stderr, "FAIL %s(%" PRIu64 "): raw 0x%" PRIx64 ", expected 0x%" PRIx64 "\n",
                name, input, got, (uint64_t)TAG_SCALAR(expected));
        exit(1);
    }
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s <libreal_lean_prog.so|dylib> [libplugin.so|dylib]\n", argv[0]);
        return 2;
    }

    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h) {
        fprintf(stderr, "dlopen(%s) failed: %s\n", argv[1], dlerror());
        return 1;
    }

    sinter_fn1_t fn_scalar = (sinter_fn1_t)dlsym(h, "l_real__scalar__bench");
    sinter_fn1_t fn_tree   = (sinter_fn1_t)dlsym(h, "l_real__tree__bench");
    sinter_fn1_t fn_branch = (sinter_fn1_t)dlsym(h, "l_real__branch__bench");
    sinter_fn1_t fn_drain  = (sinter_fn1_t)dlsym(h, "mach_drain_drops");

    if (!fn_scalar || !fn_tree || !fn_branch || !fn_drain) {
        fprintf(stderr, "dlsym failed: %s\n", dlerror());
        return 1;
    }

    const size_t heap_pow2 = 4ULL * 1024ULL * 1024ULL;
    const size_t work_pow2 = 1ULL * 1024ULL * 1024ULL;
    uint8_t *heap_buf = (uint8_t *)calloc(1, heap_pow2 + 64);
    uint8_t *work_buf = (uint8_t *)calloc(1, work_pow2 + 64);
    if (!heap_buf || !work_buf) {
        fprintf(stderr, "calloc failed\n");
        return 1;
    }

    SinterArenaHdr arenas[2];
    reset_arenas(heap_buf, heap_pow2, work_buf, work_pow2, arenas);

    /* 1. Verify real_scalar_bench across multiple inputs */
    for (uint64_t n = 0; n <= 100; n++) {
        check_scalar("real_scalar_bench", n, fn_scalar(arenas, TAG_SCALAR(n)), expected_scalar(n));
    }
    printf("[PASS] real_scalar_bench (0..100): exact match (real_scalar_bench(100) = %" PRIu64 ")\n",
           expected_scalar(100));

    /* 2. Verify real_tree_bench across depths 0..8 */
    for (uint64_t d = 0; d <= 8; d++) {
        reset_arenas(heap_buf, heap_pow2, work_buf, work_pow2, arenas);
        uint64_t got = fn_tree(arenas, TAG_SCALAR(d));
        uint64_t exp = expected_tree(d);
        uint64_t allocs = rd_ctrl(heap_buf, OFF_ALLOC_COUNT);
        uint64_t reuses = rd_ctrl(heap_buf, OFF_REUSE_COUNT);
        /* Shared resets can pay down pending drops during fn_tree itself. */
        uint64_t prior = rd_ctrl(heap_buf, OFF_DROP_STEPS);
        uint64_t drained = fn_drain(arenas, 100000);
        check_scalar("real_tree_bench", d, got, exp);
        if (rd_ctrl(heap_buf, OFF_WORK_HEAD) != 0 || rd_ctrl(heap_buf, OFF_DROP_STEPS) != prior + drained) {
            fprintf(stderr, "FAIL incomplete drop drain at depth %" PRIu64 "\n", d);
            return 1;
        }
        if (d == 8) {
            printf("[PASS] real_tree_bench(depth=%" PRIu64 "): got=%" PRIu64 " == expected=%" PRIu64
                   " | allocs=%" PRIu64 " reuses=%" PRIu64 " drained=%" PRIu64 "\n",
                   d, got >> 1, exp, allocs, reuses, prior + drained);
        }
    }

    for (uint64_t n = 0; n <= 100; n++) {
        reset_arenas(heap_buf, heap_pow2, work_buf, work_pow2, arenas);
        check_scalar("real_branch_bench", n, fn_branch(arenas, TAG_SCALAR(n)), (n + 2) * (n + 3));
        fn_drain(arenas, 100000);
    }
    printf("[PASS] real_branch_bench (0..100): empty, mul, captured argument\n");
    dlclose(h);

    /* 3. Optional arena-free Lean `--load-dynlib` C-ABI plugin verification */
    if (argc >= 3) {
        void *hp = dlopen(argv[2], RTLD_NOW);
        if (!hp) {
            fprintf(stderr, "dlopen plugin (%s) failed: %s\n", argv[2], dlerror());
            return 1;
        }
        plugin_fn1_t pfn = (plugin_fn1_t)dlsym(hp, "l_real__scalar__bench");
        if (!pfn) {
            fprintf(stderr, "dlsym plugin failed: %s\n", dlerror());
            return 1;
        }
        for (uint64_t n = 0; n <= 100; n++) {
            check_scalar("plugin real_scalar_bench", n, pfn(TAG_SCALAR(n)), expected_scalar(n));
        }
        printf("[PASS] --plugin C-ABI dynlib (0..100), l_real__scalar__bench(100) = %" PRIu64 "\n",
               expected_scalar(100));
        dlclose(hp);
    }

    free(heap_buf);
    free(work_buf);
    printf("REAL LEAN -> OLEAN -> SINTERC -> NATIVE BINARY GATE PASSED!\n");
    return 0;
}
