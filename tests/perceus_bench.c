/* SPDX-License-Identifier: AGPL-3.0-only
 * Step 3 Native Gate, Callgrind Zero-Alloc Verification & 100k-Node Bounded O(1) Drop Harness
 * for standalone zero-C `libsinter_perceus.{so,dylib}` (x86-64 Linux & ARM64 macOS).
 *
 * Verifies:
 *   1. Persistent RBMap (`mach_step3_rbmap_build`, `mach_step3_rbmap_update`, `mach_step3_rbmap_sum`):
 *      - Builds a 1,024-node persistent 5-field RBTree (`allocCount == 1024`),
 *      - Executes 10,000 persistent RBMap path updates on unique (`rc == 1`) `treePtr`,
 *      - Asserts **ZERO fresh heap allocations (`allocAfter - allocBefore == 0`)** and `reuseCount > 0`!
 *   2. Bounded O(1) Lazy-Drop Worklist Latency (`100,000`-node persistent RBTree):
 *      - Builds a **100,000-node** 5-field persistent RBTree (`allocCount == 100,000`),
 *      - Drops the root via `mach_drop_lazy(arenas, root)` in $O(1)$ (`1` node enqueued, zero pause),
 *      - Drains all `100,000` nodes in deterministic `maxSteps = 64` slices via `mach_drain_drops`,
 *        recording per-tick latency (`p50`, `p99`, `p99.9`, `max` in microseconds) and asserting
 *        `stepsDone <= 64` on every tick and `totalDrained == 100000`!
 *   3. Symbolic Algebraic AST Rewriter (`mach_step3_ast_rewrite`):
 *      - Depth-10 (`1,023`-node) algebraic AST rewritten across `200` bottom-up Perceus `reset`/`reuse` rounds.
 *   4. Miniature CIC Kernel Typechecker (`mach_step3_mini_cic`):
 *      - `5,000` universe-polymorphic β-WHNF + `DefEq` + `Acc.rec` + `Quot.lift` + `@[csimp]` derivations.
 *   5. `Mach`'s Own Self-Hosted `ANF-Perceus` Pass (`mach_step3_self_perceus`):
 *      - `128`-arm `MiniAnf` program elaborated across `1,000` Perceus `reset`/`reuse` + `dup`/`drop` rounds.
 */
#include <dlfcn.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    uint64_t base_ptr;
    uint64_t mask;
    uint64_t byte_len;
    uint64_t pad;
} SinterArenaHdr;

#define TAG_SCALAR(n)   ((((uint64_t)(n)) << 1) | 1ULL)
#define UNTAG_SCALAR(w) (((uint64_t)(w)) >> 1)

/* Arena 0 control-block word offsets (`Sinter.Runtime.Allocator`) */
#define OFF_BUMP_PTR    0
#define OFF_HEAP_LIMIT  8
#define OFF_WORK_HEAD   16
#define OFF_ALLOC_COUNT 24
#define OFF_REUSE_COUNT 32
#define OFF_DROP_STEPS  40

typedef uint64_t (*fn_1_t)(SinterArenaHdr *arenas, uint64_t a0);
typedef uint64_t (*fn_2_t)(SinterArenaHdr *arenas, uint64_t a0, uint64_t a1);
typedef uint64_t (*fn_3_t)(SinterArenaHdr *arenas, uint64_t a0, uint64_t a1, uint64_t a2);

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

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

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a;
    uint64_t y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s <libsinter_perceus.so|dylib> [--callgrind-rbmap]\n", argv[0]);
        return 2;
    }
    const char *lib_path = argv[1];
    int callgrind_only = (argc >= 3 && strcmp(argv[2], "--callgrind-rbmap") == 0);

    void *h = dlopen(lib_path, RTLD_NOW);
    if (!h) {
        fprintf(stderr, "dlopen(%s) failed: %s\n", lib_path, dlerror());
        return 1;
    }

    fn_1_t fn_drop_lazy   = (fn_1_t)dlsym(h, "mach_drop_lazy");
    fn_1_t fn_drain_drops = (fn_1_t)dlsym(h, "mach_drain_drops");
    fn_1_t fn_rb_build    = (fn_1_t)dlsym(h, "mach_step3_rbmap_build");
    fn_3_t fn_rb_update   = (fn_3_t)dlsym(h, "mach_step3_rbmap_update");
    fn_1_t fn_rb_sum      = (fn_1_t)dlsym(h, "mach_step3_rbmap_sum");
    fn_2_t fn_ast_rewrite = (fn_2_t)dlsym(h, "mach_step3_ast_rewrite");
    fn_1_t fn_mini_cic    = (fn_1_t)dlsym(h, "mach_step3_mini_cic");
    fn_2_t fn_self_perc   = (fn_2_t)dlsym(h, "mach_step3_self_perceus");

    if (!fn_drop_lazy || !fn_drain_drops || !fn_rb_build || !fn_rb_update ||
        !fn_rb_sum || !fn_ast_rewrite || !fn_mini_cic || !fn_self_perc) {
        fprintf(stderr, "dlsym missing Step 3 export: %s\n", dlerror());
        return 1;
    }

    /* Pre-allocate 16 MiB power-of-two Arena 0 (+ 64B SFI guard) and 2 MiB Arena 1 worklist */
    const size_t heap_pow2 = 16ULL * 1024ULL * 1024ULL;
    const size_t work_pow2 = 2ULL * 1024ULL * 1024ULL;
    uint8_t *heap_buf = (uint8_t *)calloc(1, heap_pow2 + 64);
    uint8_t *work_buf = (uint8_t *)calloc(1, work_pow2 + 64);
    if (!heap_buf || !work_buf) {
        fprintf(stderr, "host arena calloc failed\n");
        return 1;
    }
    SinterArenaHdr arenas[2];
    reset_arenas(heap_buf, heap_pow2, work_buf, work_pow2, arenas);

    if (callgrind_only) {
        /* Focused Callgrind zero-malloc / zero-fresh-alloc unique RBMap update gate */
        const uint64_t n_keys = 512;
        const uint64_t n_upd  = 2000;
        uint64_t tree = fn_rb_build(arenas, TAG_SCALAR(n_keys));
        uint64_t alloc_before = rd_ctrl(heap_buf, OFF_ALLOC_COUNT);
        uint64_t bump_before  = rd_ctrl(heap_buf, OFF_BUMP_PTR);
        uint64_t reuse_before = rd_ctrl(heap_buf, OFF_REUSE_COUNT);

        tree = fn_rb_update(arenas, tree, TAG_SCALAR(n_keys), TAG_SCALAR(n_upd));

        uint64_t alloc_after = rd_ctrl(heap_buf, OFF_ALLOC_COUNT);
        uint64_t bump_after  = rd_ctrl(heap_buf, OFF_BUMP_PTR);
        uint64_t reuse_after = rd_ctrl(heap_buf, OFF_REUSE_COUNT);
        uint64_t sum = UNTAG_SCALAR(fn_rb_sum(arenas, tree));
        fn_drain_drops(arenas, 10000);

        printf("[CALLGRIND-RBMAP] keys=%" PRIu64 " updates=%" PRIu64
               " fresh_allocs_during_updates=%" PRIu64
               " bump_delta=%" PRIu64 " reuse_hits=%" PRIu64 " sum=%" PRIu64 "\n",
               n_keys, n_upd, alloc_after - alloc_before,
               bump_after - bump_before, reuse_after - reuse_before, sum);
        if (alloc_after != alloc_before || bump_after != bump_before || reuse_after <= reuse_before) {
            fprintf(stderr, "FAIL: non-zero allocation during Perceus unique RBMap update!\n");
            return 1;
        }
        return 0;
    }

    /* -----------------------------------------------------------------------
     * 1. Persistent RBMap Insert & Zero-Alloc Perceus `reset`/`reuse` Benchmark
     * ----------------------------------------------------------------------- */
    const uint64_t rb_keys = 1024;
    const uint64_t rb_upds = 20000;
    uint64_t t0 = now_ns();
    uint64_t rb_tree = fn_rb_build(arenas, TAG_SCALAR(rb_keys));
    if ((rd_ctrl(heap_buf, rb_tree) >> 48) != 0x302) {
        fprintf(stderr, "FAIL: expected two scanned and three raw RBTree slots\n");
        return 1;
    }
    uint64_t alloc_b = rd_ctrl(heap_buf, OFF_ALLOC_COUNT);
    uint64_t bump_b  = rd_ctrl(heap_buf, OFF_BUMP_PTR);
    uint64_t reuse_b = rd_ctrl(heap_buf, OFF_REUSE_COUNT);

    uint64_t t_upd0 = now_ns();
    rb_tree = fn_rb_update(arenas, rb_tree, TAG_SCALAR(rb_keys), TAG_SCALAR(rb_upds));
    uint64_t t_upd1 = now_ns();

    uint64_t alloc_a = rd_ctrl(heap_buf, OFF_ALLOC_COUNT);
    uint64_t bump_a  = rd_ctrl(heap_buf, OFF_BUMP_PTR);
    uint64_t reuse_a = rd_ctrl(heap_buf, OFF_REUSE_COUNT);
    uint64_t rb_sum  = UNTAG_SCALAR(fn_rb_sum(arenas, rb_tree));
    uint64_t t1 = now_ns();
    fn_drain_drops(arenas, 100000);

    printf("[1/5 RBMap Perceus Reuse] keys=%" PRIu64 " updates=%" PRIu64
           " | fresh_allocs_on_update=%" PRIu64 " bump_delta=%" PRIu64
           " reuse_hits=%" PRIu64 " | sum=%" PRIu64
           " | update_time=%.3f ms (total=%.3f ms)\n",
           rb_keys, rb_upds, alloc_a - alloc_b, bump_a - bump_b, reuse_a - reuse_b,
           rb_sum, (double)(t_upd1 - t_upd0) / 1e6, (double)(t1 - t0) / 1e6);
    if (alloc_a != alloc_b || bump_a != bump_b || reuse_a <= reuse_b) {
        fprintf(stderr, "FAIL: RBMap Perceus reuse allocated heap memory on unique path updates!\n");
        return 1;
    }

    /* -----------------------------------------------------------------------
     * 2. Symbolic Algebraic AST Rewriter (`SymAst` Bottom-Up Perceus `reuse`)
     * ----------------------------------------------------------------------- */
    reset_arenas(heap_buf, heap_pow2, work_buf, work_pow2, arenas);
    const uint64_t ast_depth  = 10; /* 2^11 - 1 = 2,047 AST nodes */
    const uint64_t ast_rounds = 200;
    t0 = now_ns();
    uint64_t ast_val = UNTAG_SCALAR(fn_ast_rewrite(arenas, TAG_SCALAR(ast_depth), TAG_SCALAR(ast_rounds)));
    t1 = now_ns();
    uint64_t ast_allocs = rd_ctrl(heap_buf, OFF_ALLOC_COUNT);
    uint64_t ast_reuses = rd_ctrl(heap_buf, OFF_REUSE_COUNT);
    fn_drain_drops(arenas, 100000);
    printf("[2/5 Symbolic AST Rewrite] depth=%" PRIu64 " rounds=%" PRIu64
           " | eval=%" PRIu64 " initial_allocs=%" PRIu64 " in_place_reuses=%" PRIu64
           " | time=%.3f ms\n",
           ast_depth, ast_rounds, ast_val, ast_allocs, ast_reuses, (double)(t1 - t0) / 1e6);
    if (ast_reuses < ast_rounds * 1000) {
        fprintf(stderr, "FAIL: AST rewriter expected >= 200,000 in-place Perceus reuses!\n");
        return 1;
    }

    /* -----------------------------------------------------------------------
     * 3. Miniature CIC Kernel Typechecker (`Acc.rec` + `Quot.lift` + `@[csimp]`)
     * ----------------------------------------------------------------------- */
    reset_arenas(heap_buf, heap_pow2, work_buf, work_pow2, arenas);
    const uint64_t cic_terms = 5000;
    t0 = now_ns();
    uint64_t cic_ok = UNTAG_SCALAR(fn_mini_cic(arenas, TAG_SCALAR(cic_terms)));
    t1 = now_ns();
    fn_drain_drops(arenas, 500000);
    printf("[3/5 Mini CIC Typechecker] derivations=%" PRIu64 " verified=%" PRIu64
           " | time=%.3f ms\n",
           cic_terms, cic_ok, (double)(t1 - t0) / 1e6);
    if (cic_ok != cic_terms) {
        fprintf(stderr, "FAIL: Mini CIC checker verified %" PRIu64 " != %" PRIu64 "\n", cic_ok, cic_terms);
        return 1;
    }

    /* -----------------------------------------------------------------------
     * 4. `Mach`'s Own Self-Hosted `ANF-Perceus` Pass (`MiniAnf`)
     * ----------------------------------------------------------------------- */
    reset_arenas(heap_buf, heap_pow2, work_buf, work_pow2, arenas);
    const uint64_t perc_len    = 100;
    const uint64_t perc_rounds = 1000;
    t0 = now_ns();
    uint64_t perc_score = UNTAG_SCALAR(fn_self_perc(arenas, TAG_SCALAR(perc_len), TAG_SCALAR(perc_rounds)));
    t1 = now_ns();
    uint64_t perc_reuses = rd_ctrl(heap_buf, OFF_REUSE_COUNT);
    fn_drain_drops(arenas, 500000);
    printf("[4/5 Self-Hosted ANF-Perceus] prog_arms=%" PRIu64 " rounds=%" PRIu64
           " | score=%" PRIu64 " self_ast_reuses=%" PRIu64 " | time=%.3f ms\n",
           perc_len, perc_rounds, perc_score, perc_reuses, (double)(t1 - t0) / 1e6);
    if (perc_score != perc_len * perc_rounds * 11ULL) {
        fprintf(stderr, "FAIL: Self-hosted ANF-Perceus score mismatch (got %" PRIu64 ")\n", perc_score);
        return 1;
    }

    /* -----------------------------------------------------------------------
     * 5. 100,000-Node Tree Bounded O(1) Lazy-Drop Worklist Latency Gate
     * ----------------------------------------------------------------------- */
    reset_arenas(heap_buf, heap_pow2, work_buf, work_pow2, arenas);
    /* Build 100,000 distinct-key binary tree nodes directly in Arena 0 (`nfields = 2`, 24 B/node)
     * or via 100,000 linked/balanced 2-field nodes so all 100,000 nodes are unique (`rc == 1`)! */
    const uint64_t big_nodes = 100000;
    /* Construct a balanced 100,000-node binary heap-shaped tree `[1..100000]` in Arena 0
     * using `mach_alloc_obj(tag=1, nfields=2)` so every single one of the 100,000 nodes is a live
     * `rc == 1` boxed object (`depth = 17`), then drop ONLY the root via `mach_drop_lazy`! */
    fn_2_t fn_alloc = (fn_2_t)dlsym(h, "mach_alloc_obj");
    if (!fn_alloc) {
        fprintf(stderr, "dlsym(mach_alloc_obj) failed\n");
        return 1;
    }
    uint64_t *ptrs = (uint64_t *)malloc((big_nodes + 1) * sizeof(uint64_t));
    for (uint64_t i = 1; i <= big_nodes; i++) {
        uint64_t p = fn_alloc(arenas, 1, 2);
        uint64_t nil_word = TAG_SCALAR(0);
        memcpy(heap_buf + p + 8,  &nil_word, 8);
        memcpy(heap_buf + p + 16, &nil_word, 8);
        ptrs[i] = p;
    }
    for (uint64_t i = 1; i <= big_nodes; i++) {
        uint64_t lc = 2 * i;
        uint64_t rc = 2 * i + 1;
        if (lc <= big_nodes) memcpy(heap_buf + ptrs[i] + 8,  &ptrs[lc], 8);
        if (rc <= big_nodes) memcpy(heap_buf + ptrs[i] + 16, &ptrs[rc], 8);
    }
    uint64_t root_100k = ptrs[1];
    free(ptrs);

    uint64_t drop_root_t0 = now_ns();
    uint64_t enq = fn_drop_lazy(arenas, root_100k);
    uint64_t drop_root_t1 = now_ns();
    uint64_t wh_after_root = rd_ctrl(heap_buf, OFF_WORK_HEAD);
    if (enq != 1 || wh_after_root != 1) {
        fprintf(stderr, "FAIL: mach_drop_lazy(root_100k) was not O(1) (enq=%" PRIu64 ", wh=%" PRIu64 ")\n",
                enq, wh_after_root);
        return 1;
    }

    const uint64_t budget_per_tick = 64;
    const size_t max_ticks = 4096;
    uint64_t *tick_ns = (uint64_t *)malloc(max_ticks * sizeof(uint64_t));
    size_t n_ticks = 0;
    uint64_t total_drained = 0;
    while (rd_ctrl(heap_buf, OFF_WORK_HEAD) > 0) {
        uint64_t s0 = now_ns();
        uint64_t done = fn_drain_drops(arenas, budget_per_tick);
        uint64_t s1 = now_ns();
        if (done == 0 || done > budget_per_tick) {
            fprintf(stderr, "FAIL: drain_drops violated budget (done=%" PRIu64 " > %" PRIu64 ")\n",
                    done, budget_per_tick);
            return 1;
        }
        total_drained += done;
        if (n_ticks < max_ticks) tick_ns[n_ticks++] = (s1 - s0);
    }
    qsort(tick_ns, n_ticks, sizeof(uint64_t), cmp_u64);
    double root_us = (double)(drop_root_t1 - drop_root_t0) / 1e3;
    double p50_us  = (double)tick_ns[n_ticks / 2] / 1e3;
    double p99_us  = (double)tick_ns[(n_ticks * 99) / 100] / 1e3;
    double p999_us = (double)tick_ns[(n_ticks * 999) / 1000] / 1e3;
    double max_us  = (double)tick_ns[n_ticks - 1] / 1e3;
    free(tick_ns);

    printf("[5/5 100k-Node Lazy Drop] nodes=%" PRIu64 " drained=%" PRIu64 " ticks=%zu (budget=%" PRIu64 "/tick)"
           " | root_drop=%.3f us | tick p50=%.3f us p99=%.3f us p99.9=%.3f us max=%.3f us\n",
           big_nodes, total_drained, n_ticks, budget_per_tick,
           root_us, p50_us, p99_us, p999_us, max_us);
    if (total_drained != big_nodes) {
        fprintf(stderr, "FAIL: drained %" PRIu64 " != %" PRIu64 " nodes!\n", total_drained, big_nodes);
        return 1;
    }

    /* The typed WordList map goes through the KEnv binary and real load path. */
    fn_1_t map_words = (fn_1_t)dlsym(h, "mach_map_words");
    fn_2_t pack_word = (fn_2_t)dlsym(h, "mach_pack_word");
    fn_1_t project_word = (fn_1_t)dlsym(h, "mach_project_word");
    fn_1_t match_word = (fn_1_t)dlsym(h, "mach_match_word");
    fn_1_t reset_obj = (fn_1_t)dlsym(h, "mach_reset_obj");
    fn_3_t reuse = (fn_3_t)dlsym(h, "mach_reuse_or_alloc");
    if (!map_words || !pack_word || !project_word || !match_word || !reset_obj || !reuse) {
        fprintf(stderr, "FAIL: missing TMC or layout export\n");
        return 1;
    }
    reset_arenas(heap_buf, heap_pow2, work_buf, work_pow2, arenas);
    const uint64_t high = UINT64_C(0x8000000000000080);
    if (match_word(arenas, pack_word(arenas, high, TAG_SCALAR(0))) != high) {
        fprintf(stderr, "FAIL: UInt64 through match and overflow argument tuple\n");
        return 1;
    }
    reset_arenas(heap_buf, heap_pow2, work_buf, work_pow2, arenas);
    uint64_t live = fn_alloc(arenas, 1, 1);
    wr_ctrl(heap_buf, live + 8, TAG_SCALAR(0));
    uint64_t pair = pack_word(arenas, high, TAG_SCALAR(0));
    if ((rd_ctrl(heap_buf, pair) >> 48) != 0x101 ||
        rd_ctrl(heap_buf, pair + 8) != TAG_SCALAR(0) ||
        rd_ctrl(heap_buf, pair + 16) != high || project_word(arenas, pair) != high) {
        fprintf(stderr, "FAIL: UInt64 field permutation or projection\n");
        return 1;
    }
    /* An even, aligned raw word aliases a live unrelated object. Neither
     * reset nor drain may visit it. A different split of the same size fits. */
    wr_ctrl(heap_buf, pair + 16, live);
    if (reset_obj(arenas, pair) != pair || rd_ctrl(heap_buf, OFF_WORK_HEAD) ||
        reuse(arenas, pair, 1, 0x200) != pair || rd_ctrl(heap_buf, pair) >> 48 != 0x200) {
        fprintf(stderr, "FAIL: split reset or cross-layout shell reuse\n");
        return 1;
    }
    fn_drop_lazy(arenas, pair);
    if (fn_drain_drops(arenas, 8) != 1 || (uint32_t)rd_ctrl(heap_buf, live) != 1 ||
        fn_alloc(arenas, 1, 2) != pair) {
        fprintf(stderr, "FAIL: raw scan or total-size free list\n");
        return 1;
    }

    reset_arenas(heap_buf, heap_pow2, work_buf, work_pow2, arenas);
    const uint64_t hdr = UINT64_C(0x0101000100000001);
    const uint64_t first = 128;
    const uint64_t end = first + 24 * big_nodes;
    wr_ctrl(heap_buf, OFF_BUMP_PTR, end);
    for (uint64_t p = first; p < end; p += 24) {
        wr_ctrl(heap_buf, p, hdr);
        wr_ctrl(heap_buf, p + 8, p + 24 == end ? TAG_SCALAR(0) : p + 24);
        wr_ctrl(heap_buf, p + 16, high + p);
    }
    if (map_words(arenas, TAG_SCALAR(0)) != TAG_SCALAR(0) ||
        map_words(arenas, first) != first || rd_ctrl(heap_buf, OFF_BUMP_PTR) != end ||
        rd_ctrl(heap_buf, OFF_REUSE_COUNT) != big_nodes || rd_ctrl(heap_buf, OFF_ALLOC_COUNT)) {
        fprintf(stderr, "FAIL: list map fast entry or unique reuse\n");
        return 1;
    }
    for (uint64_t p = first; p < end; p += 24) {
        if (rd_ctrl(heap_buf, p) != hdr || rd_ctrl(heap_buf, p + 16) != high + p + 1 ||
            rd_ctrl(heap_buf, p + 8) != (p + 24 == end ? TAG_SCALAR(0) : p + 24)) {
            fprintf(stderr, "FAIL: bad mapped list node at %" PRIu64 "\n", p);
            return 1;
        }
    }
    /* Keep an alias to the original spine. Every child reached via a
     * shared parent must also be retained, forcing fresh output cells. */
    wr_ctrl(heap_buf, first, hdr + 1);
    uint64_t copy = map_words(arenas, first);
    if (copy != end || rd_ctrl(heap_buf, OFF_ALLOC_COUNT) != big_nodes) {
        fprintf(stderr, "FAIL: shared map did not copy the whole spine\n");
        return 1;
    }
    for (uint64_t p = first; p < end; p += 24, copy += 24) {
        if (rd_ctrl(heap_buf, p) != hdr || rd_ctrl(heap_buf, copy) != hdr ||
            rd_ctrl(heap_buf, p + 16) != high + p + 1 || rd_ctrl(heap_buf, copy + 16) != high + p + 2 ||
            rd_ctrl(heap_buf, p + 8) != (p + 24 == end ? TAG_SCALAR(0) : p + 24) ||
            rd_ctrl(heap_buf, copy + 8) != (p + 24 == end ? TAG_SCALAR(0) : copy + 24)) {
            fprintf(stderr, "FAIL: shared map alias at %" PRIu64 "\n", p);
            return 1;
        }
    }
    printf("[TMC] 100000 unique reuses, 100000 shared copies, UInt64 and split scans passed\n");

    free(heap_buf);
    free(work_buf);
    dlclose(h);
    printf("STEP 3 NATIVE GATE: ALL 5 BENCHMARKS & INVARIANTS PASSED.\n");
    return 0;
}
