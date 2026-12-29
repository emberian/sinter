/* SPDX-License-Identifier: AGPL-3.0-only */
/* Adapted from incinerator_bench.c. Keep its workloads,
 * timing boundaries, controls and checksums. Exercise the leased allocator,
 * bounded binary drain and vector sweep in the native rows.
 * clang -std=c11 -O3 -pthread tests/incinerator_fast_bench.c -o bench [-ldl]
 * ./bench LIB check
 * ./bench LIB tree|map|cycles|sweep|dag incin|fresh|malloc|mi|atomic [MIMALLOC_LIB]
 * Run each pair in a fresh process for independent peak RSS. Cycles come
 * from process accounting on Darwin and inherited user PMU counts on Linux.
 */
#define _GNU_SOURCE
#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#include "../host/sinter_incinerator_fast.h"
#include <inttypes.h>
#include <stdio.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libproc.h>
#else
#include <linux/perf_event.h>
#include <sched.h>
#include <sys/syscall.h>
#endif

#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "%s:%d failed %s\n", __FILE__, __LINE__, #expr); abort(); \
} } while (0)
enum { N = 1000000, GROUPS = N / 8, THREADS = 8, READS = 10000000, TRIALS = 101 };
static SinterFastCode code;
static SinterFastPool arena;
static SinterVat *vat;
static bool native, reuse;
static void *(*allocate_bytes)(size_t) = malloc;
static void (*free_bytes)(void *) = free;
static const char *work, *mode;
static uint64_t samples[65536];
static size_t nsamples;
static uint64_t elapsed, cycles, start_ns, start_cycles;
#ifndef __APPLE__
static int counter = -1;
#endif

static uint64_t clock_ns(void) {
    struct timespec ts;
    CHECK(clock_gettime(CLOCK_MONOTONIC_RAW, &ts) == 0);
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

static uint64_t cycle_count(void) {
#ifdef __APPLE__
    struct rusage_info_v4 ru;
    CHECK(!proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&ru));
    return ru.ri_cycles;
#else
    uint64_t value;
    if (counter < 0) return 0;
    CHECK(read(counter, &value, sizeof value) == sizeof value);
    return value;
#endif
}

static void begin(void) {
    start_cycles = cycle_count();
    start_ns = clock_ns();
}

static void end(void) {
    elapsed += clock_ns() - start_ns;
    cycles += cycle_count() - start_cycles;
}

static int compare(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void report(uint64_t ops, uint64_t result) {
    CHECK(nsamples && nsamples <= sizeof samples / sizeof *samples);
    qsort(samples, nsamples, sizeof *samples, compare);
    struct rusage r;
    CHECK(!getrusage(RUSAGE_SELF, &r));
    uint64_t kb = r.ru_maxrss;
#ifdef __APPLE__
    kb /= 1024;
#endif
    printf("%s %s ops=%" PRIu64 " ns=%" PRIu64 " ns/op=%.6f cycles=%" PRIu64
           " cyc/op=%.6f p99_us=%.3f samples=%zu peak_KiB=%" PRIu64 " result=%" PRIu64 "\n",
           work, mode, ops, elapsed, (double)elapsed / ops, cycles, (double)cycles / ops,
           samples[(nsamples * 99 + 99) / 100 - 1] / 1000., nsamples, kb, result);
}

static bool bit_at(SinterObj *o, const uint64_t map[32]) {
    size_t i = sinter_slot(sinter_base(o), o);
    return (map[i / 64] >> (i % 64)) & 1;
}

static bool allocated(SinterObj *o) {
    return bit_at(o, sinter_base(o)->alloc);
}

static size_t audit_pool(SinterPool *p) {
    size_t live = 0;
    for (size_t i = 0; i < p->used; ++i) {
        SinterSegmentHdr *s = sinter_segment(p, i);
        unsigned summary = 0;
        for (unsigned w = 0; w < 32; ++w) {
            uint64_t reserved = sinter_reserved(sinter_capacity(s), w);
            CHECK((s->perceus[w] & reserved) == reserved);
            CHECK(!(s->perceus[w] & ~s->alloc[w]) && !s->mark[w]);
            live += __builtin_popcountll(s->alloc[w] & ~reserved);
            summary |= (unsigned)(s->alloc[w] == UINT64_MAX) << w;
        }
        CHECK(summary == s->fullSummary && s->cursor < 2048);
    }
    return live;
}

static void collect(SinterVat *v) {
    CHECK(sinter_start(v->pool));
    sinter_fast_wait(v);
    CHECK(!pthread_join(v->pool->collector, NULL));
}

static uint64_t random_word(void) {
    static uint64_t state = UINT64_C(0x49353ea71ff9dcb5);
    state ^= state << 13;
    state ^= state >> 7;
    return state ^= state << 17;
}

static uint64_t summary(const SinterSegmentHdr *s) {
    uint64_t full = 0;
    for (unsigned w = 0; w < 32; ++w) full |= (uint64_t)(s->alloc[w] == UINT64_MAX) << w;
    return full;
}

/* Compare a random prefix of each lease against independent, increasing
 * single-slot allocations. The reference never sets a speculative bit. */
static void differential(void) {
    CHECK(sinter_fast_pool_init(&arena, code, 6, 1));
    vat = sinter_attach(&arena.base, 0);
    for (unsigned c = 0; c < 6; ++c) {
        SinterSegmentHdr *s = sinter_refill(vat, c);
        CHECK(s);
        SinterView view = sinter_view(s);
        size_t cap = sinter_capacity(s);
        for (unsigned t = 0; t < 4096; ++t) {
            for (unsigned w = 0; w < 32; ++w) {
                uint64_t pad = sinter_reserved(cap, w);
                s->alloc[w] = (t % 13 == 0 || (random_word() & 3) == 0) ?
                              UINT64_MAX : random_word() | pad;
                s->perceus[w] = (random_word() & s->alloc[w]) | pad;
                s->mark[w] = random_word() & s->alloc[w] & ~pad;
            }
            s->fullSummary = summary(s);
            s->cursor = t % 2048;
            vat->phase = t % 4;
            vat->active[c] = s->fullSummary == UINT32_MAX ? NULL : s;
            s->next = NULL;
            SinterSegmentHdr ref = *s;
            unsigned w = 0;
            while (w < 32 && ref.alloc[w] == UINT64_MAX) ++w;
            if (w < 32) {
                SinterLease *l = &sinter_fast_leases(vat)[c];
                CHECK(sinter_fast_claim(vat, l, c) && l->word == w);
                CHECK(l->free_mask == ~ref.alloc[w] && s->alloc[w] == UINT64_MAX);
                ref.cursor = ((w+1) & 31) * 64;
                unsigned max = (unsigned)__builtin_popcountll(l->free_mask);
                unsigned count = t % 5 == 0 ? max : random_word() % (max + 1);
                unsigned b = 0;
                for (unsigned k = 0; k < count; ++k) {
                    while (b < 64 && ((ref.alloc[w] >> b) & 1)) ++b;
                    CHECK(b < 64);
                    SinterObj *o = sinter_fast_alloc(vat, 16u << c, 0xa55a, 1);
                    CHECK(o == sinter_at(s, 64*w+b) && o->rc == 1 && o->tag == 0xa55a);
                    CHECK(o->nfields == 1 && !sinter_read(o, 0));
                    uint64_t mask = UINT64_C(1) << b;
                    ref.alloc[w] |= mask;
                    ref.perceus[w] |= mask;
                    if (vat->phase >= SINTER_SYNC2) ref.mark[w] |= mask;
                    CHECK(l->free_mask == ~ref.alloc[w]);
                }
                sinter_fast_flush(vat);
                ref.fullSummary = summary(&ref);
                CHECK(!l->free_mask && vat->active[c] == (ref.fullSummary == UINT32_MAX ? NULL : s));
            }
            CHECK(!memcmp(s, &ref, sizeof ref));
            for (unsigned j = 0; j < cap; ++j) {
                uint64_t b = UINT64_C(1) << (j%64);
                if (!(ref.perceus[j/64] & b) && !(ref.mark[j/64] & b))
                    ref.alloc[j/64] &= ~b;
            }
            memset(ref.mark, 0, sizeof ref.mark);
            ref.fullSummary = summary(&ref);
            CHECK(sinter_fast_sweep(&view) == ref.fullSummary && !memcmp(s, &ref, sizeof ref));
        }
    }
    sinter_fast_pool_destroy(&arena);
}

static void geometry(void) {
    static const unsigned caps[] = {1984,992,496,248,124,62};
    CHECK(sinter_fast_pool_init(&arena, code, 12, 1));
    vat = sinter_attach(&arena.base, 0);
    CHECK(!sinter_fast_alloc(vat, 513, 0, 0) && !sinter_fast_alloc(vat, 16, 0, 2));
    for (unsigned c = 0; c < 6; ++c) {
        size_t bytes = 16u << c;
        SinterObj *a[1985];
        for (unsigned i = 0; i <= caps[c]; ++i) {
            SinterObj *o = a[i] = sinter_fast_alloc(vat, bytes, 42, 1);
            CHECK(o && o->rc == 1 && o->tag == 42 && o->nfields == 1 && !sinter_read(o, 0));
            SinterSegmentHdr *s = sinter_base(o);
            CHECK(sinter_capacity(s) == caps[c] && ((uintptr_t)o % bytes) == 0);
            CHECK(sinter_slot(s, o) == i % caps[c] && allocated(o) && bit_at(o, s->perceus));
            CHECK(sinter_base((unsigned char *)o + bytes - 1) == s);
            memset((unsigned char *)o + 8, 0xa5, bytes - 8);
            atomic_store(sinter_fields(o), NULL);
        }
        SinterView view = sinter_view(sinter_base(a[0]));
        CHECK(view.base != sinter_base(a[caps[c]]) && view.base->fullSummary == UINT32_MAX);
        sinter_fast_flush(vat);
        sinter_fast_release(vat, a[1]);
        view.base->cursor = 61;
        CHECK(sinter_fast_alloc(vat, bytes, 77, 1) == a[1] && a[1]->tag == 77);
        for (unsigned i = 0; i <= caps[c]; ++i) {
            for (size_t j = 16; j < bytes; ++j) CHECK(((unsigned char *)a[i])[j] == 0xa5);
            sinter_fast_release(vat, a[i]);
        }
    }
    CHECK(arena.base.used == 12 && audit_pool(&arena.base) == 0);
    CHECK(!sinter_fast_alloc(vat, 513, 1, 0));
    sinter_fast_pool_destroy(&arena);
}

/* Exhaust a fixed pool, move between segments while a different one
 * becomes writable, and return a pending lease through a real handshake. */
static void lease_edges(void) {
    CHECK(sinter_fast_pool_init(&arena, code, 2, 1));
    vat = sinter_attach(&arena.base, 0);
    SinterObj *a[1984];
    for (unsigned i = 0; i < 993; ++i) {
        a[i] = sinter_fast_alloc(vat, 32, 5, 2);
        CHECK(a[i]);
    }
    sinter_fast_release(vat, a[63]);
    for (unsigned i = 993; i < 1056; ++i) {
        a[i] = sinter_fast_alloc(vat, 32, 5, 2);
        CHECK(a[i] == sinter_at(sinter_segment(&arena.base, 1), i-992));
    }
    CHECK(sinter_fast_alloc(vat, 32, 5, 2) == a[63]);
    for (unsigned i = 1056; i < 1984; ++i) {
        a[i] = sinter_fast_alloc(vat, 32, 5, 2);
        CHECK(a[i]);
    }
    CHECK(!sinter_fast_alloc(vat, 32, 5, 2) && !vat->active[1]);
    CHECK(audit_pool(&arena.base) == 1984);
    for (unsigned i = 448; i < 512; ++i) sinter_fast_release(vat, a[i]);
    CHECK(sinter_fast_alloc(vat, 32, 5, 2) == a[448]);
    sinter_fast_release(vat, a[448]);
    collect(vat);
    CHECK(audit_pool(&arena.base) == 1920 && vat->allocations - vat->frees == 1920);
    CHECK(!sinter_fast_leases(vat)[1].free_mask && vat->active[1] && !vat->active[1]->next);
    for (unsigned i = 448; i < 512; ++i) CHECK(sinter_fast_alloc(vat, 32, 5, 2) == a[i]);
    CHECK(!sinter_fast_alloc(vat, 32, 5, 2));
    /* A permutation spanning both segments exercises non-contiguous
     * partial masks. Alternate single-edge and whole-node budgets. */
    for (unsigned i = 0; i < 1983; ++i)
        sinter_store(vat, a[(i*993)%1984], i%2, a[((i+1)*993)%1984]);
    sinter_drop(vat, a[0]);
    CHECK(!sinter_fast_drain_unique_pairs(vat, 0));
    size_t steps = 0;
    for (unsigned turn = 0; vat->depth; ++turn) {
        size_t budget = turn % 3 == 0 ? 1 : turn % 3 == 1 ? 2 : 192;
        size_t cost = sinter_fast_drain_unique_pairs(vat, budget);
        CHECK(cost && cost <= budget);
        steps += cost;
        CHECK(audit_pool(&arena.base) == vat->allocations - vat->frees);
        if (turn == 3) collect(vat);
    }
    CHECK(steps == 3 * 1984 && !audit_pool(&arena.base));
    sinter_fast_pool_destroy(&arena);
}

/* Park between requests in tests with no work left before the snapshot.
 * Spinning here can starve the collector under a serialized scheduler. */
static void wait_for_mark(SinterVat *v) {
    SinterPool *p = v->pool;
    pthread_mutex_lock(&p->lock);
    while (atomic_load(&p->request) == SINTER_SYNC1)
        pthread_cond_wait(&p->changed, &p->lock);
    pthread_mutex_unlock(&p->lock);
    sinter_fast_poll(v);
    CHECK(v->phase == SINTER_MARK);
}

static void barrier_test(void) {
    CHECK(sinter_fast_pool_init(&arena, code, 4, 1));
    vat = sinter_attach(&arena.base, 0);
    SinterObj *root = sinter_fast_alloc(vat, 32, 7, 1);
    SinterObj *child = sinter_fast_alloc(vat, 128, 8, 1);
    SinterObj *leaf = sinter_fast_alloc(vat, 16, 9, 0);
    SinterObj *local = sinter_fast_alloc(vat, 32, 10, 1);
    CHECK(root && child && leaf && local && sinter_promote(vat, leaf));
    CHECK(sinter_promote(vat, child) && sinter_promote(vat, root));
    sinter_store(vat, root, 0, child);
    sinter_store(vat, child, 0, leaf);
    vat->roots = &root;
    vat->root_count = 1;
    CHECK(sinter_start(&arena.base));
    sinter_fast_poll(vat);
    CHECK(vat->phase == SINTER_SYNC1);
    /* No path from the published root to child remains at Sync2. */
    CHECK(sinter_store(vat, root, 0, NULL) == child);
    for (unsigned j = 0; j < 2 * SINTER_RING; ++j)
        sinter_store(vat, root, 0, j % 2 ? NULL : root);
    wait_for_mark(vat);
    SinterObj *born = sinter_fast_alloc(vat, 32, 11, 0);
    CHECK(born && bit_at(born, sinter_base(born)->mark));
    CHECK(sinter_promote(vat, local) && bit_at(local, sinter_base(local)->mark));
    CHECK(sinter_promote(vat, born) && !sinter_promote(vat, born));
    sinter_fast_wait(vat);
    CHECK(!pthread_join(arena.base.collector, NULL));
    CHECK(audit_pool(&arena.base) == 5 && vat->head == vat->tail && vat->logged > SINTER_RING);
    CHECK(allocated(child) && allocated(leaf) && allocated(local) && allocated(born));
    collect(vat);
    CHECK(audit_pool(&arena.base) == 1 && allocated(root));
    SinterObj *owner = sinter_fast_alloc(vat, 32, 13, 1);
    sinter_store(vat, owner, 0, root);
    vat->root_count = 0;
    collect(vat);
    CHECK(allocated(root) && audit_pool(&arena.base) == 2);
    CHECK(!sinter_reset_reuse(vat, sinter_dup(owner), 12, 1));
    sinter_drop(vat, owner);
    sinter_drop(vat, owner);
    CHECK(sinter_drain(vat, 1) == 1 && allocated(owner));
    CHECK(sinter_drain(vat, 1) == 1 && !allocated(owner));
    collect(vat);
    CHECK(!audit_pool(&arena.base));
    sinter_fast_pool_destroy(&arena);
}

/* The 32-byte layout is identical across allocation policies. */
typedef struct {
    SinterObj h;
    SinterField edge[2];
    uint64_t data;
} Node;
_Static_assert(sizeof(Node) == 32 && offsetof(Node, edge) == 8, "node layout");

static inline Node *node(uint64_t data, uint16_t tag) {
    Node *n;
    if (native) {
        n = (Node *)sinter_fast_alloc(vat, sizeof *n, tag, 2);
        CHECK(n);
    } else {
        n = allocate_bytes(sizeof *n);
        CHECK(n);
        n->h = (SinterObj){1, tag, 2};
        atomic_init(&n->edge[0], NULL);
        atomic_init(&n->edge[1], NULL);
    }
    n->data = data;
    return n;
}

static inline void wire(Node *n, unsigned i, Node *to) {
    atomic_store_explicit(&n->edge[i], (SinterObj *)to, memory_order_relaxed);
}

static inline Node *edge(Node *n, unsigned i) {
    return (Node *)atomic_load_explicit(&n->edge[i], memory_order_relaxed);
}

/* Same preorder construction for every allocator. Keep the right
 * continuations on a bounded stack and the current mask in a register.
 * No poll or publication occurs until both fields have been initialized. */
static inline Node *tree_build(SinterLease *lease) {
    struct Pending { SinterField *slot; uint64_t id; } stack[64];
    SinterField root;
    SinterField *slot = &root;
    size_t depth = 0;
    uint64_t id = 1;
    uint64_t remaining = lease ? lease->free_mask : 0;
    for (;;) {
        const SinterObj proto = {1, 1, 2};
        Node *n;
        if (lease) n = (Node *)sinter_fast_pop(vat, lease, 1, proto, &remaining);
        else {
            n = allocate_bytes(sizeof *n);
            if (n) n->h = proto;
        }
        CHECK(n);
        n->data = id;
        atomic_init(slot, &n->h);
        if (2*id <= N) {
            if (2*id + 1 <= N) stack[depth++] = (struct Pending){&n->edge[1], 2*id+1};
            else atomic_init(&n->edge[1], NULL);
            id *= 2;
            slot = &n->edge[0];
        } else {
            atomic_init(&n->edge[0], NULL);
            atomic_init(&n->edge[1], NULL);
            if (!depth) break;
            struct Pending next = stack[--depth];
            slot = next.slot;
            id = next.id;
        }
    }
    if (lease) lease->free_mask = remaining;
    return (Node *)atomic_load_explicit(&root, memory_order_relaxed);
}

static uint64_t tree_check(Node *n, unsigned id) {
    if (id > N) { CHECK(!n); return 0; }
    CHECK(n && n->h.rc == 1 && n->h.tag == 1 && n->h.nfields == 2 && n->data == id);
    return id + tree_check(edge(n, 0), id * 2) + tree_check(edge(n, 1), id * 2 + 1);
}

static void tree(void) {
    begin();
    Node *root = native ? tree_build(&sinter_fast_leases(vat)[1]) : tree_build(NULL);
    if (native) sinter_fast_flush(vat);
    end();
    uint64_t build = elapsed;
    if (native) {
        CHECK(arena.base.used == (N + 991) / 992 && audit_pool(&arena.base) == N);
        for (size_t i = 0; i < arena.base.used; ++i) {
            SinterSegmentHdr *s = sinter_segment(&arena.base, i);
            CHECK(!memcmp(s->alloc, s->perceus, sizeof s->alloc));
        }
    }
    uint64_t sum = tree_check(root, 1);
    CHECK(sum == (uint64_t)N * (N + 1) / 2);
    begin();
    if (native) {
        sinter_drop(vat, &root->h);
        while (vat->depth) {
            uint64_t t = clock_ns();
            CHECK(sinter_fast_drain_unique_pairs(vat, 192) <= 192);
            samples[nsamples++] = clock_ns() - t;
        }
    } else {
        Node *stack[64] = {root};
        size_t depth = 1;
        while (depth) {
            uint64_t t = clock_ns();
            for (unsigned j = 0; j < 64 && depth; ++j) {
                Node *n = stack[--depth];
                for (unsigned k = 0; k < 2; ++k)
                    if (edge(n, k)) stack[depth++] = edge(n, k);
                free_bytes(n);
            }
            samples[nsamples++] = clock_ns() - t;
        }
    }
    end();
    CHECK(nsamples == (N + 63) / 64);
    if (native) CHECK(vat->allocations == N && vat->frees == N && !audit_pool(&arena.base));
    printf("build_ns/node=%.6f teardown_ns/node=%.6f\n", (double)build/N, (double)(elapsed-build)/N);
    report(N, sum);
}

/* A perfect black tree with red leaves. Replacing an existing key rebuilds
 * the search path without changing the black height or needing rotations. */
enum { KEYS = 16383, UPDATES = 100000 };
static uint32_t expected[KEYS];
static Node *map_build(unsigned lo, unsigned hi) {
    if (lo == hi) return NULL;
    unsigned mid = (lo + hi) / 2;
    Node *n = node((uint64_t)mid << 32, hi - lo == 1 ? 2 : 1);
    wire(n, 0, map_build(lo, mid));
    wire(n, 1, map_build(mid + 1, hi));
    return n;
}

static Node *map_update(Node *n, unsigned key, uint32_t value) {
    unsigned k = n->data >> 32;
    Node *left = edge(n, 0), *right = edge(n, 1);
    uint64_t data = n->data;
    if (key == k) data = ((uint64_t)k << 32) | value;
    else if (key < k) left = map_update(left, key, value);
    else right = map_update(right, key, value);
    Node *out;
    if (reuse) {
        out = (Node *)sinter_reset_reuse(vat, &n->h, n->h.tag, 2);
        CHECK(out);
        out->data = data;
    } else {
        out = node(data, n->h.tag);
        if (native) sinter_fast_release(vat, &n->h);
        else free_bytes(n);
    }
    wire(out, 0, left);
    wire(out, 1, right);
    return out;
}

static uint64_t map_check(Node *n, unsigned lo, unsigned hi) {
    if (lo == hi) { CHECK(!n); return 0; }
    unsigned mid = (lo + hi) / 2;
    CHECK(n && n->h.rc == 1 && n->h.nfields == 2 && n->h.tag == (hi - lo == 1 ? 2 : 1));
    if (native) CHECK(allocated(&n->h) && bit_at(&n->h, sinter_base(n)->perceus));
    CHECK(n->data == (((uint64_t)mid << 32) | expected[mid]));
    uint64_t result = expected[mid] + map_check(edge(n, 0), lo, mid)
                                    + map_check(edge(n, 1), mid + 1, hi);
    if (!native) free_bytes(n);
    return result;
}

static void map_bench(void) {
    Node *root = map_build(0, KEYS);
    if (native) sinter_fast_flush(vat);
    SinterSegmentHdr before[32];
    if (reuse) {
        CHECK(arena.base.used == 32);
        for (unsigned i = 0; i < 32; ++i) before[i] = *sinter_segment(&arena.base, i);
    }
    begin();
    for (unsigned i = 0; i < UPDATES; i += 100) {
        uint64_t t = clock_ns();
        for (unsigned j = i; j < i + 100; ++j) {
            unsigned k = (j * 8191u) % KEYS;
            root = map_update(root, k, j + 1);
        }
        samples[nsamples++] = clock_ns() - t;
    }
    if (native) sinter_fast_flush(vat);
    end();
    for (unsigned i = 0; i < UPDATES; ++i) expected[(i * 8191u) % KEYS] = i + 1;
    uint64_t sum = map_check(root, 0, KEYS);
    CHECK(sum == UINT64_C(1504106847));
    if (native) {
        CHECK(audit_pool(&arena.base) == KEYS);
        printf("map_alloc=%" PRIu64 " map_free=%" PRIu64 " reused=%" PRIu64 "\n",
               vat->allocations - KEYS, vat->frees, vat->reuses);
        if (reuse) {
            CHECK(vat->allocations == KEYS && !vat->frees && vat->reuses == 1300083);
            for (unsigned i = 0; i < 32; ++i)
                CHECK(!memcmp(&before[i], sinter_segment(&arena.base, i), sizeof before[i]));
        } else CHECK(vat->allocations == KEYS + 1300083 && vat->frees == 1300083);
    }
    report(UPDATES, sum);
}

/* Eight equal columns span distinct segments. 0 -> {1,2} -> 3 -> 0
 * is live, 4 -> 5 -> 6 -> 4 is unreachable, 7 stays locally owned. */
static Node **objects;
static SinterObj **roots;
static Node **todo;
static unsigned char *seen;

static void fill_cycles(bool first) {
    for (unsigned col = 0; col < 8; ++col) {
        if (!first && (col < 4 || col == 7)) continue;
        for (unsigned j = 0; j < GROUPS; ++j) {
            unsigned i = col * GROUPS + j;
            Node *n = objects[i] = node(i, 3);
            if (col != 7) {
                if (native) CHECK(sinter_promote(vat, &n->h));
                else n->h.rc = 0;
            }
        }
    }
    if (native) sinter_fast_flush(vat);
    for (unsigned j = 0; j < GROUPS; ++j) {
        Node **row = objects + j;
        if (first) {
            roots[j] = &row[0]->h;
            wire(row[0], 0, row[GROUPS]);
            wire(row[0], 1, row[2 * GROUPS]);
            wire(row[GROUPS], 0, row[3 * GROUPS]);
            wire(row[2 * GROUPS], 0, row[3 * GROUPS]);
            wire(row[3 * GROUPS], 0, row[0]);
        }
        for (unsigned c = 4; c <= 6; ++c)
            wire(row[c * GROUPS], 0, row[(c == 6 ? 4 : c + 1) * GROUPS]);
    }
}

/* malloc has no tracer. Trace the same roots and edges, then free white
 * shared nodes. Use a dense ID table for this reference collector. */
static void reference_collect(void) {
    memset(seen, 0, N);
    size_t pending = 0;
    for (unsigned i = 0; i < GROUPS; ++i) todo[pending++] = (Node *)roots[i];
    while (pending) {
        Node *n = todo[--pending];
        if (seen[n->data]) continue;
        seen[n->data] = 1;
        for (unsigned i = 0; i < n->h.nfields; ++i) {
            Node *child = edge(n, i);
            if (child) todo[pending++] = child;
        }
    }
    for (unsigned i = 0; i < N; ++i) {
        if (!seen[i] && !objects[i]->h.rc) {
            free_bytes(objects[i]);
            objects[i] = NULL;
        }
    }
}

static void verify_cycles(void) {
    if (native) CHECK(audit_pool(&arena.base) == 5 * GROUPS);
    for (unsigned i = 0; i < N; ++i) {
        unsigned col = i / GROUPS;
        bool live = col < 4 || col == 7;
        Node *n = objects[i];
        CHECK((native ? allocated(&n->h) : n != NULL) == live);
        if (!live) continue;
        CHECK(n->data == i && n->h.rc == (col == 7) && n->h.tag == 3 && n->h.nfields == 2);
        if (native) CHECK(bit_at(&n->h, sinter_base(n)->perceus) == (col == 7));
        unsigned j = i % GROUPS;
        CHECK(edge(n, 0) == (col == 7 ? NULL : objects[j + GROUPS * (col == 0 ? 1 : col == 3 ? 0 : 3)]));
        CHECK(edge(n, 1) == (col == 0 ? objects[j + GROUPS * 2] : NULL));
    }
}

static void cycle_bench(void) {
    objects = calloc(N, sizeof *objects);
    roots = calloc(GROUPS, sizeof *roots);
    CHECK(objects && roots);
    if (native) {
        vat->roots = roots;
        vat->root_count = GROUPS;
    } else {
        todo = calloc(N, sizeof *todo);
        seen = calloc(N, 1);
        CHECK(todo && seen);
    }
    for (unsigned round = 0; round < TRIALS; ++round) {
        fill_cycles(!round);
        if (native) CHECK(arena.base.used == (N+991)/992 && audit_pool(&arena.base) == N);
        uint64_t pause = 0;
        begin();
        if (native) {
            CHECK(sinter_start(&arena.base));
            do {
                uint64_t t = clock_ns();
                sinter_fast_poll(vat);
                uint64_t dt = clock_ns() - t;
                if (dt > pause) pause = dt;
                if (vat->phase) {
                    pthread_mutex_lock(&arena.base.lock);
                    while (atomic_load(&arena.base.request) == vat->phase)
                        pthread_cond_wait(&arena.base.changed, &arena.base.lock);
                    pthread_mutex_unlock(&arena.base.lock);
                }
            } while (vat->phase);
            CHECK(!pthread_join(arena.base.collector, NULL));
        } else {
            reference_collect();
            pause = clock_ns() - start_ns;
        }
        end();
        samples[nsamples++] = pause;
        verify_cycles();
    }
    printf("live_diamond=%u preserved_local=%u reclaimed=%u segments=%zu trials=%d\n",
           4*GROUPS, GROUPS, 3*GROUPS, arena.base.used, TRIALS);
    report((uint64_t)TRIALS * N, 5*GROUPS);
    if (!native) for (unsigned i = 0; i < N; ++i) if (objects[i]) free_bytes(objects[i]);
    free(todo);
    free(seen);
    free(roots);
    free(objects);
}

/* Isolate the native sweep. Restore the same fully allocated graph before
 * each trial and set the exact trace oracle outside the measured interval. */
static void sweep_bench(void) {
    objects = calloc(N, sizeof *objects);
    roots = calloc(GROUPS, sizeof *roots);
    CHECK(objects && roots);
    fill_cycles(true);
    CHECK(arena.base.used == (N+991)/992 && audit_pool(&arena.base) == N);
    for (unsigned t = 0; t < TRIALS; ++t) {
        for (size_t i = 0; i < arena.base.used; ++i) {
            SinterSegmentHdr *s = sinter_segment(&arena.base, i);
            s->fullSummary = 0;
            for (unsigned w = 0; w < 32; ++w) {
                size_t off = i * 992;
                uint64_t reserved = sinter_reserved(992, w);
                s->alloc[w] = reserved | ~sinter_reserved(N - off, w);
                s->mark[w] = ~sinter_reserved(off < 4*GROUPS ? 4*GROUPS-off : 0, w);
                s->fullSummary |= (uint64_t)(s->alloc[w] == UINT64_MAX) << w;
            }
        }
        begin();
        for (size_t i = 0; i < arena.base.used; ++i) {
            SinterView view = sinter_view(sinter_segment(&arena.base, i));
            sinter_fast_sweep(&view);
        }
        samples[nsamples++] = clock_ns() - start_ns;
        end();
        verify_cycles();
    }
    printf("segments=%zu trials=%d ns/segment=%.6f\n", arena.base.used, TRIALS,
           (double)elapsed / (TRIALS * arena.base.used));
    report((uint64_t)TRIALS * N, 5*GROUPS);
    free(roots);
    free(objects);
}

enum { LEVELS = 16, BATCH = 1000, PER_THREAD = READS / THREADS / BATCH };
typedef struct {
    SinterObj h;
    SinterField edge[2];
    _Atomic uint32_t refs;
    uint32_t id;
} Dag;
typedef struct {
    unsigned id;
    Dag *root;
    uint64_t sum;
    uint64_t latency[PER_THREAD];
} Reader;

/* Spread workers over the CPUs granted to this process. */
static void pin_reader(unsigned id) {
#ifdef __linux__
    cpu_set_t available, one;
    CHECK(!sched_getaffinity(0, sizeof available, &available));
    unsigned pick = id % CPU_COUNT(&available);
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (!CPU_ISSET(i, &available) || pick--) continue;
        CPU_ZERO(&one);
        CPU_SET(i, &one);
        CHECK(!pthread_setaffinity_np(pthread_self(), sizeof one, &one));
        break;
    }
#else
    (void)id;
#endif
}

static pthread_mutex_t gate = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t ready = PTHREAD_COND_INITIALIZER;
static unsigned waiting;

static void *read_dag(void *arg) {
    Reader *r = arg;
    pin_reader(r->id);
    pthread_mutex_lock(&gate);
    if (++waiting == THREADS) pthread_cond_broadcast(&ready);
    while (waiting < THREADS) pthread_cond_wait(&ready, &gate);
    pthread_mutex_unlock(&gate);
    uint64_t sum = 0;
    uint32_t state = r->id + 1;
    Dag *d = r->root;
    for (unsigned t = 0; t < PER_THREAD; ++t) {
        uint64_t start = clock_ns();
        for (unsigned i = 0; i < BATCH; ++i) {
            if (native) d = (Dag *)sinter_dup(&d->h);
            else {
                uint32_t old = atomic_fetch_add_explicit(&d->refs, 1, memory_order_relaxed);
                CHECK(old >= 1 && old <= THREADS);
            }
            state = state * 1664525u + 1013904223u;
            Dag *child = (Dag *)atomic_load_explicit(&d->edge[state >> 31], memory_order_acquire);
            sum += d->id;
            if (native) sinter_drop(NULL, &d->h);
            else CHECK(atomic_fetch_sub_explicit(&d->refs, 1, memory_order_acq_rel) >= 2);
            d = child ? child : r->root;
        }
        r->latency[t] = clock_ns() - start;
    }
    r->sum = sum;
    return NULL;
}

static void dag_bench(void) {
    Dag *d[2*LEVELS];
    for (unsigned i = 0; i < 2*LEVELS; ++i) {
        if (native) {
            d[i] = (Dag *)sinter_fast_alloc(vat, sizeof(Dag), 4, 2);
            CHECK(d[i] && sinter_promote(vat, &d[i]->h));
        } else {
            d[i] = malloc(sizeof(Dag));
            CHECK(d[i]);
            d[i]->h = (SinterObj){0, 4, 2};
            for (unsigned j = 0; j < 2; ++j) atomic_init(&d[i]->edge[j], NULL);
        }
        d[i]->id = i + 1;
        atomic_init(&d[i]->refs, 1);
    }
    for (unsigned i = 0; i < 2*(LEVELS-1); ++i)
        for (unsigned j = 0; j < 2; ++j)
            atomic_store(&d[i]->edge[j], &d[(i & ~1u) + 2 + j]->h);
    if (native) sinter_fast_flush(vat);
    pthread_t readers[THREADS];
    Reader args[THREADS];
    uint64_t sum = 0;
    begin();
    for (unsigned i = 0; i < THREADS; ++i) {
        args[i].root = d[i % 2];
        args[i].id = i;
        CHECK(!pthread_create(&readers[i], NULL, read_dag, &args[i]));
    }
    for (unsigned i = 0; i < THREADS; ++i) CHECK(!pthread_join(readers[i], NULL));
    end();
    for (unsigned i = 0; i < THREADS; ++i) {
        sum += args[i].sum;
        memcpy(samples + nsamples, args[i].latency, sizeof args[i].latency);
        nsamples += PER_THREAD;
    }
    for (unsigned i = 0; i < 2*LEVELS; ++i) {
        CHECK(atomic_load(&d[i]->refs) == 1 && !d[i]->h.rc && d[i]->id == i + 1);
        if (!native) free(d[i]);
    }
    uint64_t oracle = 0;
    for (unsigned i = 0; i < THREADS; ++i) {
        uint32_t state = i + 1;
        for (unsigned j = 0; j < READS / THREADS; ++j) {
            oracle += (j % LEVELS) * 2 + 1 + (j % LEVELS ? state >> 31 : i % 2);
            state = state * 1664525u + 1013904223u;
        }
    }
    CHECK(sum == oracle);
    report(READS, sum);
}

static void *mutate(void *arg) {
    SinterVat *v = arg;
    CHECK(sinter_attach(&arena.base, (size_t)(v-arena.base.vats)) == v);
    sinter_fast_poll(v);
    CHECK(v->phase == SINTER_SYNC1);
    SinterObj *local = v->roots[1];
    SinterObj *discard = v->roots[2];
    uint64_t before = v->logged;
    CHECK(sinter_reset_reuse(v, local, 5, 1) && v->logged == before + 1);
    atomic_store(sinter_fields(local), NULL);
    sinter_drop(v, discard);
    CHECK(sinter_drain(v, 2) == 2 && v->logged == before + 2);
    v->root_count = 1;
    wait_for_mark(v);
    SinterObj *o = sinter_fast_alloc(v, 64, 6, 1);
    CHECK(o);
    atomic_store(sinter_fields(o), v->roots[0]);
    before = v->logged;
    CHECK(sinter_promote(v, o) && v->logged >= before + 2);
    for (unsigned i = 0; i < 2048; ++i)
        sinter_store(v, v->roots[0], 0, i % 2 ? o : NULL);
    sinter_fast_wait(v);
    return NULL;
}

/* Two active mutators across two sizes. The only references to the last
 * two shared cells are detached during Sync1, before root publication. */
static void parallel_test(void) {
    CHECK(sinter_fast_pool_init(&arena, code, 6, 2));
    SinterObj *local[2][5];
    for (unsigned i = 0; i < 2; ++i) {
        SinterVat *v = sinter_attach(&arena.base, i);
        v->roots = local[i];
        v->root_count = 3;
        for (unsigned j = 0; j < 5; ++j) {
            local[i][j] = sinter_fast_alloc(v, 32, 1, 1);
            CHECK(local[i][j]);
            if (j == 0 || j > 2) CHECK(sinter_promote(v, local[i][j]));
        }
        sinter_store(v, local[i][1], 0, local[i][3]);
        sinter_store(v, local[i][2], 0, local[i][4]);
    }
    pthread_t a, b;
    CHECK(sinter_start(&arena.base));
    CHECK(!pthread_create(&a, NULL, mutate, arena.base.vats));
    CHECK(!pthread_create(&b, NULL, mutate, arena.base.vats+1));
    CHECK(!pthread_join(a, NULL) && !pthread_join(b, NULL) && !pthread_join(arena.base.collector, NULL));
    CHECK(audit_pool(&arena.base) == 10);
    for (unsigned i = 0; i < 2; ++i) {
        CHECK(!allocated(local[i][2]) && allocated(local[i][3]) && allocated(local[i][4]));
        CHECK(allocated(sinter_read(local[i][0], 0)));
    }
    sinter_fast_pool_destroy(&arena);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s LIB check|WORKLOAD [POLICY [MIMALLOC_LIB]]\n", argv[0]);
        return 2;
    }
    work = argv[2];
    mode = argc >= 4 ? argv[3] : "incin";
    reuse = !strcmp(mode, "incin");
    native = reuse || !strcmp(mode, "fresh");
    if (native && !sinter_fast_load(&code, argv[1])) {
        fprintf(stderr, "cannot load native procedures: %s\n", dlerror());
        return 1;
    }
    if (!strcmp(work, "check") && native) {
        differential();
        geometry();
        lease_edges();
        barrier_test();
        for (unsigned i = 0; i < 32; ++i) parallel_test();
        puts("PASS 24576 differential states, lease prefixes, geometry, exhaustion, SATB, shared transfer, bounded drops, two-mutator stress");
        dlclose(code.image);
        return 0;
    }
    if (!strcmp(mode, "mi")) {
        CHECK(argc == 5);
        void *mi = dlopen(argv[4], RTLD_NOW | RTLD_LOCAL);
        if (!mi) { fprintf(stderr, "%s\n", dlerror()); return 1; }
        allocate_bytes = (void *(*)(size_t))dlsym(mi, "mi_malloc");
        free_bytes = (void (*)(void *))dlsym(mi, "mi_free");
        CHECK(allocate_bytes && free_bytes);
    } else if (!native && strcmp(mode, "malloc") && strcmp(mode, "atomic")) return 2;
    if ((!strcmp(work, "dag") && !reuse && strcmp(mode, "atomic")) ||
        (!strcmp(mode, "atomic") && strcmp(work, "dag")) ||
        (!strcmp(mode, "fresh") && strcmp(work, "map"))) return 2;
#ifndef __APPLE__
    struct perf_event_attr attr = {.type = PERF_TYPE_HARDWARE, .size = sizeof attr,
        .config = PERF_COUNT_HW_CPU_CYCLES, .inherit = 1, .exclude_kernel = 1, .exclude_hv = 1};
    counter = (int)syscall(SYS_perf_event_open, &attr, 0, -1, -1, 0);
    if (counter < 0) perror("PMU unavailable, cycles missing");
#endif
    if (native) {
        size_t capacity = !strcmp(work, "map") ? 40 : !strcmp(work, "dag") ? 1 : (N+991)/992;
        CHECK(sinter_fast_pool_init(&arena, code, capacity, 1));
        vat = sinter_attach(&arena.base, 0);
    }
    if (!strcmp(work, "tree")) tree();
    else if (!strcmp(work, "map")) map_bench();
    else if (!strcmp(work, "cycles")) cycle_bench();
    else if (!strcmp(work, "sweep") && native) sweep_bench();
    else if (!strcmp(work, "dag")) dag_bench();
    else return 2;
    if (native) {
        sinter_fast_pool_destroy(&arena);
        dlclose(code.image);
    }
    return 0;
}
