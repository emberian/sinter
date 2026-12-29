/* SPDX-License-Identifier: AGPL-3.0-only */
/* Per-vat word leases over the segmented collector. Use the fast pool,
 * allocation, poll and wait entry points together. The base collector's
 * ownership, publication and fixed-participant rules still apply. */
#ifndef SINTER_INCINERATOR_FAST_H
#define SINTER_INCINERATOR_FAST_H

#include "sinter_incinerator.h"
#if defined(__linux__)
#include <sys/mman.h>
#endif

typedef struct {
    uint64_t free_mask;
    unsigned char *payload;
    SinterSegmentHdr *segment;
    unsigned word;
} SinterLease;

typedef struct {
    void *image;
    SinterSweep vector;
} SinterFastCode;

typedef struct {
    SinterPool base;
    SinterSweep vector;
    SinterLease (*leases)[SINTER_CLASSES];
} SinterFastPool;

static inline bool sinter_fast_load(SinterFastCode *k, const char *path) {
    void *image = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!image) return false;
    SinterSweep fn = (SinterSweep)dlsym(image, "sinter_incin_sweep_v128");
    if (!fn) {
        dlclose(image);
        return false;
    }
    *k = (SinterFastCode){image, fn};
    return true;
}

/* The export writes allocation and mark vectors. Finish the summary
 * here, while the 32 resulting words are still hot. */
static inline uint64_t sinter_fast_sweep(SinterView *view) {
    SinterSegmentHdr *s = view->base;
    SinterFastPool *p = (SinterFastPool *)s->owner->pool;
    p->vector(view);
    uint64_t summary = 0;
    for (unsigned w = 0; w < 32; ++w)
        summary |= (uint64_t)(s->alloc[w] == UINT64_MAX) << w;
    return s->fullSummary = summary;
}

static inline SinterLease *sinter_fast_leases(SinterVat *v) {
    SinterFastPool *p = (SinterFastPool *)v->pool;
    return p->leases[v - p->base.vats];
}

static inline void sinter_fast_clear_maps(SinterSegmentHdr *s, unsigned w, uint64_t mask) {
    s->alloc[w] &= ~mask;
    s->perceus[w] &= ~mask;
    s->mark[w] &= ~mask;
    s->fullSummary &= ~(UINT64_C(1) << w);
}

/* This transition is shared by returning a partial lease and dropping
 * objects. A segment goes back on its class list exactly once. */
static inline void sinter_fast_clear(SinterVat *v, SinterSegmentHdr *s,
                                     unsigned w, uint64_t mask) {
    if (s->fullSummary == UINT32_MAX) {
        unsigned c = (unsigned)s->slot_shift - 4;
        s->next = v->active[c];
        v->active[c] = s;
    }
    sinter_fast_clear_maps(s, w, mask);
}

static inline void sinter_fast_flush_class(SinterVat *v, SinterLease *l) {
    if (l->free_mask) {
        v->allocations -= (unsigned)__builtin_popcountll(l->free_mask);
        sinter_fast_clear(v, l->segment, l->word, l->free_mask);
        l->free_mask = 0;
    }
}

static inline void sinter_fast_flush(SinterVat *v) {
    SinterLease *leases = sinter_fast_leases(v);
    for (unsigned c = 0; c < SINTER_CLASSES; ++c)
        sinter_fast_flush_class(v, &leases[c]);
}

static inline void sinter_fast_poll(SinterVat *v) {
    if (atomic_load_explicit(&v->pool->request, memory_order_acquire) == v->phase) return;
    sinter_fast_flush(v);
    sinter_poll(v);
}

static inline void sinter_fast_wait(SinterVat *v) {
    sinter_fast_flush(v);
    sinter_wait(v);
}

/* The allocator never switches segments with a nonempty lease. In
 * particular a release can prepend another segment without invalidating
 * the current word. The next claim selects a whole non-full word. */
static inline bool sinter_fast_claim(SinterVat *v, SinterLease *l, unsigned c) {
    assert(!l->free_mask);
    SinterSegmentHdr *s = v->active[c];
    if (!s && !(s = sinter_refill(v, c))) return false;
    assert(s->owner == v && s->slot_shift == c + 4 && s->fullSummary < UINT32_MAX);
    unsigned w = (unsigned)__builtin_ctzll(~s->fullSummary);
    uint64_t available = ~s->alloc[w];
    assert(available);
    s->alloc[w] = UINT64_MAX;
    s->perceus[w] |= available;
    if (v->phase >= SINTER_SYNC2) s->mark[w] |= available;
    s->fullSummary |= UINT64_C(1) << w;
    s->cursor = ((w + 1) & 31u) * 64;
    if (s->fullSummary == UINT32_MAX) {
        v->active[c] = s->next;
        s->next = NULL;
    }
    /* Counters include reservations until the next flush. */
    v->allocations += (unsigned)__builtin_popcountll(available);
    *l = (SinterLease){available, (unsigned char *)sinter_at(s, 64 * w), s, w};
    return true;
}

/* Low-level constructor for a statically known class and a fitting
 * prototype with rc=1. Pass the class lease and its free_mask, or carry
 * that mask in a register across a private construction sequence. In the
 * latter case write the remainder back before any other use of the vat.
 * Initialize pointer fields before polling, publication or promotion. */
static inline SinterObj *sinter_fast_pop(SinterVat *v, SinterLease *l, unsigned c,
                                         SinterObj prototype, uint64_t *remaining) {
    uint64_t m = *remaining;
    if (!m) {
        l->free_mask = 0;
        if (!sinter_fast_claim(v, l, c)) return NULL;
        m = l->free_mask;
    }
    unsigned bit = (unsigned)__builtin_ctzll(m);
    *remaining = m & (m - 1);
    SinterObj *o = (SinterObj *)(l->payload + ((size_t)bit << (c + 4)));
    *o = prototype;
    return o;
}

static inline SinterObj *sinter_fast_take(SinterVat *v, SinterLease *l,
                                          unsigned c, SinterObj prototype) {
    return sinter_fast_pop(v, l, c, prototype, &l->free_mask);
}

static inline SinterObj *sinter_fast_alloc(SinterVat *v, size_t bytes,
                                           uint16_t tag, uint16_t nf) {
    unsigned c = sinter_class(bytes);
    if (c >= SINTER_CLASSES || bytes < sizeof(SinterObj) + nf * sizeof(SinterField)) return NULL;
    SinterObj *o = sinter_fast_take(v, &sinter_fast_leases(v)[c], c, (SinterObj){1, tag, nf});
    if (o) for (unsigned i = 0; i < nf; ++i) atomic_init(&sinter_fields(o)[i], NULL);
    return o;
}

static inline void sinter_fast_release(SinterVat *v, SinterObj *o) {
    SinterSegmentHdr *s = sinter_base(o);
    assert(s->owner == v && o->rc == 1);
    sinter_log_fields(v, o);
    size_t i = sinter_slot(s, o);
    sinter_fast_clear(v, s, (unsigned)(i / 64), UINT64_C(1) << (i % 64));
    ++v->frees;
}

/* The base drain reactivates a full segment itself before calling this
 * hook. Keep its general edge-at-a-time path for arbitrary constructors. */
static inline uint64_t sinter_fast_release_hook(SinterView *view, uint64_t ptr) {
    SinterSegmentHdr *s = view->base;
    size_t i = sinter_slot(s, (SinterObj *)(uintptr_t)ptr);
    unsigned w = (unsigned)(i / 64);
    sinter_fast_clear_maps(s, w, UINT64_C(1) << (i % 64));
    return i;
}

static inline uint64_t sinter_fast_promote_hook(SinterView *view, uint64_t ptr) {
    SinterSegmentHdr *s = view->base;
    SinterObj *o = (SinterObj *)(uintptr_t)ptr;
    size_t i = sinter_slot(s, o);
    uint64_t bit = UINT64_C(1) << (i % 64);
    s->perceus[i / 64] &= ~bit;
    if (s->phase) s->mark[i / 64] |= bit;
    o->rc = 0;
    return i;
}

/* Subtract the payload displacement before aligning to a group of
 * 64 objects. A group never straddles a segment boundary. */
static inline void sinter_fast_clear_pairs(SinterVat *v, uintptr_t group, uint64_t mask) {
    SinterSegmentHdr *s = sinter_base((void *)group);
    assert(s->owner == v && s->slot_shift == 5);
    sinter_fast_clear(v, s, (unsigned)((group >> 11) & 15), mask);
}

/* Specialized drop for a forest of unique, local, 32-byte binary nodes
 * only. The entire pending stack and all descendants must have that type
 * and rc=1. Use sinter_drain for mixed or aliased graphs. Each complete
 * step costs two edges and one shell. Commit partial words before yielding
 * and use the general barrier path during tracing. */
static inline size_t sinter_fast_drain_unique_pairs(SinterVat *v, size_t budget) {
    if (v->phase || budget < 3) return sinter_drain(v, budget);
    SinterObj **stack = v->drops;
    size_t depth = v->depth, spent = 0;
    uint64_t mask = 0;
    uintptr_t group = 0;
    while (depth && budget - spent >= 3) {
        SinterObj *o = stack[depth - 1];
        if (o->nfields != 2) break;
        assert(o->rc == 1);
        --depth;
        SinterObj *left = atomic_load_explicit(sinter_fields(o), memory_order_relaxed);
        SinterObj *right = atomic_load_explicit(sinter_fields(o) + 1, memory_order_relaxed);
        uintptr_t offset = (uintptr_t)o - 1024;
        uintptr_t key = offset & ~(uintptr_t)2047;
        if (key != group) {
            if (mask) sinter_fast_clear_pairs(v, group, mask);
            group = key;
            mask = 0;
        }
        mask |= UINT64_C(1) << ((offset >> 5) & 63);
        if (right) stack[depth++] = right;
        if (left) stack[depth++] = left;
        spent += 3;
    }
    if (mask) sinter_fast_clear_pairs(v, group, mask);
    v->depth = depth;
    v->frees += spent / 3;
    if (depth && spent < budget) spent += sinter_drain(v, budget - spent);
    return spent;
}

static inline bool sinter_fast_pool_init(SinterFastPool *p, SinterFastCode k,
                                         size_t segments, size_t vats) {
    SinterCode hooks = {.image = k.image, .release = sinter_fast_release_hook,
                        .promote = sinter_fast_promote_hook, .sweep = sinter_fast_sweep};
    if (!k.vector || !sinter_pool_init(&p->base, hooks, segments, vats)) return false;
    p->vector = k.vector;
    p->leases = calloc(vats, sizeof *p->leases);
    if (!p->leases) {
        sinter_pool_destroy(&p->base);
        return false;
    }
#if defined(MADV_HUGEPAGE)
    /* Hint only. First touch, including page faults, stays with the owner. */
    (void)madvise(p->base.memory, segments * SINTER_SEG, MADV_HUGEPAGE);
#endif
    return true;
}

static inline void sinter_fast_pool_destroy(SinterFastPool *p) {
    free(p->leases);
    sinter_pool_destroy(&p->base);
}

#endif
