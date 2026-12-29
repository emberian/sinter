/* SPDX-License-Identifier: AGPL-3.0-only
 * Single-header C11 host for the four Mach procedures. Use on little-endian
 * 64-bit POSIX with _POSIX_C_SOURCE >= 200809L. Each attached thread owns
 * one vat and its segments. Keep the participant set fixed until join.
 *
 * Slots start with SinterObj, then nfields atomic pointer words, then raw
 * scalar bytes. A local edge owns a count. Shared graphs contain only shared
 * pointers. Promote an empty shell before wiring a cycle. Publish with
 * sinter_store, supplying every external shared root at the snapshot poll.
 * All pointers belong to the same pool. No resurrection from weak pointers.
 */
#ifndef SINTER_INCINERATOR_H
#define SINTER_INCINERATOR_H

#include <assert.h>
#include <dlfcn.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

enum { SINTER_SEG = 32768, SINTER_CLASSES = 6, SINTER_RING = 256 };
enum { SINTER_IDLE, SINTER_SYNC1, SINTER_SYNC2, SINTER_MARK, SINTER_CLOSE, SINTER_SWEEP };

typedef struct { uint32_t rc; uint16_t tag, nfields; } SinterObj;
typedef _Atomic(SinterObj *) SinterField;
typedef struct SinterVat SinterVat;
typedef struct SinterSegmentHdr {
    uint64_t alloc[32], perceus[32], mark[32];
    uint64_t fullSummary, cursor, slot_shift, phase, prototype, payload_off;
    struct SinterSegmentHdr *next;
    SinterVat *owner;
    uint64_t padding[24];
} SinterSegmentHdr;
typedef struct { SinterSegmentHdr *base; uint64_t mask, len, pad; } SinterView;
_Static_assert(sizeof(SinterObj) == 8 && sizeof(SinterField) == 8 &&
               sizeof(SinterView) == 32 && sizeof(SinterSegmentHdr) == 1024 &&
               offsetof(SinterSegmentHdr, fullSummary) == 768 &&
               offsetof(SinterSegmentHdr, payload_off) == 808, "Mach ABI");

typedef uint64_t (*SinterUnary)(SinterView *, uint64_t);
typedef uint64_t (*SinterSweep)(SinterView *);
typedef struct {
    void *image;
    SinterUnary alloc, release, promote;
    SinterSweep sweep;
} SinterCode;

static inline bool sinter_load(SinterCode *k, const char *path) {
    void *image = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!image) return false;
    *k = (SinterCode){image,
        (SinterUnary)dlsym(image, "sinter_incin_alloc_fast"),
        (SinterUnary)dlsym(image, "sinter_incin_free_perceus"),
        (SinterUnary)dlsym(image, "sinter_incin_promote_shared"),
        (SinterSweep)dlsym(image, "sinter_incin_sweep_segment2048")};
    if (k->alloc && k->release && k->promote && k->sweep) return true;
    dlclose(image);
    *k = (SinterCode){0};
    return false;
}

typedef struct {
    SinterCode code;
    unsigned char *memory;
    size_t limit, used, participants, ack;
    SinterVat *vats;
    pthread_mutex_t lock, trace;
    pthread_cond_t changed;
    pthread_t collector;
    atomic_uint request;
    /* The collector colors here while mutators set black allocation bits
       in segment headers. Only the final handshake merges the two maps. */
    uint64_t (*seen)[32];
    SinterObj **todo;
    size_t pending;
} SinterPool;

struct SinterVat {
    SinterPool *pool;
    SinterSegmentHdr *active[SINTER_CLASSES];
    unsigned phase;
    SinterObj **roots;
    size_t root_count;
    SinterObj **drops;
    size_t depth;
    SinterObj *satb[SINTER_RING];
    size_t head, tail;
    uint64_t allocations, frees, promotions, reuses, logged;
};

static _Thread_local SinterVat *sinter_current;

static inline SinterVat *sinter_attach(SinterPool *p, size_t id) {
    assert(id < p->participants);
    return sinter_current = &p->vats[id];
}

static inline SinterSegmentHdr *sinter_base(const void *obj) {
    return (SinterSegmentHdr *)((uintptr_t)obj & ~(uintptr_t)(SINTER_SEG - 1));
}

static inline SinterView sinter_view(SinterSegmentHdr *s) {
    return (SinterView){s, SINTER_SEG - 1, SINTER_SEG, 0};
}

static inline unsigned sinter_class(size_t bytes) {
    return bytes <= 16 ? 0 : bytes <= 32 ? 1 : bytes <= 64 ? 2 :
           bytes <= 128 ? 3 : bytes <= 256 ? 4 : bytes <= 512 ? 5 : SINTER_CLASSES;
}

static inline size_t sinter_capacity(const SinterSegmentHdr *s) {
    size_t n = (SINTER_SEG - s->payload_off) >> s->slot_shift;
    return n;
}

static inline size_t sinter_slot(const SinterSegmentHdr *s, const SinterObj *obj) {
    return ((uintptr_t)obj - (uintptr_t)s - s->payload_off) >> s->slot_shift;
}

static inline SinterObj *sinter_at(SinterSegmentHdr *s, size_t i) {
    return (SinterObj *)((unsigned char *)s + s->payload_off + (i << s->slot_shift));
}

static inline SinterSegmentHdr *sinter_segment(const SinterPool *p, size_t i) {
    return (SinterSegmentHdr *)(p->memory + i * SINTER_SEG);
}

static inline SinterField *sinter_fields(SinterObj *o) {
    return (SinterField *)((unsigned char *)o + sizeof *o);
}

static inline SinterObj *sinter_read(SinterObj *o, unsigned i) {
    if (!o || i >= o->nfields) return NULL;
    return atomic_load_explicit(&sinter_fields(o)[i], memory_order_acquire);
}

static inline bool sinter_pool_init(SinterPool *p, SinterCode k, size_t segments, size_t vats) {
    if (!vats || !segments || segments > (SIZE_MAX - 16) / SINTER_SEG) return false;
    *p = (SinterPool){.code = k, .limit = segments, .participants = vats};
    atomic_init(&p->request, SINTER_IDLE);
    void *buf = NULL;
    if (posix_memalign(&buf, SINTER_SEG, segments * SINTER_SEG + 16)) return false;
    p->memory = buf;
    p->vats = calloc(vats, sizeof *p->vats);
    p->seen = calloc(segments, sizeof *p->seen);
    p->todo = calloc(segments * 1984, sizeof *p->todo);
    if (!p->vats || !p->seen || !p->todo) goto fail;
    for (size_t i = 0; i < vats; ++i) {
        p->vats[i].pool = p;
        /* Only final references enter this stack, at most one per slot. */
        p->vats[i].drops = calloc(segments * 1984, sizeof(SinterObj *));
        if (!p->vats[i].drops) goto fail;
    }
    if (pthread_mutex_init(&p->lock, NULL)) goto fail;
    if (pthread_mutex_init(&p->trace, NULL)) {
        pthread_mutex_destroy(&p->lock);
        goto fail;
    }
    if (pthread_cond_init(&p->changed, NULL)) {
        pthread_mutex_destroy(&p->trace);
        pthread_mutex_destroy(&p->lock);
        goto fail;
    }
    return true;
fail:
    if (p->vats) for (size_t i = 0; i < vats; ++i) free(p->vats[i].drops);
    free(p->vats);
    free(p->seen);
    free(p->todo);
    free(buf);
    return false;
}

static inline void sinter_pool_destroy(SinterPool *p) {
    assert(atomic_load(&p->request) == SINTER_IDLE);
    pthread_cond_destroy(&p->changed);
    pthread_mutex_destroy(&p->trace);
    pthread_mutex_destroy(&p->lock);
    for (size_t i = 0; i < p->participants; ++i) {
        if (sinter_current == &p->vats[i]) sinter_current = NULL;
        free(p->vats[i].drops);
    }
    free(p->vats);
    free(p->seen);
    free(p->todo);
    free(p->memory);
}

static inline uint64_t sinter_reserved(size_t n, unsigned w) {
    if (n >= 64 * (w + 1)) return 0;
    if (n <= 64 * w) return UINT64_MAX;
    return UINT64_MAX << (n - 64 * w);
}

static inline SinterSegmentHdr *sinter_refill(SinterVat *v, unsigned c) {
    SinterPool *p = v->pool;
    pthread_mutex_lock(&p->lock);
    SinterSegmentHdr *s = p->used < p->limit ? sinter_segment(p, p->used++) : NULL;
    if (s) {
        *s = (SinterSegmentHdr){.slot_shift = c + 4, .payload_off = 1024,
                                .owner = v};
        for (unsigned w = 0; w < 32; ++w) {
            uint64_t r = sinter_reserved(sinter_capacity(s), w);
            s->alloc[w] = s->perceus[w] = r;
            s->fullSummary |= (uint64_t)(r == UINT64_MAX) << w;
        }
        v->active[c] = s;
    }
    pthread_mutex_unlock(&p->lock);
    return s;
}

/* Only non-full segments are linked, so a refill needs no pool scan. */
static inline SinterObj *sinter_alloc(SinterVat *v, size_t bytes, uint16_t tag, uint16_t nf) {
    unsigned c = sinter_class(bytes);
    if (c >= SINTER_CLASSES || bytes < sizeof(SinterObj) + nf * sizeof(SinterField)) return NULL;
    for (;;) {
        SinterSegmentHdr *s = v->active[c];
        if (!s && !(s = sinter_refill(v, c))) return NULL;
        s->phase = v->phase;
        s->prototype = 1 | ((uint64_t)tag << 32) | ((uint64_t)nf << 48);
        SinterView view = sinter_view(s);
        uint64_t off = v->pool->code.alloc(&view, c);
        if (s->fullSummary == UINT32_MAX) {
            v->active[c] = s->next;
            s->next = NULL;
            if (off == UINT64_MAX) continue;
        } else if (off == UINT64_MAX) {
            return NULL; /* invalid segment metadata, never form a pointer */
        }
        if (off < s->payload_off || off > SINTER_SEG - bytes) return NULL;
        SinterObj *o = (SinterObj *)((unsigned char *)s + off);
        for (unsigned i = 0; i < nf; ++i) atomic_init(&sinter_fields(o)[i], NULL);
        ++v->allocations;
        return o;
    }
}

static inline void sinter_log(SinterVat *v, SinterObj *o);

static inline void sinter_log_fields(SinterVat *v, SinterObj *o) {
    if (v->phase) for (unsigned i = 0; i < o->nfields; ++i)
        sinter_log(v, sinter_read(o, i));
}

static inline void sinter_release(SinterVat *v, SinterObj *o) {
    if (!v || !o || !v->pool) return;
    SinterSegmentHdr *s = sinter_base(o);
    if (s->owner != v || o->rc != 1 || s->slot_shift < 4 ||
        s->slot_shift >= 4 + SINTER_CLASSES) return;
    sinter_log_fields(v, o);
    unsigned c = (unsigned)s->slot_shift - 4;
    if (s->fullSummary == UINT32_MAX && v->active[c] != s) {
        s->next = v->active[c];
        v->active[c] = s;
    }
    SinterView view = sinter_view(s);
    v->pool->code.release(&view, (uintptr_t)o);
    ++v->frees;
}

static inline SinterObj *sinter_dup(SinterObj *o) {
    if (o && o->rc) {
        if (o->rc == UINT32_MAX) abort();
        ++o->rc;
    }
    return o;
}

static inline void sinter_drop(SinterVat *v, SinterObj *o) {
    /* Shared readers may pass a null vat. Never change another vat's count. */
    if (!v || !o || sinter_base(o)->owner != v || !o->rc) return;
    if (o->rc > 1) --o->rc;
    else {
        if (!v->pool || !v->drops || v->depth >= v->pool->limit * 1984) return;
        v->drops[v->depth++] = o;
    }
}

/* One step detaches one edge or releases one shell, even at maximum fanout.
 * A pending shell stays owned and its unprocessed fields remain roots. */
static inline size_t sinter_drain(SinterVat *v, size_t budget) {
    size_t spent = 0;
    while (v->depth && spent < budget) {
        SinterObj *o = v->drops[v->depth - 1];
        if (o->nfields) {
            SinterObj *child = sinter_read(o, o->nfields - 1);
            sinter_log(v, child);
            --o->nfields;
            sinter_drop(v, child);
        } else {
            --v->depth;
            sinter_release(v, o);
        }
        ++spent;
    }
    return spent;
}

/* Caller takes ownership of the old fields and reinstalls or drops them.
 * Shared objects and aliased constructors cannot be reset. */
static inline SinterObj *sinter_reset_reuse(SinterVat *v, SinterObj *o, uint16_t tag, uint16_t nf) {
    if (!o || sinter_base(o)->owner != v) return NULL;
    if (!v || o->rc != 1 || o->nfields != nf) return NULL;
    sinter_log_fields(v, o);
    o->tag = tag;
    ++v->reuses;
    return o;
}

/* Called while parked or under the trace lock. Deduplication bounds the stack
 * even for dense cyclic graphs. The header geometry never changes. */
static inline void sinter_shade(SinterPool *p, SinterObj *o) {
    if (!o) return;
    SinterSegmentHdr *s = sinter_base(o);
    size_t seg = ((uintptr_t)s - (uintptr_t)p->memory) / SINTER_SEG;
    /* A malformed root must stop collection before a live graph is swept. */
    if (seg >= p->limit || s->slot_shift < 4 || s->slot_shift >= 4 + SINTER_CLASSES ||
        s->payload_off >= SINTER_SEG) abort();
    size_t i = sinter_slot(s, o);
    if (i >= sinter_capacity(s) || sinter_at(s, i) != o || o->rc) abort();
    uint64_t bit = UINT64_C(1) << (i % 64);
    uint64_t *word = &p->seen[seg][i / 64];
    if (!(*word & bit)) {
        *word |= bit;
        p->todo[p->pending++] = o;
    }
}

static inline void sinter_flush(SinterVat *v) {
    while (v->head != v->tail)
        sinter_shade(v->pool, v->satb[v->head++ % SINTER_RING]);
}

static inline void sinter_log(SinterVat *v, SinterObj *o) {
    if (!v->phase || !o || o->rc) return;
    if (v->tail - v->head == SINTER_RING) {
        pthread_mutex_lock(&v->pool->trace);
        sinter_flush(v);
        pthread_mutex_unlock(&v->pool->trace);
    }
    v->satb[v->tail++ % SINTER_RING] = o;
    ++v->logged;
}

/* Return the detached edge to the caller. Log before the successful CAS,
 * retrying on contention. Also shade insertions from black constructors. */
static inline SinterObj *sinter_store(SinterVat *v, SinterObj *o, unsigned i, SinterObj *next) {
    if (!v || !o || i >= o->nfields || (!o->rc && next && next->rc)) return NULL;
    SinterField *f = &sinter_fields(o)[i];
    SinterObj *old = atomic_load_explicit(f, memory_order_acquire);
    sinter_log(v, next);
    do {
        sinter_log(v, old);
    } while (!atomic_compare_exchange_weak_explicit(f, &old, next,
                                                     memory_order_acq_rel, memory_order_acquire));
    return old;
}

static inline bool sinter_promote(SinterVat *v, SinterObj *o) {
    if (!o || !o->rc || sinter_base(o)->owner != v) return false;
    for (unsigned i = 0; i < o->nfields; ++i) {
        SinterObj *child = sinter_read(o, i);
        if (child && child != o && child->rc) return false;
    }
    sinter_log_fields(v, o);
    SinterView view = sinter_view(sinter_base(o));
    view.base->phase = v->phase;
    v->pool->code.promote(&view, (uintptr_t)o);
    sinter_log(v, o);
    ++v->promotions;
    return true;
}

static inline void sinter_roots(SinterPool *p) {
    for (size_t i = 0; i < p->participants; ++i) {
        SinterVat *v = &p->vats[i];
        sinter_flush(v);
        for (size_t j = 0; j < v->root_count; ++j) {
            SinterObj *o = v->roots[j];
            if (o && !o->rc) sinter_shade(p, o);
        }
    }
    /* An owned shell is an implicit root for its outgoing shared edges,
       including pending drops. Skip reserved positions in the last word. */
    for (size_t i = 0; i < p->used; ++i) {
        SinterSegmentHdr *s = sinter_segment(p, i);
        for (unsigned w = 0; w < 32; ++w) {
            uint64_t bits = s->perceus[w] & ~sinter_reserved(sinter_capacity(s), w);
            while (bits) {
                SinterObj *o = sinter_at(s, 64 * w + (unsigned)__builtin_ctzll(bits));
                for (unsigned j = 0; j < o->nfields; ++j) {
                    SinterObj *child = sinter_read(o, j);
                    if (child && !child->rc) sinter_shade(p, child);
                }
                bits &= bits - 1;
            }
        }
    }
}

static inline void sinter_trace_batch(SinterPool *p, size_t budget) {
    while (p->pending && budget--) {
        SinterObj *o = p->todo[--p->pending];
        for (unsigned i = 0; i < o->nfields; ++i) sinter_shade(p, sinter_read(o, i));
    }
}

static inline void sinter_sweep_all(SinterPool *p) {
    for (size_t i = 0; i < p->participants; ++i)
        memset(p->vats[i].active, 0, sizeof p->vats[i].active);
    for (size_t i = 0; i < p->used; ++i) {
        SinterSegmentHdr *s = sinter_segment(p, i);
        for (unsigned w = 0; w < 32; ++w) s->mark[w] |= p->seen[i][w];
        SinterView view = sinter_view(s);
        uint64_t full = p->code.sweep(&view);
        unsigned c = (unsigned)s->slot_shift - 4;
        s->phase = SINTER_IDLE;
        s->next = NULL;
        if (full != UINT32_MAX) {
            s->next = s->owner->active[c];
            s->owner->active[c] = s;
        }
    }
}

static inline void sinter_request(SinterPool *p, unsigned phase) {
    p->ack = 0;
    atomic_store_explicit(&p->request, phase, memory_order_release);
    pthread_cond_broadcast(&p->changed);
}

static inline void sinter_wait_all(SinterPool *p) {
    while (p->ack != p->participants) pthread_cond_wait(&p->changed, &p->lock);
}

static inline void *sinter_collect_thread(void *arg) {
    SinterPool *p = arg;
    pthread_mutex_lock(&p->lock);
    sinter_wait_all(p); /* Sync1 installed deletion logging on every vat. */
    sinter_request(p, SINTER_SYNC2);
    sinter_wait_all(p);
    sinter_roots(p);
    sinter_request(p, SINTER_MARK);
    /* Refills and mutator wakeups never wait on the graph walk. Only a
       full ring needs the trace lock. Late arrivals drain after Close. */
    pthread_mutex_unlock(&p->lock);
    bool more;
    do {
        pthread_mutex_lock(&p->trace);
        sinter_trace_batch(p, 128);
        more = p->pending != 0;
        pthread_mutex_unlock(&p->trace);
    } while (more);
    pthread_mutex_lock(&p->lock);
    sinter_request(p, SINTER_CLOSE);
    sinter_wait_all(p); /* Third acknowledgement closes every producer. */
    for (size_t i = 0; i < p->participants; ++i) sinter_flush(&p->vats[i]);
    sinter_trace_batch(p, SIZE_MAX);
    sinter_request(p, SINTER_SWEEP);
    sinter_sweep_all(p);
    sinter_request(p, SINTER_IDLE);
    pthread_mutex_unlock(&p->lock);
    return NULL;
}

/* The coordinator starts one cycle and joins it before starting the next.
 * All attached threads must poll between bounded chunks of mutator work.
 * Root vectors remain owned by their threads and are frozen at Sync2. */
static inline bool sinter_start(SinterPool *p) {
    pthread_mutex_lock(&p->lock);
    if (atomic_load(&p->request) != SINTER_IDLE) {
        pthread_mutex_unlock(&p->lock);
        return false;
    }
    memset(p->seen, 0, p->limit * sizeof *p->seen);
    sinter_request(p, SINTER_SYNC1);
    int error = pthread_create(&p->collector, NULL, sinter_collect_thread, p);
    if (error) sinter_request(p, SINTER_IDLE);
    pthread_mutex_unlock(&p->lock);
    return !error;
}

static inline void sinter_poll(SinterVat *v) {
    SinterPool *p = v->pool;
    unsigned phase = atomic_load_explicit(&p->request, memory_order_acquire);
    if (phase == v->phase) return;
    pthread_mutex_lock(&p->lock);
    phase = atomic_load(&p->request);
    if (phase != v->phase &&
        (phase == SINTER_SYNC1 || phase == SINTER_SYNC2 || phase == SINTER_CLOSE)) {
        v->phase = phase;
        ++p->ack;
        pthread_cond_broadcast(&p->changed);
        if (phase == SINTER_SYNC2) {
            while (atomic_load(&p->request) == SINTER_SYNC2)
                pthread_cond_wait(&p->changed, &p->lock);
            v->phase = SINTER_MARK;
        } else if (phase == SINTER_CLOSE) {
            while (atomic_load(&p->request) == SINTER_CLOSE ||
                   atomic_load(&p->request) == SINTER_SWEEP)
                pthread_cond_wait(&p->changed, &p->lock);
            v->phase = SINTER_IDLE;
        }
    }
    pthread_mutex_unlock(&p->lock);
}

/* Block without spinning when this vat has no other work. */
static inline void sinter_wait(SinterVat *v) {
    SinterPool *p = v->pool;
    for (;;) {
        sinter_poll(v);
        pthread_mutex_lock(&p->lock);
        while (v->phase && atomic_load(&p->request) == v->phase)
            pthread_cond_wait(&p->changed, &p->lock);
        bool done = v->phase == SINTER_IDLE && atomic_load(&p->request) == SINTER_IDLE;
        pthread_mutex_unlock(&p->lock);
        if (done) return;
    }
}

#endif
