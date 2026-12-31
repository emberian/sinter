// SPDX-License-Identifier: AGPL-3.0-only
// Linux x86-64 only. Link once per plugin, resolving Lean symbols in the
// loading process. Raw calls borrow, interpreter wrappers consume.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>

typedef uint64_t word;
typedef struct { word *base; word mask, size, pad; } view;
_Static_assert(sizeof(view) == 32 && sizeof(void *) == 8, "Sinter arena ABI");

// Keep in sync with Sinter.Frontend.LeanAbi and Sinter.Perceus.*Layout.
enum { NAT = 1, BOOL, BYTES, NATS, BOOLS, HEADER_ONLY = 8 };
enum { BIG_TAG = 0xfffb, BYTE_TAG = 0xfffc, ARRAY_TAG = 0xfffd };
enum { HEAP = 256 << 20, WORK = 16 << 20, GUARD = 16 };
extern word sinter_lean_body(view *, word, word, word, word, word);
extern word sinter_lean_alloc(view *, word);

// The packed bytes and boxed arrays share the same two length words and
// payload offset. Never treat a Lean MPZ or a Lean object header as a Sinter one.
#define CHECK_LAYOUT(T) _Static_assert(offsetof(T, m_size) == 8 && \
    offsetof(T, m_capacity) == 16 && offsetof(T, m_data) == 24, "array layout")
CHECK_LAYOUT(lean_array_object);
CHECK_LAYOUT(lean_sarray_object);
_Static_assert(sizeof(lean_object) == 8, "Lean header");

enum { LENGTH = HEAP + WORK + 2 * GUARD };
typedef struct { uint8_t *mem; bool active; } arena;
static _Thread_local arena local;

// glibc pins the containing DSO through the thread destructor. A pthread
// key with an ordinary callback could outlive the loaded plugin.
extern int __cxa_thread_atexit_impl(void (*)(void *), void *, void *);
static char anchor;
static void release(void *mem) {
    munmap(mem, LENGTH);
    local.mem = NULL;
}

static uint8_t *reserve(bool nested) {
    uint8_t *mem = mmap(NULL, LENGTH, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) lean_internal_panic("sinter: cannot reserve private arena");
    if (!nested) {
        if (__cxa_thread_atexit_impl(release, mem, &anchor)) {
            munmap(mem, LENGTH);
            lean_internal_panic("sinter: cannot register arena destructor");
        }
        local.mem = mem;
    }
    return mem;
}

static word *object(view *v, word off, unsigned tag, size_t stride) {
    if ((off & 7) || off < 128 || off > HEAP - 24)
        lean_internal_panic("sinter: invalid heap offset");
    word *p = v->base + off / 8;
    if ((uint16_t)(p[0] >> 32) != tag || p[1] > p[2] || p[2] > (HEAP - off - 24) / stride)
        lean_internal_panic("sinter: invalid object layout");
    return p;
}

// Sinter promotes at 2^62, one bit earlier than Lean. Magnitudes contain
// little-endian 64-bit limbs. Do not assume a particular Lean MPZ layout.
static word import_nat(view *v, b_lean_obj_arg x) {
    if (lean_is_scalar(x) && lean_unbox(x) < (UINT64_C(1) << 62)) return (word)x;
    size_t n = lean_is_scalar(x) ? 1 : lean_unbox(lean_nat_log2(x)) / 64 + 1;
    word off = sinter_lean_alloc(v, n);
    word *p = object(v, off, ARRAY_TAG, 8);
    p[0] = ((word)BIG_TAG << 32) | 1;
    p[1] = n;
    p[3] = lean_uint64_of_nat(x);
    for (size_t i = 1; i < n; ++i) {
        lean_object *hi = lean_nat_shiftr(x, lean_box(i * 64));
        p[3 + i] = lean_uint64_of_nat(hi);
        lean_dec(hi);
    }
    return off;
}

static lean_obj_res export_nat(view *v, word x) {
    if (x & 1) return (lean_object *)x;
    word *p = object(v, x, BIG_TAG, 8);
    if (!p[1]) return lean_box(0);
    lean_object *r = lean_uint64_to_nat(p[2 + p[1]]);
    for (size_t i = p[1] - 1; i > 0; --i) {
        lean_object *hi = lean_nat_shiftl(r, lean_box(64));
        lean_object *lo = lean_uint64_to_nat(p[2 + i]);
        lean_dec(r);
        r = lean_nat_add(hi, lo);
        lean_dec(hi);
        lean_dec(lo);
    }
    return r;
}

static word copy_array(view *v, unsigned kind, lean_object *x) {
    if (kind == BYTES) {
        size_t n = lean_sarray_size(x);
        word off = sinter_lean_alloc(v, (n + 7) / 8);
        word *p = object(v, off, ARRAY_TAG, 8);
        p[0] = ((word)BYTE_TAG << 32) | 1;
        p[1] = p[2] = n;
        memcpy(p + 3, lean_sarray_cptr(x), n);
        return off;
    }
    size_t n = lean_array_size(x);
    word off = sinter_lean_alloc(v, n);
    word *p = object(v, off, ARRAY_TAG, 8);
    p[1] = n;
    if (kind == BOOLS) memcpy(p + 3, lean_array_cptr(x), n * sizeof(word));
    else
        for (size_t i = 0; i < n; ++i)
            p[3 + i] = import_nat(v, lean_array_get_core(x, i));
    return off;
}

// An immediate Nat fits both representations iff it is odd with bit 63
// clear. Accumulate both tests without a branch per slot.
static bool small_array(lean_object **xs, size_t n) {
    word bad = 0;
    for (size_t i = 0; i < n; ++i)
        bad |= ((word)xs[i] ^ 1) & UINT64_C(0x8000000000000001);
    return !bad;
}

typedef struct {
    lean_object *ptr;
    word off;
    word header[3];
    unsigned kind;
    bool readonly;
} borrow;

// Selectors and size-only uses can exchange an immortal handle. Its
// payload is never addressed, even when the argument contains large Nats.
static word handle(view *v, unsigned kind, lean_object *x, borrow *b) {
    b->ptr = x;
    b->kind = kind;
    b->readonly = true;
    unsigned tag = kind == NAT ? BIG_TAG : kind == BYTES ? BYTE_TAG : ARRAY_TAG;
    b->header[0] = (word)tag << 32;
    size_t n = kind == NAT ? 0 : kind == BYTES ? lean_sarray_size(x) : lean_array_size(x);
    b->header[1] = b->header[2] = n;
    b->off = (word)b->header - (word)v->base;
    return b->off;
}

// Direct x86-64 heap loads add the offset to the heap base modulo 2^64.
// A closed body cannot call Lean while the view is live. Give single-thread
// buffers an immortal Sinter header for exactly that interval, forcing every
// mutation down the existing copy-on-write path. Shared MT objects and
// read-only compact regions always keep their original headers.
static word import_array(view *v, unsigned kind, lean_object *x, bool direct, bool readonly,
                         borrow *views, unsigned *count) {
    size_t cap = kind == BYTES ? lean_sarray_capacity(x) : lean_array_capacity(x);
    if (!direct || (!readonly && (!lean_is_st(x) || cap > HEAP / (kind == BYTES ? 1 : 8))))
        return copy_array(v, kind, x);
    word off = (word)x - (word)v->base;
    for (unsigned i = 0; i < *count; ++i) {
        if (views[i].off == off && views[i].kind == kind) {
            if (!readonly && views[i].readonly) {
                memcpy(views[i].header, x, sizeof(word));
                views[i].readonly = false;
            }
            return off;
        }
    }
    if (kind == NATS && !small_array(lean_array_cptr(x), lean_array_size(x)))
        return copy_array(v, kind, x);
    borrow *b = &views[(*count)++];
    b->ptr = x;
    b->kind = kind;
    b->off = off;
    b->readonly = readonly;
    if (!readonly) memcpy(b->header, x, sizeof(word));
    return off;
}

static word export_result(view *v, unsigned kind, word x, borrow *views, unsigned count) {
    if (kind == BOOL) {
        if (x != 1 && x != 3) lean_internal_panic("sinter: expected a tagged Bool");
        return x >> 1;
    }
    if (kind == NAT && (x & 1)) return x;
    if (x >= HEAP) {
        for (unsigned i = 0; i < count; ++i) {
            lean_object *ptr = views[i].ptr;
            if (views[i].kind == kind && views[i].off == x) {
                lean_inc_ref(ptr);
                return (word)ptr;
            }
        }
        lean_internal_panic("sinter: unknown external result");
    }
    if (kind == NAT) return (word)export_nat(v, x);
    if (kind == BYTES) {
        word *p = object(v, x, BYTE_TAG, 1);
        lean_object *out = lean_alloc_sarray(1, p[1], p[1]);
        memcpy(lean_sarray_cptr(out), p + 3, p[1]);
        return (word)out;
    }
    word *p = object(v, x, ARRAY_TAG, 8);
    lean_object *out = lean_alloc_array(p[1], p[1]);
    for (size_t i = 0; i < p[1]; ++i) {
        word elem = p[3 + i];
        if (kind == BOOLS && elem != 1 && elem != 3)
            lean_internal_panic("sinter: expected a boxed Bool element");
        lean_array_set_core(out, i, (elem & 1) ? (lean_object *)elem : export_nat(v, elem));
    }
    return (word)out;
}

// The generated tail jump supplies the signature in R9D. Only read live
// arguments. No private heap, drop queue or ownership token escapes a call.
word sinter_lean_invoke_v2(word a, word b, word c, word d, word e, unsigned sig) {
    bool nested = local.active;
    local.active = true;
    uint8_t *mem = !nested && local.mem ? local.mem : reserve(nested);
    view v[2] = {
        {(word *)mem, HEAP - 1, HEAP, 0},
        {(word *)(mem + HEAP + GUARD), WORK - 1, WORK, 0}
    };
    // Rewind domain zero including all free lists, queue depth, leases,
    // trace cursors, scratch frame and return words. Allocation initializes
    // segment descriptors. The literal table belongs to this image alone.
    memset(mem, 0, 256);
    memset(mem + 24576, 0, 128);
    memset(v[1].base, 0, 48);
    v[0].base[0] = 128;
    v[0].base[1] = HEAP;
    word args[5] = {a, b, c, d, e};
    bool boxed = sig >> 31;
    bool direct = (sig & 0x40000000) != 0;
    unsigned tags = (sig & 0xffffff) >> 4;
    lean_object *owners[5];
    borrow views[5];
    unsigned count = 0, n = 0;
    for (; tags && n < 5; ++n, tags >>= 4) {
        unsigned kind = tags & 7;
        lean_object *arg = (lean_object *)args[n];
        owners[n] = arg;
        if (kind == BOOL) args[n] = boxed ? (word)arg : (word)lean_box(args[n] & 1);
        else if (direct && (tags & HEADER_ONLY)) {
            // The original scalar can pass through without promotion.
            if (!lean_is_scalar(arg)) args[n] = handle(v, kind, arg, &views[count++]);
        } else if (kind == NAT) args[n] = import_nat(v, arg);
        else args[n] = import_array(v, kind, arg, direct, (sig >> (24 + n)) & 1, views, &count);
    }
    for (unsigned i = 0; i < count; ++i) {
        if (views[i].readonly) continue;
        word hdr = (word)(views[i].kind == BYTES ? BYTE_TAG : ARRAY_TAG) << 32;
        memcpy(views[i].ptr, &hdr, sizeof(word));
    }
    word result = sinter_lean_body(v, args[0], args[1], args[2], args[3], args[4]);
    for (unsigned i = 0; i < count; ++i)
        if (!views[i].readonly) memcpy(views[i].ptr, views[i].header, sizeof(word));
    word out = export_result(v, sig & 15, result, views, count);
    // Keep every boxed owner through export, even if two arguments alias.
    if (boxed)
        for (unsigned i = 0; i < n; ++i) lean_dec(owners[i]);
    if (nested) munmap(mem, LENGTH);
    local.active = nested;
    return boxed && (sig & 15) == BOOL ? (word)lean_box(out) : out;
}
