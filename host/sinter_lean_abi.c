// SPDX-License-Identifier: AGPL-3.0-only
// Linux x86-64 only. Link once per plugin, resolving Lean symbols in the
// loading process. Raw calls borrow, interpreter wrappers consume.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>

typedef uint64_t word;
typedef struct { word *base; word mask, size, pad; } view;
_Static_assert(sizeof(view) == 32 && sizeof(void *) == 8, "Sinter arena ABI");

// Keep in sync with Sinter.Frontend.LeanAbi and Sinter.Perceus.*Layout.
enum { NAT = 1, BOOL, BYTES, NATS, BOOLS };
enum { BIG_TAG = 0xfffb, BYTE_TAG = 0xfffc, ARRAY_TAG = 0xfffd };
enum { HEAP = 256 << 20, WORK = 16 << 20, GUARD = 16 };
extern word sinter_lean_body(view *, word, word, word, word, word);
extern word sinter_lean_alloc(view *, word);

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
    size_t n = lean_unbox(lean_nat_log2(x)) / 64 + 1;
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
    lean_object *r = lean_box(0);
    for (size_t i = p[1]; i > 0; --i) {
        lean_object *hi = lean_nat_shiftl(r, lean_box(64));
        lean_object *lo = lean_uint64_to_nat(p[2 + i]);
        lean_dec(r);
        r = lean_nat_add(hi, lo);
        lean_dec(hi);
        lean_dec(lo);
    }
    return r;
}

static word import_arg(view *v, unsigned kind, word arg) {
    if (kind == BOOL) return ((arg & 1) << 1) | 1;
    lean_object *x = (lean_object *)arg;
    if (kind == NAT) return import_nat(v, x);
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
    for (size_t i = 0; i < n; ++i) {
        lean_object *elem = lean_array_get_core(x, i);
        p[3 + i] = kind == NATS ? import_nat(v, elem) : (word)elem;
    }
    return off;
}

static word export_result(view *v, unsigned kind, word x) {
    if (kind == BOOL) {
        if (x != 1 && x != 3) lean_internal_panic("sinter: expected a tagged Bool");
        return x >> 1;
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
        lean_array_set_core(out, i, kind == NATS ? export_nat(v, elem) : (lean_object *)elem);
    }
    return (word)out;
}

// The generated tail jump supplies the signature in R9D. Only read live
// arguments. No heap, lazy-drop queue or ownership token escapes a call.
word sinter_lean_invoke(word a, word b, word c, word d, word e, unsigned sig) {
    const size_t len = HEAP + WORK + 2 * GUARD;
    uint8_t *mem = mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) lean_internal_panic("sinter: cannot reserve private arena");
    view v[2] = {
        {(word *)mem, HEAP - 1, HEAP, 0},
        {(word *)(mem + HEAP + GUARD), WORK - 1, WORK, 0}
    };
    v[0].base[0] = 128;
    v[0].base[1] = HEAP;
    word args[5] = {a, b, c, d, e};
    // Lean's interpreter calls the homogeneous ___boxed entry. It gives
    // us one owner per argument, including when two arguments alias.
    bool boxed = sig >> 31;
    unsigned tags = (sig & 0x7fffffff) >> 4;
    for (size_t i = 0; tags && i < 5; ++i, tags >>= 4) {
        unsigned kind = tags & 15;
        lean_object *arg = (lean_object *)args[i];
        args[i] = import_arg(v, kind, boxed && kind == BOOL ? lean_unbox(arg) : args[i]);
        if (boxed) lean_dec(arg);
    }
    word result = sinter_lean_body(v, args[0], args[1], args[2], args[3], args[4]);
    word out = export_result(v, sig & 15, result);
    munmap(mem, len);
    return boxed && (sig & 15) == BOOL ? (word)lean_box(out) : out;
}
