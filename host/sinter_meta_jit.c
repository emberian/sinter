// SPDX-License-Identifier: AGPL-3.0-only
// Linux x86-64 Lean plugin. The compiler is Lean, the host owns executable memory.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <cpuid.h>
#include <sys/mman.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(lean_object) == 8 && sizeof(void *) == 8, "expected 64-bit Lean ABI");

struct sinter_meta_api_v1 {
    void *(*create)(void);
    void *(*compile)(void *, b_lean_obj_arg);
    void (*destroy)(void *);
};
extern void lean_register_sinter_meta_v1(const struct sinter_meta_api_v1 *) __attribute__((weak));
extern lean_obj_res initialize_sinter_Sinter_Jit_MetaAbiBridge(uint8_t);
extern lean_obj_res sinter_meta_emit(lean_obj_arg, lean_obj_arg, lean_obj_arg);

static uint64_t tag(lean_object *x) { return lean_obj_tag(x); }
static void drop(lean_object *x, size_t n) { while (n--) lean_dec(x); }
static lean_object *alloc(unsigned tag, unsigned n, unsigned bytes) {
    return lean_alloc_ctor(tag, n, bytes);
}

static lean_object *pair(lean_object *key, uintptr_t ptr) {
    lean_object *p = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p, 0, key);
    lean_ctor_set(p, 1, lean_box_uint64(ptr));
    return p;
}

// The only runtime call targets exposed to generated code.
static lean_object *runtime;
static lean_object *make_runtime(void) {
    lean_object *a = lean_mk_empty_array();
#define ADD(key, fn) a = lean_array_push(a, pair(lean_mk_string(key), (uintptr_t)(fn)))
    ADD("tag", tag);
    ADD("drop", drop);
    ADD("inc", lean_inc_n);
    ADD("alloc", alloc);
    ADD("box64", lean_box_uint64);
    ADD("Array.usize", lean_array_size);
    ADD("Array.uget", lean_array_uget);
    ADD("Array.ugetBorrowed", lean_array_uget_borrowed);
    ADD("USize.ofNat", lean_usize_of_nat);
    ADD("USize.toNat", lean_usize_to_nat);
    ADD("UInt64.ofNat", lean_uint64_of_nat);
    ADD("UInt64.toNat", lean_uint64_to_nat);
    ADD("Nat.add", lean_nat_add);
    ADD("Nat.sub", lean_nat_sub);
    ADD("Nat.mul", lean_nat_mul);
    ADD("Nat.decEq", lean_nat_dec_eq);
    ADD("Nat.decLt", lean_nat_dec_lt);
    ADD("Nat.decLe", lean_nat_dec_le);
#undef ADD
    lean_mark_persistent(a);
    return a;
}

enum { MAX_IMAGES = 64 };
struct image { void *base; size_t bytes; };
struct context {
    lean_object *imports;
    size_t count;
    struct image images[MAX_IMAGES];
};

static void *create(void) {
    struct context *ctx = calloc(1, sizeof(*ctx));
    if (ctx) ctx->imports = lean_mk_empty_array();
    return ctx;
}

static void destroy(void *state) {
    struct context *ctx = state;
    lean_dec(ctx->imports);
    for (size_t i = 0; i < ctx->count; ++i)
        munmap(ctx->images[i].base, ctx->images[i].bytes);
    free(ctx);
}

static void *compile(void *state, b_lean_obj_arg decl) {
    struct context *ctx = state;
    if (ctx->count == MAX_IMAGES) return NULL;
    lean_inc(decl);
    lean_inc(ctx->imports);
    lean_inc(runtime);
    lean_object *result = sinter_meta_emit(decl, ctx->imports, runtime);
    if (lean_is_scalar(result)) return NULL; // none
    lean_object *out = lean_ctor_get(result, 0);
    lean_object *code = lean_ctor_get(out, 0);
    size_t n = lean_sarray_size(code);
    size_t body = lean_unbox(lean_ctor_get(out, 1));
    if (!body || body >= n || n > 65536) { lean_dec(result); return NULL; }

    char *base = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { lean_dec(result); return NULL; }
    memcpy(base, lean_sarray_cptr(code), n);
    lean_dec(result);
    __builtin___clear_cache(base, base + n);
    if (mprotect(base, n, PROT_READ | PROT_EXEC)) {
        munmap(base, n);
        return NULL;
    }
    // Serialize instruction fetch on the executing thread. The interpreter never
    // shares an entry or patches a published page.
    unsigned a, b, c, d;
    __cpuid(0, a, b, c, d);
    ctx->images[ctx->count++] = (struct image){base, n};
    lean_inc(decl);
    ctx->imports = lean_array_push(ctx->imports, pair(decl, (uintptr_t)(base + body)));
    return base;
}

static const struct sinter_meta_api_v1 provider = {create, compile, destroy};

LEAN_EXPORT lean_obj_res initialize_sinter_meta_jit(uint8_t builtin) {
    lean_object *r = initialize_sinter_Sinter_Jit_MetaAbiBridge(builtin);
    if (lean_io_result_is_ok(r) && lean_register_sinter_meta_v1) {
        if (!runtime) runtime = make_runtime();
        lean_register_sinter_meta_v1(&provider);
    }
    return r;
}
