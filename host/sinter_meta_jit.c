// SPDX-License-Identifier: AGPL-3.0-only
// Linux x86-64 Lean plugin. The compiler is Lean, the host owns executable memory.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <cpuid.h>
#include <dlfcn.h>
#include <link.h>
#include <sys/mman.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(lean_object) == 8 && sizeof(void *) == 8, "expected 64-bit Lean ABI");

struct sinter_meta_api_v1 {
    void *(*create)(void);
    void *(*compile)(void *, b_lean_obj_arg);
    void (*destroy)(void *);
};
// compile_pair returns the owning adapter and writes the borrowed/raw
// module entry. A v1 host can still request just the owning adapter.
struct sinter_meta_api_v2 {
    struct sinter_meta_api_v1 boxed;
    void *(*compile_pair)(void *, b_lean_obj_arg, void **);
};
struct sinter_meta_api_v3 {
    struct sinter_meta_api_v2 pair;
    lean_obj_res (*pin)(void *);
};
extern void lean_register_sinter_meta_v3(const struct sinter_meta_api_v3 *) __attribute__((weak));
extern void lean_register_sinter_meta_v2(const struct sinter_meta_api_v2 *) __attribute__((weak));
extern void lean_register_sinter_meta_v1(const struct sinter_meta_api_v1 *) __attribute__((weak));
extern lean_obj_res initialize_sinter_Sinter_Jit_MetaAbiBridge(uint8_t);
extern lean_obj_res lean_sinter_meta_signature(lean_obj_arg) __attribute__((weak));
extern lean_obj_res sinter_meta_emit(lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg, uint64_t,
                                     lean_obj_arg);

static uint64_t tag(lean_object *x) { return lean_obj_tag(x); }
// The IR asks for the complement of exclusivity, including MT and persistent objects.
static uint64_t is_shared(lean_object *x) { return !lean_is_exclusive(x); }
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

// A generated closure may cross threads, escape through a ref or outlive
// its creating interpreter. One MT Lean external owns all linked pages.
// Only the compiler context owns IR declarations. A generation can keep
// its executable pages alive after all region-backed IR has been released.
enum { MAX_IMAGES = 512, MAX_MISSES = 512, MAX_CODE_BYTES = 512 * 1024 };
struct image { void *base; size_t bytes; };
struct arena {
    lean_object *token; // weak back-pointer, live whenever this code is running
    size_t count;
    struct image images[MAX_IMAGES];
};
struct context {
    lean_object *imports;
    struct arena *arena;
};
static lean_external_class *arena_class;

static void release_arena(void *ptr) {
    struct arena *a = ptr;
    for (size_t i = 0; i < a->count; ++i)
        munmap(a->images[i].base, a->images[i].bytes);
    free(a);
}

static void visit_arena(void *ptr, b_lean_obj_arg visit) {
    (void)ptr;
    (void)visit; // pages contain no owning Lean pointers
}

// Two extra fixed arguments, so lean_apply_* still sees the original
// unsupplied arity. Drop the last pin *after* returning to permanent text.
typedef lean_object *obj;
#define UNPACK(...) __VA_ARGS__
#define STUB(N, PARAMS, ARGS) \
    static obj stub##N(obj pin, obj code, UNPACK PARAMS) { \
        obj result = ((obj (*) PARAMS)lean_unbox(code)) ARGS; \
        lean_dec(pin); \
        return result; \
    }
STUB(1, (obj a), (a))
STUB(2, (obj a, obj b), (a, b))
STUB(3, (obj a, obj b, obj c), (a, b, c))
STUB(4, (obj a, obj b, obj c, obj d), (a, b, c, d))
STUB(5, (obj a, obj b, obj c, obj d, obj e), (a, b, c, d, e))
STUB(6, (obj a, obj b, obj c, obj d, obj e, obj f), (a, b, c, d, e, f))
STUB(7, (obj a, obj b, obj c, obj d, obj e, obj f, obj g), (a, b, c, d, e, f, g))
STUB(8, (obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h), (a, b, c, d, e, f, g, h))
STUB(9, (obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i), (a, b, c, d, e, f, g, h, i))
STUB(10, (obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i, obj j), (a, b, c, d, e, f, g, h, i, j))
STUB(11, (obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i, obj j, obj k), (a, b, c, d, e, f, g, h, i, j, k))
STUB(12, (obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i, obj j, obj k, obj l), (a, b, c, d, e, f, g, h, i, j, k, l))
STUB(13, (obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i, obj j, obj k, obj l, obj m), (a, b, c, d, e, f, g, h, i, j, k, l, m))
STUB(14, (obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i, obj j, obj k, obj l, obj m, obj n), (a, b, c, d, e, f, g, h, i, j, k, l, m, n))
#undef STUB
#undef UNPACK

// Lean passes one vector once the two fixed slots bring the *total*
// arity above 16. The adapter itself still expects 15 or 16 SysV words.
_Static_assert(LEAN_CLOSURE_MAX_ARGS == 16, "unexpected Lean closure ABI");
#define FIRST_15(a) a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], \
                    a[10], a[11], a[12], a[13], a[14], a[15], a[16]
static obj stub15(obj *a) {
    typedef obj (*fn)(obj, obj, obj, obj, obj, obj, obj, obj, obj, obj, obj, obj, obj, obj, obj);
    obj result = ((fn)lean_unbox(a[1]))(FIRST_15(a));
    lean_dec(a[0]);
    return result;
}
static obj stub16(obj *a) {
    typedef obj (*fn)(obj, obj, obj, obj, obj, obj, obj, obj, obj, obj, obj, obj, obj, obj, obj, obj);
    obj result = ((fn)lean_unbox(a[1]))(FIRST_15(a), a[17]);
    lean_dec(a[0]);
    return result;
}
#undef FIRST_15

static obj closure(struct arena *arena, uintptr_t code, unsigned arity, unsigned n, obj *args) {
    static void *const stubs[] = {
        NULL, stub1, stub2, stub3, stub4, stub5, stub6, stub7, stub8,
        stub9, stub10, stub11, stub12, stub13, stub14, stub15, stub16
    };
    obj f = lean_alloc_closure(stubs[arity], arity + 2, n + 2);
    lean_inc(arena->token);
    lean_closure_set(f, 0, arena->token);
    // Linux x86-64 user addresses fit in a 63-bit immediate.
    lean_closure_set(f, 1, lean_box(code));
    for (unsigned i = 0; i < n; ++i) lean_closure_set(f, i + 2, args[i]);
    return f;
}

// Look up a generated Lean C function in the process (including
// libleanshared). Never dlopen a second runtime or call a data symbol.
static obj resolve(obj name) {
    const char *symbol = lean_string_cstr(name);
    void *address = dlsym(RTLD_DEFAULT, symbol);
    Dl_info info;
    void *extra;
    if (address && (!dladdr1(address, &info, &extra, RTLD_DL_SYMENT) || !extra ||
                    ELF64_ST_TYPE(((Elf64_Sym *)extra)->st_info) != STT_FUNC))
        address = NULL;
    lean_dec(name);
    return lean_box_uint64((uintptr_t)address);
}

static obj signature(obj name) {
    if (lean_sinter_meta_signature) return lean_sinter_meta_signature(name);
    lean_dec(name);
    return lean_box(0);
}

static lean_object *runtime;
static lean_object *make_runtime(void) {
    lean_object *a = lean_mk_empty_array();
#define ADD(key, fn) a = lean_array_push(a, pair(lean_mk_string(key), (uintptr_t)(fn)))
    ADD("tag", tag);
    ADD("drop", drop);
    ADD("del", lean_del_object);
    ADD("isShared", is_shared);
    ADD("inc", lean_inc_n);
    ADD("alloc", alloc);
    ADD("closure", closure);
    ADD("apply1", lean_apply_1);
    ADD("apply2", lean_apply_2);
    ADD("apply3", lean_apply_3);
    ADD("apply4", lean_apply_4);
    ADD("applyN", lean_apply_n);
    ADD("ref.new", lean_st_mk_ref);
    ADD("ref.get", lean_st_ref_get);
    ADD("ref.take", lean_st_ref_take);
    ADD("ref.put", lean_st_ref_put);
    ADD("ref.swap", lean_st_ref_swap);
    ADD("box64", lean_box_uint64);
    ADD("Array.usize", lean_array_size);
    ADD("Array.uget", lean_array_uget);
    ADD("Array.ugetBorrowed", lean_array_uget_borrowed);
    // Inline externs have no ELF function symbol.
    ADD("lean_array_get_size", lean_array_get_size);
    ADD("lean_array_get", lean_array_get);
    ADD("lean_array_get_borrowed", lean_array_get_borrowed);
    ADD("lean_array_fget", lean_array_fget);
    ADD("lean_array_fget_borrowed", lean_array_fget_borrowed);
    ADD("lean_array_uset", lean_array_uset);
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

static void *create(void) {
    struct context *ctx = calloc(1, sizeof(*ctx));
    if (!ctx) return NULL;
    ctx->arena = calloc(1, sizeof(struct arena));
    if (!ctx->arena) { free(ctx); return NULL; }
    ctx->arena->token = lean_alloc_external(arena_class, ctx->arena);
    lean_mark_mt(ctx->arena->token);
    ctx->imports = lean_mk_empty_array();
    return ctx;
}

static void destroy(void *state) {
    struct context *ctx = state;
    lean_dec(ctx->imports);
    lean_dec(ctx->arena->token);
    free(ctx);
}

// Retain a bounded number of misses for mutual recursion. If the hook
// retries a declaration, replace its old entry in place.
static void remember(struct context *ctx, obj decl, uintptr_t raw, uintptr_t boxed) {
    size_t n = lean_array_size(ctx->imports);
    size_t i = 0;
    while (i < n && lean_ctor_get(lean_array_uget_borrowed(ctx->imports, i), 0) != decl) ++i;
    if (i == n && !raw && n >= MAX_MISSES + ctx->arena->count) return;
    lean_inc(decl);
    obj entry = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(entry, 0, decl);
    lean_ctor_set(entry, 1, pair(lean_box_uint64(raw), boxed));
    ctx->imports = i == n ? lean_array_push(ctx->imports, entry)
                          : lean_array_uset(ctx->imports, i, entry);
}

static void *compile_pair(void *state, b_lean_obj_arg decl, void **raw) {
    *raw = NULL;
    struct context *ctx = state;
    struct arena *arena = ctx->arena;
    if (arena->count == MAX_IMAGES) return NULL;
    lean_inc(decl);
    lean_inc(ctx->imports);
    lean_inc(runtime);
    obj lookup = lean_alloc_closure((void *)resolve, 1, 0);
    obj find = lean_alloc_closure((void *)signature, 1, 0);
    obj result = sinter_meta_emit(decl, ctx->imports, runtime, lookup, (uintptr_t)arena, find);
    if (lean_is_scalar(result)) {
        remember(ctx, decl, 0, 0);
        return NULL;
    }
    lean_object *out = lean_ctor_get(result, 0);
    lean_object *code = lean_ctor_get(out, 0);
    size_t n = lean_sarray_size(code);
    size_t body = lean_unbox(lean_ctor_get(out, 1));
    if (!body || body >= n || n > MAX_CODE_BYTES) { lean_dec(result); return NULL; }

    char *base = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { lean_dec(result); return NULL; }
    memcpy(base, lean_sarray_cptr(code), n);
    lean_dec(result);
    __builtin___clear_cache(base, base + n);
    if (mprotect(base, n, PROT_READ | PROT_EXEC)) {
        munmap(base, n);
        return NULL;
    }
    // Publish immutable RX code only after serializing instruction fetch.
    unsigned a, b, c, d;
    __cpuid(0, a, b, c, d);
    arena->images[arena->count++] = (struct image){base, n};
    *raw = base + body;
    remember(ctx, decl, (uintptr_t)*raw, (uintptr_t)base);
    return base;
}

static void *compile(void *state, b_lean_obj_arg decl) {
    void *raw;
    return compile_pair(state, decl, &raw);
}

static lean_obj_res pin(void *state) {
    struct context *ctx = state;
    lean_inc(ctx->arena->token);
    return ctx->arena->token;
}

static const struct sinter_meta_api_v3 provider = {{{create, compile, destroy}, compile_pair}, pin};

LEAN_EXPORT lean_obj_res initialize_sinter_meta_jit(uint8_t builtin) {
    lean_object *r = initialize_sinter_Sinter_Jit_MetaAbiBridge(builtin);
    if (lean_io_result_is_ok(r) && (lean_register_sinter_meta_v3 || lean_register_sinter_meta_v2 ||
                                    lean_register_sinter_meta_v1)) {
        if (!runtime) {
            arena_class = lean_register_external_class(release_arena, visit_arena);
            runtime = make_runtime();
        }
        if (lean_register_sinter_meta_v3) lean_register_sinter_meta_v3(&provider);
        else if (lean_register_sinter_meta_v2) lean_register_sinter_meta_v2(&provider.pair);
        else lean_register_sinter_meta_v1(&provider.pair.boxed);
    }
    return r;
}
