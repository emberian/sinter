// SPDX-License-Identifier: AGPL-3.0-only
// Linux x86-64 Lean plugin. The compiler is Lean, the host owns executable memory.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <cpuid.h>
#include <dlfcn.h>
#include <link.h>
#include <pthread.h>
#include <stdatomic.h>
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
extern b_lean_obj_res lean_sinter_meta_init_global(b_lean_obj_arg) __attribute__((weak));
extern lean_obj_res sinter_meta_emit(lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg, uint64_t,
                                     lean_obj_arg, lean_obj_arg);

static uint64_t tag(lean_object *x) { return lean_obj_tag(x); }
// The IR asks for the complement of exclusivity, including MT and persistent objects.
static uint64_t is_shared(lean_object *x) { return !lean_is_exclusive(x); }
static void drop(lean_object *x, size_t n) { while (n--) lean_dec(x); }
static lean_object *alloc(unsigned tag, unsigned n, unsigned bytes) {
    return lean_alloc_ctor(tag, n, bytes);
}

static lean_object *retain(lean_object *x) { lean_inc(x); return x; }
static lean_object *box32bits(uint32_t bits) {
    lean_object *x = lean_alloc_ctor(0, 0, sizeof(bits));
    lean_ctor_set_uint32(x, 0, bits);
    return x;
}

static lean_object *reset(lean_object *x, size_t n) {
    if (!lean_is_exclusive(x)) {
        lean_dec_ref(x);
        return lean_box(0);
    }
    for (size_t i = 0; i < n; ++i) lean_ctor_release(x, i);
    return x;
}

static lean_object *reuse(unsigned tag, unsigned n, unsigned bytes, lean_object *x, unsigned update) {
    if (lean_is_scalar(x)) return alloc(tag, n, bytes);
    if (update) lean_ctor_set_tag(x, tag);
    return x;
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
// Closed terms produce many small images. Bound cumulative code as well as
// the number of mappings so they need not crowd out the callers.
enum { MAX_IMAGES = 2048, MAX_MISSES = 512, MAX_CODE_BYTES = 512 * 1024,
       MAX_ARENA_BYTES = 128 * 1024 * 1024 };

// Never embed addresses into an interpreter's IR region. Literal copies and
// the results of lazy nullary adapters are owned until the last code pin dies.
struct root {
    struct root *next;
    _Atomic(lean_object *) value;
    pthread_mutex_t lock;
};

static void free_roots(struct root *r) {
    while (r) {
        struct root *next = r->next;
        lean_object *v = atomic_load_explicit(&r->value, memory_order_acquire);
        if (v) lean_dec(v);
        pthread_mutex_destroy(&r->lock);
        free(r);
        r = next;
    }
}

static lean_object *load_const(struct root *r, lean_object *(*init)(void)) {
    lean_object *v = atomic_load_explicit(&r->value, memory_order_acquire);
    if (v) return v;
    pthread_mutex_lock(&r->lock);
    v = atomic_load_explicit(&r->value, memory_order_relaxed);
    if (!v) {
        v = init();
        lean_mark_mt(v);
        atomic_store_explicit(&r->value, v, memory_order_release);
    }
    pthread_mutex_unlock(&r->lock);
    return v;
}

struct image { void *base; size_t bytes; struct root *roots; };
struct arena {
    lean_object *token; // weak back-pointer, live whenever this code is running
    size_t count, code_bytes;
    struct image images[MAX_IMAGES];
};
struct symbol {
    void *address;
    size_t size;
    unsigned type;
};
struct context {
    struct symbol symbols[1024];
    lean_object *imports;
    struct arena *arena;
};
static lean_external_class *arena_class;

static void release_arena(void *ptr) {
    struct arena *a = ptr;
    for (size_t i = 0; i < a->count; ++i) {
        free_roots(a->images[i].roots);
        munmap(a->images[i].base, a->images[i].bytes);
    }
    free(a);
}

static void visit_arena(void *ptr, b_lean_obj_arg visit) {
    (void)ptr;
    (void)visit; // roots are already MT and released by the finalizer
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

// dladdr1 scans the executable's large dynamic symbol table. Cache its
// validation by address for this context, still doing dlsym for each name.
// As with the generated calls, providers must stay loaded for the arena.
static void *checked_symbol(struct context *ctx, const char *name, unsigned type, size_t size) {
    void *address = dlsym(RTLD_DEFAULT, name);
    if (!address) return NULL;
    size_t index = ((uintptr_t)address >> 4) % (sizeof(ctx->symbols) / sizeof(*ctx->symbols));
    struct symbol *entry = &ctx->symbols[index];
    if (entry->address != address) {
        Dl_info info;
        void *extra;
        if (!dladdr1(address, &info, &extra, RTLD_DL_SYMENT) || !extra || info.dli_saddr != address)
            return NULL;
        Elf64_Sym *symbol = extra;
        *entry = (struct symbol){address, symbol->st_size, ELF64_ST_TYPE(symbol->st_info)};
    }
    return entry->type == type && (!size || entry->size == size) ? address : NULL;
}

static obj resolve(obj state, obj name) {
    struct context *ctx = (struct context *)lean_unbox(state);
    void *address = checked_symbol(ctx, lean_string_cstr(name), STT_FUNC, 0);
    lean_dec(name);
    return lean_box_uint64((uintptr_t)address);
}

// Resource is the Lean compiler's request type. Fixed argument "list" is
// valid for this synchronous emission only, including a failed link.
static obj resource(obj state, obj list, obj request) {
    struct context *ctx = (struct context *)lean_unbox(state);
    struct root **roots = (struct root **)lean_unbox(list);
    uintptr_t result = 0;
    if (lean_is_scalar(request) || lean_obj_tag(request) == 0) {
        struct root *r = malloc(sizeof(*r));
        if (r && !pthread_mutex_init(&r->lock, NULL)) {
            obj v = NULL;
            if (!lean_is_scalar(request)) {
                obj s = lean_ctor_get(request, 0);
                v = lean_mk_string_from_bytes(lean_string_cstr(s), lean_string_size(s) - 1);
                lean_mark_mt(v);
            }
            atomic_init(&r->value, v);
            r->next = *roots;
            *roots = r;
            result = v ? (uintptr_t)v : (uintptr_t)r;
        } else free(r);
    } else if (lean_obj_tag(request) == 1) {
        if (lean_sinter_meta_init_global)
            result = (uintptr_t)lean_sinter_meta_init_global(lean_ctor_get(request, 0));
    } else {
        const char *name = lean_string_cstr(lean_ctor_get(request, 0));
        size_t width = lean_unbox(lean_ctor_get(request, 1));
        bool object = lean_ctor_get_uint8(request, 2 * sizeof(void *));
        void *address = checked_symbol(ctx, name, STT_OBJECT, width);
        if (address && (!object || *(obj *)address)) result = (uintptr_t)address;
    }
    lean_dec(request);
    return lean_box_uint64(result);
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
    ADD("reset", reset);
    ADD("reuse", reuse);
    ADD("setTag", lean_ctor_set_tag);
    ADD("retain", retain);
    ADD("loadConst", load_const);
    ADD("box32bits", box32bits);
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
    // Extern arithmetic uses the SSE calling convention, including the
    // runtime bit conversions which canonicalize NaNs.
#define FLOAT_OPS(prefix) \
    ADD(#prefix "_add", prefix##_add); \
    ADD(#prefix "_sub", prefix##_sub); \
    ADD(#prefix "_mul", prefix##_mul); \
    ADD(#prefix "_div", prefix##_div); \
    ADD(#prefix "_negate", prefix##_negate); \
    ADD(#prefix "_beq", prefix##_beq); \
    ADD(#prefix "_decLe", prefix##_decLe); \
    ADD(#prefix "_decLt", prefix##_decLt)
    FLOAT_OPS(lean_float);
    FLOAT_OPS(lean_float32);
#undef FLOAT_OPS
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
    // Nullary IR reads go through loadConst, never through direct calls.
    if (!lean_array_size(lean_ctor_get(decl, 1))) return;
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

static void *emit_image(void *state, b_lean_obj_arg decl, void **raw, struct root **roots) {
    *raw = NULL;
    struct context *ctx = state;
    struct arena *arena = ctx->arena;
    if (arena->count == MAX_IMAGES) return NULL;
    lean_inc(decl);
    lean_inc(ctx->imports);
    lean_inc(runtime);
    obj lookup = lean_alloc_closure((void *)resolve, 2, 1);
    lean_closure_set(lookup, 0, lean_box((uintptr_t)ctx));
    obj find = lean_alloc_closure((void *)signature, 1, 0);
    obj bind = lean_alloc_closure((void *)resource, 3, 2);
    lean_closure_set(bind, 0, lean_box((uintptr_t)ctx));
    lean_closure_set(bind, 1, lean_box((uintptr_t)roots));
    obj result = sinter_meta_emit(decl, ctx->imports, runtime, lookup, (uintptr_t)arena, find, bind);
    if (lean_is_scalar(result)) {
        remember(ctx, decl, 0, 0);
        return NULL;
    }
    lean_object *out = lean_ctor_get(result, 0);
    lean_object *code = lean_ctor_get(out, 0);
    size_t n = lean_sarray_size(code);
    size_t body = lean_unbox(lean_ctor_get(out, 1));
    if (!body || body >= n || n > MAX_CODE_BYTES || n > MAX_ARENA_BYTES - arena->code_bytes) {
        lean_dec(result);
        return NULL;
    }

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
    arena->code_bytes += n;
    arena->images[arena->count++] = (struct image){base, n, *roots};
    *raw = base + body;
    remember(ctx, decl, (uintptr_t)*raw, (uintptr_t)base);
    return base;
}

static void *compile_pair(void *state, b_lean_obj_arg decl, void **raw) {
    struct root *roots = NULL;
    void *result = emit_image(state, decl, raw, &roots);
    if (!result) free_roots(roots);
    return result;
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
