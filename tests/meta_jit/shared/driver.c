// SPDX-License-Identifier: AGPL-3.0-only
// Exercise the plugin against the shared runtime without a patched interpreter.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <dlfcn.h>
#include <errno.h>
#include <sys/mman.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct sinter_meta_api_v1 {
    void *(*create)(void);
    void *(*compile)(void *, b_lean_obj_arg);
    void (*destroy)(void *);
};
struct sinter_meta_api_v2 {
    struct sinter_meta_api_v1 boxed;
    void *(*compile_pair)(void *, b_lean_obj_arg, void **);
};
static const struct sinter_meta_api_v2 *api;
LEAN_EXPORT void lean_register_sinter_meta_v2(const struct sinter_meta_api_v2 *a) { api = a; }
extern lean_obj_res initialize_sinter_meta_jit(uint8_t);

static void count_drop(void *data) { ++*(unsigned *)data; }
static void visit(void *data, b_lean_obj_arg f) { (void)data; (void)f; }

LEAN_EXPORT lean_obj_res sinter_test_shared(lean_obj_arg app, lean_obj_arg x, lean_obj_arg y) {
    Dl_info info;
    if (!dladdr(dlsym(RTLD_DEFAULT, "l_Lean_Expr_app___override"), &info) ||
        !strstr(info.dli_fname, "libleanshared")) abort();
    printf("app override supplied by %s\n", info.dli_fname);
    lean_object *r = initialize_sinter_meta_jit(1);
    if (!lean_io_result_is_ok(r)) return r;
    lean_dec(r);
    if (!api) abort();
    void *ctx = api->boxed.create();
    if (!ctx) abort();
    lean_object *(*fn)(lean_object *, lean_object *) = api->boxed.compile(ctx, app);
    if (!fn) abort();
    lean_dec(app);
    lean_object *out = fn(x, y);
    api->boxed.destroy(ctx);
    return lean_io_result_mk_ok(out);
}

typedef lean_object *obj;
static lean_external_class *cls;

// Keep one owner of each heap scalar box. After the owning adapter returns
// they must all be exclusive, including the values passed on the stack.
LEAN_EXPORT lean_obj_res sinter_test_boxes(lean_obj_arg pick) {
    void *ctx = api->boxed.create();
    if (!ctx) abort();
    void *boxed = api->boxed.compile(ctx, pick);
    if (!boxed) abort();
    lean_dec(pick);
    obj a[16];
    for (unsigned i = 0; i < 16; ++i) {
        a[i] = lean_box_uint64(UINT64_MAX - i);
        lean_inc(a[i]);
    }
    obj result = lean_apply_n(lean_alloc_closure(boxed, 16, 0), 16, a);
    if (lean_unbox_uint64(result) != UINT64_MAX - 15) abort();
    lean_dec(result);
    for (unsigned i = 0; i < 16; ++i) {
        if (!lean_is_exclusive(a[i])) abort();
        lean_dec(a[i]);
    }
    api->boxed.destroy(ctx);
    return lean_io_result_mk_ok(lean_box(0));
}

// A raw call borrows every object. Only the last slot gains an extra owner.
static void check_raw(void *raw) {
    typedef obj (*fn)(void *, obj, obj, obj, obj, obj, obj, obj, obj,
                      obj, obj, obj, obj, obj, obj, obj, obj);
    unsigned drops[16] = {0};
    obj a[16];
    for (unsigned i = 0; i < 16; ++i) a[i] = lean_alloc_external(cls, &drops[i]);
    obj result = ((fn)raw)(NULL, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7],
                          a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15]);
    if (result != a[15]) abort();
    for (unsigned i = 0; i < 16; ++i) {
        if (drops[i]) abort();
        lean_dec(a[i]);
        if (drops[i] != (i < 15)) abort();
    }
    lean_dec(result);
    if (drops[15] != 1) abort();
}

LEAN_EXPORT lean_obj_res sinter_test_escape(size_t n, size_t selected, lean_obj_arg pick,
        lean_obj_arg forward, lean_obj_arg capture) {
    if (!cls) cls = lean_register_external_class(count_drop, visit);
    void *ctx = api->boxed.create(), *raw = NULL;
    if (!ctx) abort();
    void *page = api->compile_pair(ctx, pick, &raw);
    if (!page || !raw) abort();
    if (n == 16) check_raw(raw);
    if (!api->boxed.compile(ctx, forward)) abort();
    obj (*make)(obj) = api->boxed.compile(ctx, capture);
    if (!make) abort();
    lean_dec(pick);
    lean_dec(forward);
    lean_dec(capture);

    unsigned captures = 0, drops[16] = {0};
    obj v = lean_alloc_external(cls, &captures);
    obj f = make(v);
    api->boxed.destroy(ctx);
    unsigned char resident;
    if (mincore(page, 1, &resident) != 0) abort();
    size_t fixed = n > 1;
    if (captures != !fixed) abort();

    // The first call shares the closure. The last consumes its final code pin.
    lean_inc(f);
    for (unsigned call = 1; call <= 2; ++call) {
        obj a[16];
        for (size_t j = fixed; j < n; ++j) a[j] = lean_alloc_external(cls, &drops[j]);
        obj expected = selected < fixed ? v : a[selected];
        obj result = lean_apply_n(f, n - fixed, a + fixed);
        if (result != expected) abort();
        for (size_t j = fixed; j < n; ++j)
            if (drops[j] != call - (j == selected)) abort();
        if (fixed && captures != (call == 2 && selected >= fixed)) abort();
        lean_dec(result);
        for (size_t j = fixed; j < n; ++j) if (drops[j] != call) abort();
    }
    if (captures != 1) abort();
    if (mincore(page, 1, &resident) != -1 || errno != ENOMEM) abort();
    printf("arity=%zu captures=%u supplied=%zu raw=%u\n", n, captures, 2*(n-fixed), n == 16 ? 16 : 0);
    return lean_io_result_mk_ok(lean_box(0));
}

// An unboxed nullary import is a data slot. Its caller explicitly acquires
// one owner in the IR and must leave the slot's reference intact.
LEAN_EXPORT obj l_testGlobal;

LEAN_EXPORT lean_obj_res sinter_test_payload(obj pack, obj read_double, obj read_single,
        obj literal, obj global) {
    void *ctx = api->boxed.create();
    if (!ctx) abort();
    l_testGlobal = lean_mk_string("data");
    obj (*make)(obj, obj, obj, obj, obj, obj) = api->boxed.compile(ctx, pack);
    obj (*get_double)(obj) = api->boxed.compile(ctx, read_double);
    obj (*get_single)(obj) = api->boxed.compile(ctx, read_single);
    obj (*string)(void) = api->boxed.compile(ctx, literal);
    obj (*load)(void) = api->boxed.compile(ctx, global);
    if (!make || !get_double || !get_single || !string || !load) abort();
    lean_dec(pack);
    lean_dec(read_double);
    lean_dec(read_single);
    lean_dec(literal);
    lean_dec(global);
    obj d = lean_box_float(-23.5), f = lean_box_float32(0.125f);
    lean_inc(d);
    lean_inc(f);
    obj v = make(lean_box_usize(SIZE_MAX), d, f, lean_box_uint32(0xdeadbeef),
                 lean_box(0x4567), lean_box(0xab));
    if (!lean_is_exclusive(d) || !lean_is_exclusive(f)) abort();
    lean_dec(d);
    lean_dec(f);
    if (lean_obj_tag(v) != 42 || lean_ctor_get_usize(v, 0) != SIZE_MAX ||
        lean_ctor_get_float(v, 8) != -23.5 || lean_ctor_get_float32(v, 16) != 0.125f ||
        lean_ctor_get_uint32(v, 20) != 0xdeadbeef || lean_ctor_get_uint16(v, 24) != 0x4567 ||
        lean_ctor_get_uint8(v, 26) != 0xab) abort();
    lean_inc(v);
    d = get_double(v);
    f = get_single(v);
    if (lean_unbox_float(d) != -23.5 || lean_unbox_float32(f) != 0.125f) abort();
    lean_dec(d);
    lean_dec(f);
    obj s = string(), t = string();
    obj g = load();
    if (g != l_testGlobal || lean_is_exclusive(g)) abort();
    lean_dec(g);
    api->boxed.destroy(ctx);
    if (!lean_is_exclusive(l_testGlobal)) abort();
    lean_dec(l_testGlobal);
    l_testGlobal = NULL;
    // After retirement the only two remaining owners are these results.
    if (s != t || lean_internal_get_rc(s) != -2) abort();
    if (lean_string_size(s) != 6 || memcmp(lean_string_cstr(s), "α\0β", 6) ||
        !lean_string_dec_eq(s, t)) abort();
    lean_dec(s);
    lean_dec(t);
    return lean_io_result_mk_ok(lean_box(0));
}

struct drop_mark { unsigned *order, digit; };
static void record_drop(void *data) {
    struct drop_mark *m = data;
    *m->order = 10 * *m->order + m->digit;
}

// The raw probes expose intermediate counts that an owning adapter would hide.
LEAN_EXPORT lean_obj_res sinter_test_rc(obj shared, obj test_tag, obj bump, obj drop,
                                      obj replace, obj discard, obj drop_both) {
    if (!cls) cls = lean_register_external_class(count_drop, visit);
    void *ctx = api->boxed.create(), *s, *t, *b, *d;
    if (!ctx || !api->compile_pair(ctx, shared, &s) || !api->compile_pair(ctx, test_tag, &t) ||
        !api->compile_pair(ctx, bump, &b) || !api->compile_pair(ctx, drop, &d)) abort();
    uint64_t (*is_shared)(void *, obj) = s, (*tag42)(void *, obj) = t;
    obj (*inc257)(void *, obj) = b;
    uint64_t (*dec1)(void *, obj) = d;
    obj (*swap)(obj, obj) = api->boxed.compile(ctx, replace);
    obj (*clear)(obj) = api->boxed.compile(ctx, discard);
    obj (*release)(obj, obj) = api->boxed.compile(ctx, drop_both);
    if (!s || !t || !b || !d || !swap || !clear || !release) abort();
    lean_dec(shared);
    lean_dec(test_tag);
    lean_dec(bump);
    lean_dec(drop);
    lean_dec(replace);
    lean_dec(discard);
    lean_dec(drop_both);

    // Exercise both sides of the paired tag test and observe release order.
    lean_external_class *ordered = lean_register_external_class(record_drop, visit);
    for (unsigned mask = 0; mask < 4; ++mask) {
        unsigned order = 0;
        struct drop_mark first = {&order, 1}, second = {&order, 2};
        obj a = (mask & 1) ? lean_alloc_external(ordered, &first) : lean_box(0);
        obj b = (mask & 2) ? lean_alloc_external(ordered, &second) : lean_box(1);
        if (mask & 2) lean_mark_mt(b);
        if (release(a, b) != lean_box(0) || order != (mask == 3 ? 12 : mask)) abort();
    }
    unsigned drops = 0;
    obj alias = lean_alloc_external(cls, &drops);
    lean_inc(alias);
    if (release(alias, alias) != lean_box(0) || drops != 1) abort();

    lean_object persistent = {.m_rc = 0, .m_tag = 42};
    obj frozen[] = {lean_box(42), &persistent};
    for (unsigned i = 0; i < 2; ++i) {
        obj x = frozen[i];
        if (!is_shared(NULL, x) || !tag42(NULL, x) || inc257(NULL, x) != x) abort();
        dec1(NULL, x);
    }
    if (persistent.m_rc != 0 || tag42(NULL, lean_box(43))) abort();
    for (int mt = 0; mt <= 1; ++mt) {
        unsigned drops = 0;
        obj x = lean_alloc_external(cls, &drops);
        if (mt) lean_mark_mt(x);
        if (is_shared(NULL, x) != mt || inc257(NULL, x) != x ||
            lean_internal_get_rc(x) != (mt ? -258 : 258)) abort();
        for (int i = 257; i >= 1; --i) {
            if (!is_shared(NULL, x)) abort();
            dec1(NULL, x);
            if (lean_internal_get_rc(x) != (mt ? -i : i) || drops) abort();
        }
        dec1(NULL, x);
        if (drops != 1) abort();
    }

    // Shared and MT inputs keep their original fields and tag. A unique
    // input must donate the allocation or safely release its cleared token.
    for (unsigned mode = 0; mode < 3; ++mode) {
        for (unsigned keep = 0; keep < 2; ++keep) {
            unsigned old = 0, fresh = 0;
            obj x = lean_alloc_ctor(7, 2, 0);
            lean_ctor_set(x, 0, lean_alloc_external(cls, &old));
            lean_ctor_set(x, 1, lean_alloc_external(cls, &old));
            if (mode == 2) lean_mark_mt(x);
            if (mode) lean_inc(x);
            if (tag42(NULL, x)) abort();
            if (keep) {
                obj y = swap(x, lean_alloc_external(cls, &fresh));
                if ((x == y) != (mode == 0) || !tag42(NULL, y) || is_shared(NULL, y) ||
                    lean_ctor_get(y, 0) != lean_box(0) || fresh) abort();
                lean_dec(y);
                if (fresh != 1) abort();
            } else if (clear(x) != lean_box(0)) abort();
            if (mode) {
                if (old || lean_obj_tag(x) != 7 || lean_internal_get_rc(x) != (mode == 2 ? -1 : 1))
                    abort();
                lean_dec(x);
            }
            if (old != 2) abort();
        }
    }
    api->boxed.destroy(ctx);
    puts("inline tags, RC, reset, reuse and discarded tokens passed");
    return lean_io_result_mk_ok(lean_box(0));
}

// Supply the same optional signature lookup used by the interpreter.
static obj active_signature;
LEAN_EXPORT obj lean_sinter_meta_signature(obj name) {
    bool found = active_signature && lean_name_eq(name, lean_ctor_get(active_signature, 0));
    lean_dec(name);
    if (!found) return lean_box(0);
    obj some = lean_alloc_ctor(1, 1, 0);
    lean_inc(active_signature);
    lean_ctor_set(some, 0, active_signature);
    return some;
}

LEAN_EXPORT double l_mixedDouble(uint64_t a, double b, uint64_t c, float d,
        uint64_t e, double f, uint64_t g, float h, uint64_t i, double j,
        uint64_t k, float l, double m, float n, uint64_t o, double p) {
    if (a != 1 || b != 2.5 || c != 3 || d != -4.5f || e != 5 || f != 6.5 ||
        g != 7 || h != 8.5f || i != 9 || j != 10.5 || k != 11 || l != 12.5f ||
        m != 13.5 || n != 14.5f || o != UINT64_MAX || p != -16.5) abort();
    return p + d;
}

LEAN_EXPORT float l_mixedSingle(float x) { return x; }

LEAN_EXPORT obj sinter_test_mixed(obj wide, obj target, obj narrow, obj single) {
    void *ctx = api->boxed.create(), *raw;
    if (!ctx || api->boxed.compile(ctx, wide)) abort();
    active_signature = target;
    void *boxed = api->boxed.compile(ctx, wide);
    if (!boxed) abort();
    obj args[] = {lean_box_uint64(1), lean_box_float(2.5), lean_box_uint64(3),
        lean_box_float32(-4.5f), lean_box_uint64(5), lean_box_float(6.5),
        lean_box_uint64(7), lean_box_float32(8.5f), lean_box_uint64(9),
        lean_box_float(10.5), lean_box_uint64(11), lean_box_float32(12.5f),
        lean_box_float(13.5), lean_box_float32(14.5f), lean_box_uint64(UINT64_MAX),
        lean_box_float(-16.5)};
    obj out = lean_apply_n(lean_alloc_closure(boxed, 16, 0), 16, args);
    if (lean_unbox_float(out) != -21.0) abort();
    lean_dec(out);
    active_signature = single;
    if (!api->compile_pair(ctx, narrow, &raw) || !raw) abort();
    uint64_t (*roundtrip)(void *, uint64_t) = raw;
    if (roundtrip(NULL, 0xffffffff7fc01234ULL) != 0x7fc01234 ||
        roundtrip(NULL, 0x80000000) != 0x80000000) abort();
    active_signature = NULL;
    lean_dec(wide);
    lean_dec(target);
    lean_dec(narrow);
    lean_dec(single);
    api->boxed.destroy(ctx);
    puts("mixed integer and SSE overflow, signed zero and NaN payload passed");
    return lean_io_result_mk_ok(lean_box(0));
}
