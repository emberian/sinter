// SPDX-License-Identifier: AGPL-3.0-only
// Exercise the plugin against the shared runtime without a patched interpreter.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct sinter_meta_api_v1 {
    void *(*create)(void);
    void *(*compile)(void *, b_lean_obj_arg);
    void (*destroy)(void *);
};
static const struct sinter_meta_api_v1 *api;
LEAN_EXPORT void lean_register_sinter_meta_v1(const struct sinter_meta_api_v1 *a) { api = a; }
extern lean_obj_res initialize_sinter_meta_jit(uint8_t);

static void count_drop(void *data) { ++*(unsigned *)data; }
static void visit(void *data, b_lean_obj_arg f) { (void)data; (void)f; }

LEAN_EXPORT lean_obj_res sinter_test_shared(lean_obj_arg app, lean_obj_arg pick,
        lean_obj_arg capture, lean_obj_arg x, lean_obj_arg y) {
    Dl_info info;
    if (!dladdr(dlsym(RTLD_DEFAULT, "l_Lean_Expr_app___override"), &info) ||
        !strstr(info.dli_fname, "libleanshared")) abort();
    printf("app override supplied by %s\n", info.dli_fname);
    lean_object *r = initialize_sinter_meta_jit(1);
    if (!lean_io_result_is_ok(r)) return r;
    lean_dec(r);
    if (!api) abort();
    void *ctx = api->create();
    if (!ctx) abort();
    lean_object *(*fn)(lean_object *, lean_object *) = api->compile(ctx, app);
    if (!fn || !api->compile(ctx, pick)) abort();
    lean_object *(*make)(lean_object *) = api->compile(ctx, capture);
    if (!make) abort();
    lean_dec(app);
    lean_dec(pick);
    lean_dec(capture);
    lean_object *out = fn(x, y);

    unsigned captures = 0, args = 0;
    lean_external_class *cls = lean_register_external_class(count_drop, visit);
    lean_object *v = lean_alloc_external(cls, &captures);
    lean_object *f = make(v);
    api->destroy(ctx);

    // First call shares the closure. The last consumes the final code pin.
    lean_inc(f);
    for (unsigned i = 1; i <= 2; ++i) {
        lean_object *result = lean_apply_4(f, lean_alloc_external(cls, &args),
            lean_alloc_external(cls, &args), lean_alloc_external(cls, &args),
            lean_alloc_external(cls, &args));
        if (result != v || captures != 0 || args != 4*i) abort();
        lean_dec(result);
    }
    if (captures != 1) abort();
    return lean_io_result_mk_ok(out);
}
