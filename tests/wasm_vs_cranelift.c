/* SPDX-License-Identifier: AGPL-3.0-only
 * Interleaved In-Process Benchmark: Mach Tier-2 (`AEGraph` + `checkNativeModuleX64`)
 * vs Wasmtime v52.0.1 Cranelift `-O3` (`WASMTIME_OPT_LEVEL_SPEED`) on real `#![no_std]`
 * Rust `wasm32-unknown-unknown +simd128,+tail-call` kernels!
 *
 * Compares under identical Spectre-v1-safe bounds-checked linear memory (`memory_reservation=0,
 * memory_guard_size=0` so neither runtime cheats with 4 GiB `SIGSEGV` virtual-memory guard pages):
 *   1. `blake3_simd.wasm`: 7-round SIMD128 `v128` BLAKE3 compression (`blake3_compress_many`)
 *   2. `flexbox_layout.wasm`: 7-arg SoA `f32x4` Flexbox row layout solver (`flexbox_solve_row`)
 *   3. `lz4_parser.wasm`: SIMD128 `i8x16_eq` + `i8x16_bitmask` delimiter scanner (`simd_count_delim`)
 */
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <wasm.h>
#include <wasmtime.h>

typedef struct {
    uint64_t base_ptr;
    uint64_t mask;
    uint64_t byte_len;
    uint64_t pad;
} SinterArenaHdr;

typedef uint64_t (*mach_b3_t)(SinterArenaHdr *arenas, uint64_t msg_off, uint64_t out_off, uint64_t n_blks);
typedef uint64_t (*mach_fb_t)(SinterArenaHdr *arenas, uint64_t b, uint64_t g, uint64_t mn, uint64_t mx,
                              uint64_t out, uint64_t cnt4, uint64_t cw_bits);
typedef uint64_t (*mach_dl_t)(SinterArenaHdr *arenas, uint64_t buf_off, uint64_t len, uint64_t needle);

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t f32_to_bits(float f) {
    uint32_t u;
    memcpy(&u, &f, 4);
    return u;
}

static uint8_t *read_all(const char *path, size_t *sz) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(1); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *buf = (uint8_t *)malloc((size_t)n);
    if (fread(buf, 1, (size_t)n, f) != (size_t)n) exit(1);
    fclose(f);
    *sz = (size_t)n;
    return buf;
}

typedef struct {
    wasmtime_store_t *store;
    wasmtime_context_t *ctx;
    wasmtime_instance_t inst;
    wasmtime_func_t func;
    wasmtime_memory_t mem;
} WtKernel;

static void wt_check(wasmtime_error_t *err, wasm_trap_t *trap, const char *where) {
    if (err) {
        wasm_byte_vec_t msg;
        wasmtime_error_message(err, &msg);
        fprintf(stderr, "wasmtime error at %s: %.*s\n", where, (int)msg.size, msg.data);
        exit(1);
    }
    if (trap) {
        wasm_byte_vec_t msg;
        wasm_trap_message(trap, &msg);
        fprintf(stderr, "wasmtime trap at %s: %.*s\n", where, (int)msg.size, msg.data);
        exit(1);
    }
}

static WtKernel load_wt_kernel(wasm_engine_t *engine, const char *wasm_path, const char *fn_name) {
    WtKernel k;
    memset(&k, 0, sizeof(k));
    size_t sz = 0;
    uint8_t *bytes = read_all(wasm_path, &sz);
    wasmtime_module_t *mod = NULL;
    wt_check(wasmtime_module_new(engine, bytes, sz, &mod), NULL, wasm_path);
    free(bytes);

    k.store = wasmtime_store_new(engine, NULL, NULL);
    k.ctx = wasmtime_store_context(k.store);
    wasm_trap_t *trap = NULL;
    wt_check(wasmtime_instance_new(k.ctx, mod, NULL, 0, &k.inst, &trap), trap, "instance_new");

    wasmtime_extern_t ext_fn, ext_mem;
    if (!wasmtime_instance_export_get(k.ctx, &k.inst, fn_name, strlen(fn_name), &ext_fn) ||
        ext_fn.kind != WASMTIME_EXTERN_FUNC) {
        fprintf(stderr, "missing export %s\n", fn_name);
        exit(1);
    }
    k.func = ext_fn.of.func;
    if (!wasmtime_instance_export_get(k.ctx, &k.inst, "memory", 6, &ext_mem) ||
        ext_mem.kind != WASMTIME_EXTERN_MEMORY) {
        fprintf(stderr, "missing memory export in %s\n", wasm_path);
        exit(1);
    }
    k.mem = ext_mem.of.memory;
    wasmtime_module_delete(mod);
    return k;
}

int main(int argc, char **argv) {
    if (argc < 7) {
        fprintf(stderr, "usage: %s <b3.wasm> <b3.so> <fb.wasm> <fb.so> <lz.wasm> <lz.so>\n", argv[0]);
        return 2;
    }

    /* Configure Wasmtime Cranelift `-O3` (`SPEED`) with deterministic NaNs + explicit bounds checks */
    wasm_config_t *cfg = wasm_config_new();
    wasmtime_config_wasm_simd_set(cfg, true);
    wasmtime_config_wasm_tail_call_set(cfg, true);
    wasmtime_config_cranelift_nan_canonicalization_set(cfg, true);
    wasmtime_config_cranelift_opt_level_set(cfg, WASMTIME_OPT_LEVEL_SPEED);
    wasmtime_config_memory_reservation_set(cfg, 0);
    wasmtime_config_memory_guard_size_set(cfg, 0);
    wasm_engine_t *engine = wasm_engine_new_with_config(cfg);

    WtKernel wt_b3 = load_wt_kernel(engine, argv[1], "blake3_compress_many");
    WtKernel wt_fb = load_wt_kernel(engine, argv[3], "flexbox_solve_row");
    WtKernel wt_lz = load_wt_kernel(engine, argv[5], "simd_count_delim");

    void *h_b3 = dlopen(argv[2], RTLD_NOW);
    void *h_fb = dlopen(argv[4], RTLD_NOW);
    void *h_lz = dlopen(argv[6], RTLD_NOW);
    if (!h_b3 || !h_fb || !h_lz) { fprintf(stderr, "dlopen: %s\n", dlerror()); return 1; }

    mach_b3_t m_b3 = (mach_b3_t)dlsym(h_b3, "blake3_compress_many");
    mach_fb_t m_fb = (mach_fb_t)dlsym(h_fb, "flexbox_solve_row");
    mach_dl_t m_dl = (mach_dl_t)dlsym(h_lz, "simd_count_delim");

    /* Allocate Mach 1 MiB (16 Wasm pages) masked arena + 16 B SIMD guard tail */
    size_t arena_cap = 1048576;
    uint8_t *m_mem = (uint8_t *)calloc(1, arena_cap + 4096 + 32);
    SinterArenaHdr m_arenas[2] = {
        { (uint64_t)(uintptr_t)m_mem, arena_cap - 1, arena_cap, 0 },
        { (uint64_t)(uintptr_t)(m_mem + arena_cap + 16), 4095ULL, 4096ULL, 0 }
    };

    /* Grow Wasmtime memories to 16 pages so test data fits identically */
    uint64_t prev_pages = 0;
    wt_check(wasmtime_memory_grow(wt_b3.ctx, &wt_b3.mem, 16, &prev_pages), NULL, "grow b3");
    wt_check(wasmtime_memory_grow(wt_fb.ctx, &wt_fb.mem, 16, &prev_pages), NULL, "grow fb");
    wt_check(wasmtime_memory_grow(wt_lz.ctx, &wt_lz.mem, 16, &prev_pages), NULL, "grow lz");

    /* 1. BLAKE3 SIMD128: 64 blocks (4 KiB per call), 5,000 interleaved iterations */
    uint8_t *wt_b3_ptr = wasmtime_memory_data(wt_b3.ctx, &wt_b3.mem);
    for (size_t i = 0; i < 64 * 64; i++) {
        uint8_t b = (uint8_t)(i * 13 + 5);
        m_mem[i] = b;
        wt_b3_ptr[i] = b;
    }
    {
        wasmtime_val_t args[3] = {
            { .kind = WASMTIME_I32, .of.i32 = 0 },
            { .kind = WASMTIME_I32, .of.i32 = 8192 },
            { .kind = WASMTIME_I32, .of.i32 = 64 }
        };
        wasmtime_val_t ret;
        wasm_trap_t *trap = NULL;
        wt_check(wasmtime_func_call(wt_b3.ctx, &wt_b3.func, args, 3, &ret, 1, &trap), trap, "b3 warmup");
        uint64_t m_ret = m_b3(m_arenas, 0, 8192, 64);
        if ((uint64_t)ret.of.i64 != m_ret) {
            fprintf(stderr, "BLAKE3 output mismatch vs Wasmtime: wt=0x%llx mach=0x%llx\n",
                    (unsigned long long)ret.of.i64, (unsigned long long)m_ret);
            return 1;
        }
        uint64_t ns_mach = 0, ns_wt = 0, sink = 0;
        const int rounds = 10, batch = 500;
        for (int r = 0; r < rounds; r++) {
            uint64_t t0 = now_ns();
            for (int i = 0; i < batch; i++) sink ^= m_b3(m_arenas, 0, 8192, 64);
            ns_mach += now_ns() - t0;

            uint64_t t1 = now_ns();
            for (int i = 0; i < batch; i++) {
                wasmtime_func_call(wt_b3.ctx, &wt_b3.func, args, 3, &ret, 1, &trap);
                sink ^= (uint64_t)ret.of.i64;
            }
            ns_wt += now_ns() - t1;
        }
        double total_calls = (double)(rounds * batch);
        printf("BENCH_BLAKE3_4KB  mach_ns=%.1f cranelift_o3_ns=%.1f ratio_mach_over_cranelift=%.3fx (sink=0x%llx)\n",
               (double)ns_mach / total_calls, (double)ns_wt / total_calls,
               (double)ns_mach / (double)ns_wt, (unsigned long long)sink);
    }

    /* 2. Flexbox SoA `f32x4`: 1,024 flex items (`count4 = 256`), 10,000 interleaved iterations */
    uint8_t *wt_fb_ptr = wasmtime_memory_data(wt_fb.ctx, &wt_fb.mem);
    for (size_t i = 0; i < 1024; i++) {
        float b = 20.0f + (float)(i & 15);
        float g = (float)((i & 3) + 1);
        float mn = 10.0f;
        float mx = 120.0f;
        memcpy(m_mem + 16384 + i * 4, &b, 4);
        memcpy(m_mem + 20480 + i * 4, &g, 4);
        memcpy(m_mem + 24576 + i * 4, &mn, 4);
        memcpy(m_mem + 28672 + i * 4, &mx, 4);
    }
    memcpy(wt_fb_ptr + 16384, m_mem + 16384, 16384);
    {
        uint32_t cw = f32_to_bits(50000.0f);
        wasmtime_val_t args[7] = {
            { .kind = WASMTIME_I32, .of.i32 = 16384 },
            { .kind = WASMTIME_I32, .of.i32 = 20480 },
            { .kind = WASMTIME_I32, .of.i32 = 24576 },
            { .kind = WASMTIME_I32, .of.i32 = 28672 },
            { .kind = WASMTIME_I32, .of.i32 = 32768 },
            { .kind = WASMTIME_I32, .of.i32 = 256 },
            { .kind = WASMTIME_I32, .of.i32 = (int32_t)cw }
        };
        wasmtime_val_t ret;
        wasm_trap_t *trap = NULL;
        wt_check(wasmtime_func_call(wt_fb.ctx, &wt_fb.func, args, 7, &ret, 1, &trap), trap, "fb warmup");
        uint32_t m_ret = (uint32_t)m_fb(m_arenas, 16384, 20480, 24576, 28672, 32768, 256, cw);
        if ((uint32_t)ret.of.i32 != m_ret) {
            fprintf(stderr, "Flexbox output mismatch vs Wasmtime: wt=0x%08x mach=0x%08x\n",
                    (uint32_t)ret.of.i32, m_ret);
            return 1;
        }
        uint64_t ns_mach = 0, ns_wt = 0, sink = 0;
        const int rounds = 10, batch = 1000;
        for (int r = 0; r < rounds; r++) {
            uint64_t t0 = now_ns();
            for (int i = 0; i < batch; i++)
                sink ^= m_fb(m_arenas, 16384, 20480, 24576, 28672, 32768, 256, cw);
            ns_mach += now_ns() - t0;

            uint64_t t1 = now_ns();
            for (int i = 0; i < batch; i++) {
                wasmtime_func_call(wt_fb.ctx, &wt_fb.func, args, 7, &ret, 1, &trap);
                sink ^= (uint32_t)ret.of.i32;
            }
            ns_wt += now_ns() - t1;
        }
        double total_calls = (double)(rounds * batch);
        printf("BENCH_FLEXBOX_1K  mach_ns=%.1f cranelift_o3_ns=%.1f ratio_mach_over_cranelift=%.3fx (bits=0x%08x)\n",
               (double)ns_mach / total_calls, (double)ns_wt / total_calls,
               (double)ns_mach / (double)ns_wt, m_ret);
    }

    /* 3. LZ4 / Delimiter Bitmask Scanner (`i8x16_eq` + `i8x16_bitmask` + `popcnt`): 16 KiB buffer, 10,000 calls */
    uint8_t *wt_lz_ptr = wasmtime_memory_data(wt_lz.ctx, &wt_lz.mem);
    for (size_t i = 0; i < 16384; i++) {
        uint8_t ch = ((i % 11) == 0) ? (uint8_t)',' : (uint8_t)('a' + (i % 26));
        m_mem[65536 + i] = ch;
        wt_lz_ptr[65536 + i] = ch;
    }
    {
        wasmtime_val_t args[3] = {
            { .kind = WASMTIME_I32, .of.i32 = 65536 },
            { .kind = WASMTIME_I32, .of.i32 = 16384 },
            { .kind = WASMTIME_I32, .of.i32 = ',' }
        };
        wasmtime_val_t ret;
        wasm_trap_t *trap = NULL;
        wt_check(wasmtime_func_call(wt_lz.ctx, &wt_lz.func, args, 3, &ret, 1, &trap), trap, "lz warmup");
        uint32_t m_ret = (uint32_t)m_dl(m_arenas, 65536, 16384, ',');
        if ((uint32_t)ret.of.i32 != m_ret) {
            fprintf(stderr, "LZ4 scanner mismatch vs Wasmtime: wt=%u mach=%u\n", (uint32_t)ret.of.i32, m_ret);
            return 1;
        }
        uint64_t ns_mach = 0, ns_wt = 0, sink = 0;
        const int rounds = 10, batch = 1000;
        for (int r = 0; r < rounds; r++) {
            uint64_t t0 = now_ns();
            for (int i = 0; i < batch; i++) sink ^= m_dl(m_arenas, 65536, 16384, ',');
            ns_mach += now_ns() - t0;

            uint64_t t1 = now_ns();
            for (int i = 0; i < batch; i++) {
                wasmtime_func_call(wt_lz.ctx, &wt_lz.func, args, 3, &ret, 1, &trap);
                sink ^= (uint32_t)ret.of.i32;
            }
            ns_wt += now_ns() - t1;
        }
        double total_calls = (double)(rounds * batch);
        printf("BENCH_LZ4_SCAN16K mach_ns=%.1f cranelift_o3_ns=%.1f ratio_mach_over_cranelift=%.3fx (count=%u)\n",
               (double)ns_mach / total_calls, (double)ns_wt / total_calls,
               (double)ns_mach / (double)ns_wt, m_ret);
    }

    free(m_mem);
    return 0;
}
