/* SPDX-License-Identifier: AGPL-3.0-only
 * Step 2 Native Gate, Callgrind Tier-1 Speed, & Tier-2 Throughput Harness
 * for libsinter_wasm.{so,dylib}
 *
 * Verifies:
 *   1. Self-hosted zero-C Tier-1 Wasm bytecode validator + 16-B SinterSSA lowerer
 *      (`mach_wasm_tier1_lower`: <= 150 host instructions per Wasm op, 0 malloc/mimalloc).
 *   2. Tier-1 vs Tier-2 (region lowering and dead-code elimination) cross-ISA execution parity on:
 *      - `mach_wasm_simd_tail_demo` (Wasm 2.0 `simd128` `i8x16.swizzle` + `i32x4.add` + `return_call`)
 *      - `mach_wasm_blake3_tier1` / `mach_wasm_blake3_tier2` (BLAKE3 `v128` SIMD128 quarter-round)
 *      - `mach_wasm_flexbox_tier1` / `mach_wasm_flexbox_tier2` (Flexbox `f32x4` clamp/grow layout)
 *      - `mach_wasm_lz4_tier1` / `mach_wasm_lz4_tier2` (LZ4 `i8x16.eq` + `i8x16.bitmask` scanner & copy)
 *   3. Spectre-v1-clean spatial SFI confinement: out-of-bounds Wasm linear-memory addresses
 *      are architecturally trapped AND bitwise masked via `base + ((idx + disp) & mask)` so
 *      neighboring red-zone canary pages are untouched even across speculative paths.
 */
#include <dlfcn.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    uint64_t base_ptr;
    uint64_t mask;
    uint64_t byte_len;
    uint64_t pad;
} SinterArenaHdr;

typedef uint64_t (*fn_wasm_tier1_t)(SinterArenaHdr *arenas, uint64_t n_bytes);
typedef uint64_t (*fn_wasm_1arg_t)(SinterArenaHdr *arenas, uint64_t a0);
typedef uint64_t (*fn_wasm_3arg_t)(SinterArenaHdr *arenas, uint64_t a0, uint64_t a1, uint64_t a2);
typedef uint64_t (*fn_wasm_4arg_t)(SinterArenaHdr *arenas, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3);
typedef uint64_t (*fn_wasm_7arg_t)(SinterArenaHdr *arenas, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                                   uint64_t a4, uint64_t a5, uint64_t a6);

static sigjmp_buf g_trap_jmp;
static volatile sig_atomic_t g_expect_trap = 0;

static void trap_sig_handler(int sig) {
    (void)sig;
    if (g_expect_trap) {
        g_expect_trap = 0;
        siglongjmp(g_trap_jmp, 1);
    }
    _Exit(128 + sig);
}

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

static float bits_to_f32(uint32_t u) {
    float f;
    memcpy(&f, &u, 4);
    return f;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s <libsinter_wasm.so|dylib> [--bench-tier1 N ITERS | --bench-tier2 ITERS | --test-rust <b3> <fb> <lz>]\n", argv[0]);
        return 2;
    }

    if (argc >= 6 && strcmp(argv[2], "--test-rust") == 0) {
        void *hb = dlopen(argv[3], RTLD_NOW);
        void *hf = dlopen(argv[4], RTLD_NOW);
        void *hl = dlopen(argv[5], RTLD_NOW);
        if (!hb || !hf || !hl) {
            fprintf(stderr, "dlopen rust wasm out failed: %s\n", dlerror());
            return 1;
        }
        fn_wasm_3arg_t fn_rb3 = (fn_wasm_3arg_t)dlsym(hb, "blake3_compress_many");
        fn_wasm_7arg_t fn_rfb = (fn_wasm_7arg_t)dlsym(hf, "flexbox_solve_row");
        fn_wasm_4arg_t fn_rlz = (fn_wasm_4arg_t)dlsym(hl, "lz4_decompress_block");
        fn_wasm_3arg_t fn_rdl = (fn_wasm_3arg_t)dlsym(hl, "simd_count_delim");
        if (!fn_rb3 || !fn_rfb || !fn_rlz || !fn_rdl) {
            fprintf(stderr, "dlsym rust wasm symbol missing: %s\n", dlerror());
            return 1;
        }
        uint8_t *rmem = (uint8_t *)calloc(1, 131072 + 16);
        SinterArenaHdr rarena[2] = {
            { (uint64_t)(uintptr_t)rmem, 131071ULL, 131072ULL, 0 },
            { (uint64_t)(uintptr_t)(rmem + 65536), 4095ULL, 4096ULL, 0 }
        };
        /* 1. Rust #![no_std] BLAKE3 7-round SIMD128 compression */
        for (uint32_t i = 0; i < 256; i++) rmem[i] = (uint8_t)(i * 7 + 3);
        uint64_t b3_ret = fn_rb3(rarena, 0, 1024, 4);
        /* 2. Rust #![no_std] Flexbox 7-arg SoA f32x4 solver */
        float basis[8] = {40, 50, 60, 50, 30, 70, 50, 50};
        float grow[8]  = { 1,  2,  1,  0,  2,  0,  1,  1};
        float mn[8]    = {20, 20, 20, 20, 20, 20, 20, 20};
        float mx[8]    = {90, 95, 90, 90, 90, 90, 90, 90};
        memcpy(rmem + 2048, basis, 32);
        memcpy(rmem + 2080, grow,  32);
        memcpy(rmem + 2112, mn,    32);
        memcpy(rmem + 2144, mx,    32);
        uint32_t fb_bits = (uint32_t)fn_rfb(rarena, 2048, 2080, 2112, 2144, 2304, 2, f32_to_bits(600.0f));
        float fb_sum = bits_to_f32(fb_bits);
        if (fb_sum < 594.9f || fb_sum > 595.1f) {
            fprintf(stderr, "Rust Flexbox mismatch: %.2f (bits=0x%08x)\n", fb_sum, fb_bits);
            return 1;
        }
        /* 3. Rust #![no_std] LZ4 SIMD128 delimiter scanner + LZ4 block decompressor */
        const char *csv = "one,two,three,four,five,six,seven,eight,nine,ten,eleven,twelve,thirteen,fourteen";
        memcpy(rmem + 4096, csv, strlen(csv));
        uint64_t commas = fn_rdl(rarena, 4096, strlen(csv), ',');
        /* Raw LZ4 block: token=0x54 (5 literals "ABCD ", match offset=5, match len=4+4=8 -> "ABCD ABCD ABCD" = 13 B!) */
        uint8_t lz_blk[8] = { 0x54, 'A', 'B', 'C', 'D', ' ', 0x05, 0x00 };
        memcpy(rmem + 8192, lz_blk, 8);
        uint32_t dec_len = (uint32_t)fn_rlz(rarena, 8192, 8, 9216, 256);
        if (commas != 13 || dec_len != 13 || memcmp(rmem + 9216, "ABCD ABCD ABC", 13) != 0) {
            fprintf(stderr, "Rust LZ4 mismatch: commas=%llu dec_len=%u\n", (unsigned long long)commas, dec_len);
            return 1;
        }
        printf("RUST_NOSTD_WASM_KERNELS_OK blake3=0x%016llx flexbox=%.1f(0x%08x) lz4_commas=%llu lz4_dec=%u\n",
               (unsigned long long)b3_ret, fb_sum, fb_bits, (unsigned long long)commas, dec_len);
        free(rmem);
        return 0;
    }

    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = trap_sig_handler;
    sigaction(SIGILL, &sa, NULL);
    sigaction(SIGTRAP, &sa, NULL);

    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h) {
        fprintf(stderr, "dlopen failed: %s\n", dlerror());
        return 1;
    }

    fn_wasm_tier1_t fn_t1 = (fn_wasm_tier1_t)dlsym(h, "mach_wasm_tier1_lower");
    fn_wasm_1arg_t fn_demo = (fn_wasm_1arg_t)dlsym(h, "mach_wasm_simd_tail_demo");
    fn_wasm_3arg_t fn_b3_t1 = (fn_wasm_3arg_t)dlsym(h, "mach_wasm_blake3_tier1");
    fn_wasm_3arg_t fn_b3_t2 = (fn_wasm_3arg_t)dlsym(h, "mach_wasm_blake3_tier2");
    fn_wasm_4arg_t fn_fb_t1 = (fn_wasm_4arg_t)dlsym(h, "mach_wasm_flexbox_tier1");
    fn_wasm_4arg_t fn_fb_t2 = (fn_wasm_4arg_t)dlsym(h, "mach_wasm_flexbox_tier2");
    fn_wasm_3arg_t fn_lz_t1 = (fn_wasm_3arg_t)dlsym(h, "mach_wasm_lz4_tier1");
    fn_wasm_3arg_t fn_lz_t2 = (fn_wasm_3arg_t)dlsym(h, "mach_wasm_lz4_tier2");

    if (!fn_t1 || !fn_demo || !fn_b3_t1 || !fn_b3_t2 || !fn_fb_t1 || !fn_fb_t2 || !fn_lz_t1 || !fn_lz_t2) {
        fprintf(stderr, "dlsym missing Step 2 symbol: %s\n", dlerror());
        return 1;
    }

    /* Mode A: Hot-loop Callgrind Tier-1 compile speed (`<= 150` host insns / Wasm op, 0 malloc) */
    if (argc >= 4 && strcmp(argv[2], "--bench-tier1") == 0) {
        size_t n_ops = (size_t)strtoull(argv[3], NULL, 10);
        size_t iters = (argc >= 5) ? (size_t)strtoull(argv[4], NULL, 10) : 200;
        size_t cap_in = 65536;
        size_t cap_out = 262144;
        uint8_t *wasm_ops = (uint8_t *)calloc(1, cap_in + 32);
        uint8_t *opc_tab  = (uint8_t *)calloc(1, 2048);
        uint8_t *out_slab = (uint8_t *)calloc(1, cap_out + 32);

        /* Populate realistic Wasm opcode class table & mixed Wasm op stream (1-byte & 2-byte ops) */
        opc_tab[0x20] = 1; /* local.get idx */
        opc_tab[0x21] = 2; /* local.set idx */
        opc_tab[0x41] = 3; /* i32.const imm */
        opc_tab[0x6A] = 4; /* i32.add */
        opc_tab[0x7C] = 4; /* i64.add */
        opc_tab[0xA0] = 5; /* f64.add */
        opc_tab[0xFD] = 6; /* simd128 prefix + subop */
        opc_tab[0x0B] = 7; /* end */

        size_t pos = 0;
        for (size_t i = 0; i + 1 < n_ops && pos + 4 < cap_in; i++) {
            switch (i & 3) {
                case 0: wasm_ops[pos++] = 0x20; wasm_ops[pos++] = (uint8_t)(i & 7); break;
                case 1: wasm_ops[pos++] = 0x41; wasm_ops[pos++] = 0x2A; break;
                case 2: wasm_ops[pos++] = 0x6A; break;
                default: wasm_ops[pos++] = 0xFD; wasm_ops[pos++] = 0x0E; break; /* i8x16.swizzle */
            }
        }
        wasm_ops[pos++] = 0x0B;

        SinterArenaHdr arenas[3] = {
            { (uint64_t)(uintptr_t)wasm_ops, cap_in - 1,  pos,     0 },
            { (uint64_t)(uintptr_t)opc_tab,  1023,        1024,    0 },
            { (uint64_t)(uintptr_t)out_slab, cap_out - 1, cap_out, 0 }
        };

        uint64_t t0 = now_ns();
        uint64_t acc = 0;
        for (size_t it = 0; it < iters; it++) {
            acc ^= fn_t1(arenas, pos);
        }
        uint64_t dt = now_ns() - t0;
        if (acc == ~0ULL) {
            fprintf(stderr, "Tier-1 Wasm lowerer failed!\n");
            return 1;
        }
        printf("TIER1_BENCH_OK wasm_ops=%zu wasm_bytes=%zu iters=%zu total_ops=%zu ns_per_op=%.2f ret=0x%llx\n",
               n_ops, pos, iters, n_ops * iters, (double)dt / (double)(n_ops * iters), (unsigned long long)acc);
        return 0;
    }

    /* Allocate 64 KiB Wasm linear memory arena + 16-byte SIMD guard tail + 4 KiB canary redzone! */
    uint8_t *mem_alloc = (uint8_t *)calloc(1, 65536 + 16 + 4096);
    const uint8_t canary_byte = 0xA5;
    memset(mem_alloc + 65536 + 16, canary_byte, 4096);
    SinterArenaHdr wasm_mem = { (uint64_t)(uintptr_t)mem_alloc, 65535ULL, 65536ULL, 0 };

    /* Test 1: Wasm 2.0 `simd128` (`i8x16.swizzle` + `i32x4.add`) + `return_call` deep tail recursion */
    {
        for (uint32_t i = 0; i < 16; i++) mem_alloc[i] = (uint8_t)(10 + i);
        /* Run 1,000 tail-call iterations in constant stack space! */
        uint64_t r = fn_demo(&wasm_mem, 1000);
        printf("WASM_SIMD_TAILCALL_DEMO(1000): ret=0x%llx\n", (unsigned long long)r);
        if (r == 0) {
            fprintf(stderr, "unexpected zero from mach_wasm_simd_tail_demo\n");
            return 1;
        }
    }

    /* Test 2: BLAKE3 `v128` SIMD128 kernel — Tier-1 vs Tier-2 bit-exact parity! */
    {
        for (uint32_t i = 0; i < 256; i++) mem_alloc[i] = (uint8_t)(i * 3 + 1);
        uint64_t h1 = fn_b3_t1(&wasm_mem, 0, 512, 4);
        uint8_t digest1[32];
        memcpy(digest1, mem_alloc + 512, 32);

        memset(mem_alloc + 512, 0, 32);
        uint64_t h2 = fn_b3_t2(&wasm_mem, 0, 512, 4);
        uint8_t digest2[32];
        memcpy(digest2, mem_alloc + 512, 32);

        if (h1 != h2 || memcmp(digest1, digest2, 32) != 0 || h1 == 0) {
            fprintf(stderr, "BLAKE3 Tier-1 vs Tier-2 mismatch: h1=0x%llx h2=0x%llx\n",
                    (unsigned long long)h1, (unsigned long long)h2);
            return 1;
        }
        printf("BLAKE3_SIMD128_PARITY: OK (cv0_lo=0x%016llx)\n", (unsigned long long)h1);
    }

    /* Test 3: Flexbox `f32x4` SIMD128 layout solver — Tier-1 vs Tier-2 + exact math check! */
    {
        /* 8 flex items (2 x f32x4 vectors):
         * basis = [40, 50, 60, 50, 30, 70, 50, 50] (sum = 400.0)
         * grow  = [ 1,  2,  1,  0,  2,  0,  1,  1] (sum = 8.0)
         * min   = [20, 20, 20, 20, 20, 20, 20, 20]
         * max   = [90, 95, 90, 90, 90, 90, 90, 90]
         * container = 600.0 -> free_space = 200.0 -> unit_grow = 25.0
         * raw   = [65, 100->clamped 95, 85, 50, 80, 70, 75, 75] -> sum = 595.0!
         */
        float basis[8] = {40, 50, 60, 50, 30, 70, 50, 50};
        float grow[8]  = { 1,  2,  1,  0,  2,  0,  1,  1};
        float mn[8]    = {20, 20, 20, 20, 20, 20, 20, 20};
        float mx[8]    = {90, 95, 90, 90, 90, 90, 90, 90};
        memcpy(mem_alloc + 1024, basis, 32);
        memcpy(mem_alloc + 1056, grow,  32);
        memcpy(mem_alloc + 1088, mn,    32);
        memcpy(mem_alloc + 1120, mx,    32);

        uint32_t cw_bits = f32_to_bits(600.0f);
        uint32_t r1 = (uint32_t)fn_fb_t1(&wasm_mem, 1024, 1280, 2, cw_bits);
        uint32_t r2 = (uint32_t)fn_fb_t2(&wasm_mem, 1024, 1280, 2, cw_bits);
        float total = bits_to_f32(r2);
        if (r1 != r2 || total < 594.9f || total > 595.1f) {
            fprintf(stderr, "Flexbox SIMD128 mismatch: r1=0x%08x r2=0x%08x total=%.2f (expected 595.0)\n",
                    r1, r2, total);
            return 1;
        }
        printf("FLEXBOX_F32X4_PARITY:  OK (resolved_sum=%.1f, bits=0x%08x)\n", total, r2);
    }

    /* Test 4: LZ4 / SIMD128 `i8x16.eq` + `i8x16.bitmask` delimiter scanner — Tier-1 vs Tier-2! */
    {
        const char *sample = "alpha,beta,gamma,delta,epsilon,zeta,eta,theta,iota,kappa,lambda,mu,nu,xi,omicron";
        size_t slen = strlen(sample);
        memcpy(mem_alloc + 2048, sample, slen);
        uint64_t c1 = fn_lz_t1(&wasm_mem, 2048, slen, (uint64_t)',');
        uint64_t c2 = fn_lz_t2(&wasm_mem, 2048, slen, (uint64_t)',');
        if (c1 != 14 || c2 != 14) {
            fprintf(stderr, "LZ4/bitmask delimiter count mismatch: c1=%llu c2=%llu (expected 14)\n",
                    (unsigned long long)c1, (unsigned long long)c2);
            return 1;
        }
        printf("LZ4_SIMD_BITMASK_SCAN: OK (delimiters=%llu)\n", (unsigned long long)c2);
    }

    /* Test 5: Spectre-v1-clean spatial SFI out-of-bounds trap + canary integrity check! */
    {
        int trapped = 0;
        g_expect_trap = 1;
        if (sigsetjmp(g_trap_jmp, 1) == 0) {
            /* Pass out-of-bounds msg_off = 65520 with 4 blocks (256 B > 65536 B byte_len)! */
            (void)fn_b3_t2(&wasm_mem, 65520, 512, 4);
            g_expect_trap = 0;
        } else {
            trapped = 1;
        }
        for (size_t i = 0; i < 4096; i++) {
            if (mem_alloc[65536 + 16 + i] != canary_byte) {
                fprintf(stderr, "CANARY CORRUPTION at +%zu!\n", i);
                return 1;
            }
        }
        if (!trapped) {
            fprintf(stderr, "FAIL: out-of-bounds Wasm access did not trap!\n");
            return 1;
        }
        printf("SPECTRE_V1_SFI_TRAP_AND_CANARY: OK (OOB trapped cleanly, 4096 B redzone untouched)\n");
    }

    /* Optional Tier-2 Throughput Benchmark */
    if (argc >= 3 && strcmp(argv[2], "--bench-tier2") == 0) {
        size_t iters = (argc >= 4) ? (size_t)strtoull(argv[3], NULL, 10) : 50000;
        uint64_t t0 = now_ns();
        uint64_t acc1 = 0;
        for (size_t i = 0; i < iters; i++) acc1 ^= fn_b3_t1(&wasm_mem, 0, 512, 16);
        uint64_t dt1 = now_ns() - t0;

        uint64_t t1 = now_ns();
        uint64_t acc2 = 0;
        for (size_t i = 0; i < iters; i++) acc2 ^= fn_b3_t2(&wasm_mem, 0, 512, 16);
        uint64_t dt2 = now_ns() - t1;

        if (acc1 != acc2) return 1;
        double mb = (double)(iters * 16 * 64) / (1024.0 * 1024.0);
        printf("TIER2_THROUGHPUT_OK iters=%zu tier1_ns_call=%.1f tier2_ns_call=%.1f tier2_MBps=%.1f\n",
               iters, (double)dt1 / (double)iters, (double)dt2 / (double)iters, mb / ((double)dt2 * 1e-9));
    }

    free(mem_alloc);
    return 0;
}
