/* SPDX-License-Identifier: AGPL-3.0-only
 * Step 1 Native Gate & Callgrind Harness for libsinter_sbpf.{so,dylib}
 *
 * Tests BOTH self-hosted SinterSSA passes compiled into standalone zero-C native code:
 *   1. `mach_sbpf_verify_lower` across the 196+ ELF corpus (`/srv/ws/fixtures/corpus-elf`) +
 *      malformed bytecode negative tests + hot-loop Callgrind instruction-per-slot measurement.
 *   2. `mach_flat_emit_x64` self-hosting test: emits native x86-64 machine code from a 16B/op
 *      `SinterSSA` `opsSlab`, maps it `PROT_READ | PROT_EXEC` (W^X), and executes it natively!
 */
#include <dlfcn.h>
#include <dirent.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>

typedef struct {
    uint64_t base_ptr;
    uint64_t mask;
    uint64_t byte_len;
    uint64_t pad;
} SinterArenaHdr;

typedef uint64_t (*fn_verify_lower_t)(SinterArenaHdr *arenas, uint64_t n_slots, uint64_t ver_flags, uint64_t entry_pc);
typedef uint64_t (*fn_flat_emit_x64_t)(SinterArenaHdr *arenas, uint64_t n_ops);

static uint64_t next_pow2(uint64_t n) {
    uint64_t p = 64;
    while (p < n) p <<= 1;
    return p;
}

static uint16_t rd16(const uint8_t *b, size_t off) {
    uint16_t v;
    memcpy(&v, b + off, 2);
    return v;
}
static uint32_t rd32(const uint8_t *b, size_t off) {
    uint32_t v;
    memcpy(&v, b + off, 4);
    return v;
}
static uint64_t rd64(const uint8_t *b, size_t off) {
    uint64_t v;
    memcpy(&v, b + off, 8);
    return v;
}

/* Extract `.text` bytecode + sBPF version + entryPc from an sBPF ELF64 file. */
static int extract_sbpf_text(const uint8_t *elf, size_t elf_len,
                             const uint8_t **out_text, size_t *out_len,
                             uint32_t *out_ver, uint64_t *out_entry_pc) {
    if (elf_len < 64 || memcmp(elf, "\x7f" "ELF\x02\x01", 6) != 0) return -1;
    uint32_t e_flags = rd32(elf, 48);
    uint64_t e_entry = rd64(elf, 24);
    uint64_t e_phoff = rd64(elf, 32);
    uint16_t e_phentsize = rd16(elf, 54);
    uint16_t e_phnum = rd16(elf, 56);
    uint64_t e_shoff = rd64(elf, 40);
    uint16_t e_shentsize = rd16(elf, 58);
    uint16_t e_shnum = rd16(elf, 60);

    uint32_t ver = (e_flags <= 3) ? e_flags : 0;
    *out_ver = ver;

    /* Prefer `.text` executable SHF_EXECINSTR section if section headers present */
    if (e_shoff > 0 && e_shentsize >= 64 && e_shoff + (uint64_t)e_shnum * e_shentsize <= elf_len) {
        for (uint16_t i = 0; i < e_shnum; i++) {
            size_t sh = (size_t)(e_shoff + (uint64_t)i * e_shentsize);
            uint32_t sh_type = rd32(elf, sh + 4);
            uint64_t sh_flags = rd64(elf, sh + 8);
            uint64_t sh_addr = rd64(elf, sh + 16);
            uint64_t sh_off = rd64(elf, sh + 24);
            uint64_t sh_size = rd64(elf, sh + 32);
            if (sh_type == 1 /* SHT_PROGBITS */ && (sh_flags & 4 /* SHF_EXECINSTR */) &&
                sh_size > 0 && (sh_size % 8 == 0) && sh_off + sh_size <= elf_len) {
                *out_text = elf + sh_off;
                *out_len = (size_t)sh_size;
                uint64_t ep = (e_entry >= sh_addr && e_entry < sh_addr + sh_size) ? ((e_entry - sh_addr) / 8) : 0;
                *out_entry_pc = ep;
                return 0;
            }
        }
    }
    /* Fallback: executable PT_LOAD program header (section-less sBPF v3 ELFs) */
    if (e_phoff > 0 && e_phentsize >= 56 && e_phoff + (uint64_t)e_phnum * e_phentsize <= elf_len) {
        for (uint16_t i = 0; i < e_phnum; i++) {
            size_t ph = (size_t)(e_phoff + (uint64_t)i * e_phentsize);
            uint32_t p_type = rd32(elf, ph);
            uint32_t p_flags = rd32(elf, ph + 4);
            uint64_t p_off = rd64(elf, ph + 8);
            uint64_t p_vaddr = rd64(elf, ph + 16);
            uint64_t p_filesz = rd64(elf, ph + 32);
            if (p_type == 1 && (p_flags & 1 /* PF_X */) && p_filesz > 0 && (p_filesz % 8 == 0) &&
                p_off + p_filesz <= elf_len) {
                *out_text = elf + p_off;
                *out_len = (size_t)p_filesz;
                uint64_t ep = (e_entry >= p_vaddr && e_entry < p_vaddr + p_filesz) ? ((e_entry - p_vaddr) / 8) : 0;
                *out_entry_pc = ep;
                return 0;
            }
        }
    }
    return -1;
}

static uint64_t ver_flags_of(uint32_t ver) {
    switch (ver) {
        case 0: return (4096ULL << 16);
        case 1: return 2ULL;                  /* manualStackFrameBump */
        case 2: return 2ULL | 8ULL | 16ULL;   /* manual + callxUsesSrc + disableLddw */
        default: return 1ULL | 2ULL | 4ULL | 16ULL; /* v3: staticSys + manual + callxUsesDst + disableLddw */
    }
}

/* Reference C mirror of `QuickFront`'s 2-walk verifier + lowerer to cross-check every single ELF! */
static uint64_t ref_verify_lower(const uint8_t *text, size_t n_slots, uint32_t ver,
                                 uint64_t entry_pc, const uint8_t *arena1, uint64_t *out_slots) {
    uint64_t vf = ver_flags_of(ver);
    if (entry_pc >= n_slots || text[entry_pc * 8] == 0) return ~0ULL;
    uint64_t fl = 0;
    size_t pc = 0;
    while (pc < n_slots) {
        uint64_t raw = rd64(text, pc * 8);
        uint8_t opc = (uint8_t)(raw & 0xFF);
        uint8_t regs = (uint8_t)((raw >> 8) & 0xFF);
        uint8_t dst = regs & 0xF;
        uint8_t src = regs >> 4;
        uint32_t imm32 = (uint32_t)(raw >> 32);
        uint8_t kind = arena1[opc];
        if (regs >= 0xB0) return ~0ULL;
        if (kind == 5 || kind == 6) {
            int ok_r10 = (dst == 10) && (kind == 6 || (opc == 0x07 && (vf & 2) && ((imm32 & 63) == 0)));
            if (!(dst < 10 || ok_r10)) return ~0ULL;
            pc += 1;
        } else {
            if (dst >= 10) return ~0ULL;
            if (kind == 7) {
                int64_t off = (int16_t)((raw >> 16) & 0xFFFF);
                uint64_t dest = (uint64_t)((int64_t)(pc + 1) + off);
                if (dest >= n_slots || text[dest * 8] == 0) return ~0ULL;
                pc += 1;
            } else if (kind == 1) {
                if (src == 1) {
                    int64_t off = (int32_t)imm32;
                    uint64_t dest = (uint64_t)((int64_t)(pc + 1) + off);
                    if (dest < n_slots) {
                        if (text[dest * 8] == 0) return ~0ULL;
                    } else if (!(vf & 1)) {
                        return ~0ULL;
                    }
                    fl |= 1;
                } else if (src == 0) {
                    fl |= 2;
                } else {
                    fl |= ((vf & 1) ? 1 : 2);
                }
                pc += 1;
            } else if (kind == 8) {
                if (pc + 1 >= n_slots || text[(pc + 1) * 8] != 0) return ~0ULL;
                pc += 2;
            } else if (kind == 2) {
                int ok = (vf & 4) ? 1 : ((vf & 8) ? (src < 10) : (imm32 < 10));
                if (!ok) return ~0ULL;
                fl |= 5;
                pc += 1;
            } else if (kind == 3) {
                if (imm32 == 0) return ~0ULL;
                pc += 1;
            } else if (kind == 4) {
                if (!(imm32 == 16 || imm32 == 32 || imm32 == 64)) return ~0ULL;
                pc += 1;
            } else if (kind == 9) {
                if (imm32 >= 32) return ~0ULL;
                pc += 1;
            } else if (kind == 10) {
                if (imm32 >= 64) return ~0ULL;
                pc += 1;
            } else if (kind == 11) {
                pc += 1;
            } else {
                return ~0ULL;
            }
        }
    }
    /* Walk 2 */
    pc = 0;
    while (pc < n_slots) {
        uint64_t w = rd64(text, pc * 8);
        uint8_t opc = (uint8_t)(w & 0xFF);
        uint8_t rb = (uint8_t)((w >> 8) & 0xFF);
        uint64_t d = rb & 0xF;
        uint64_t s = rb >> 4;
        uint64_t off16 = (w >> 16) & 0xFFFF;
        uint64_t imm = w >> 32;
        uint32_t ent = rd32(arena1, 256 + (size_t)opc * 4);
        uint64_t lk = ent & 0xFF;
        uint64_t head = ent >> 16;
        uint64_t base = (lk == 0) ? s : d;
        int fold_r10 = (lk < 3) && (base == 10) && (((vf >> 16) & 0xFFFF) != 0);
        uint64_t eff_head = fold_r10 ? (head + 14) : head;
        if (lk == 14) {
            uint64_t w_next = rd64(text, (pc + 1) * 8);
            out_slots[pc * 2]     = 6ULL | (d << 16);
            out_slots[pc * 2 + 1] = imm | (w_next & 0xFFFFFFFF00000000ULL);
            pc += 2;
        } else {
            out_slots[pc * 2]     = eff_head | (d << 16) | (s << 24) | (off16 << 32);
            out_slots[pc * 2 + 1] = imm;
            pc += 1;
        }
    }
    return ((uint64_t)n_slots << 8) | fl;
}

static uint8_t *read_file_bytes(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz <= 0) { fclose(f); return NULL; }
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) { free(buf); fclose(f); return NULL; }
    fclose(f);
    *out_len = (size_t)sz;
    return buf;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s <libsinter_sbpf.so|dylib> <tables_dir> [corpus_dir|--bench-slots N]\n", argv[0]);
        return 2;
    }
    const char *lib_path = argv[1];
    const char *tab_dir  = argv[2];

    void *h = dlopen(lib_path, RTLD_NOW);
    if (!h) {
        fprintf(stderr, "dlopen failed: %s\n", dlerror());
        return 1;
    }
    fn_verify_lower_t fn_vl = (fn_verify_lower_t)dlsym(h, "mach_sbpf_verify_lower");
    fn_flat_emit_x64_t fn_em = (fn_flat_emit_x64_t)dlsym(h, "mach_flat_emit_x64");
    if (!fn_vl || !fn_em) {
        fprintf(stderr, "dlsym failed: %s\n", dlerror());
        return 1;
    }

    uint8_t *tabs[4];
    for (int v = 0; v < 4; v++) {
        char p[512];
        snprintf(p, sizeof(p), "%s/arena1_v%d.bin", tab_dir, v);
        size_t tlen = 0;
        tabs[v] = read_file_bytes(p, &tlen);
        if (!tabs[v] || tlen < 2064) {
            fprintf(stderr, "missing table %s\n", p);
            return 1;
        }
    }

    /* Mode A: Pure hot-loop Callgrind benchmark (`--bench-slots N ITERS`) */
    if (argc >= 5 && strcmp(argv[3], "--bench-slots") == 0) {
        size_t n_slots = (size_t)strtoull(argv[4], NULL, 10);
        size_t iters = (argc >= 6) ? (size_t)strtoull(argv[5], NULL, 10) : 100;
        size_t text_cap = next_pow2(n_slots * 8 + 64);
        size_t lead_cap = next_pow2(((n_slots + 63) / 64) * 8 + 64);
        size_t out_cap  = next_pow2(n_slots * 16 + 64);
        uint8_t *text_buf = (uint8_t *)calloc(1, text_cap + 32);
        uint8_t *lead_buf = (uint8_t *)calloc(1, lead_cap + 32);
        uint8_t *out_buf  = (uint8_t *)calloc(1, out_cap + 32);

        /* Realistic mixed sBPF program: ALU64, loads, stores, shifts, branches, exit */
        for (size_t i = 0; i + 1 < n_slots; i++) {
            uint64_t insn;
            switch (i & 7) {
                case 0: insn = 0x0000002A000001B7ULL; break; /* mov64 r1, 42 */
                case 1: insn = 0x000000010000120FULL; break; /* add64 r2, r1 */
                case 2: insn = 0x0000000300000267ULL; break; /* lsh64 r2, 3 */
                case 3: insn = 0x00000000FFF82A7BULL; break; /* stxdw [r10-8], r2 (dst=10, src=2) */
                case 4: insn = 0x00000000FFF8A379ULL; break; /* ldxdw r3, [r10-8] (dst=3, src=10) */
                case 5: insn = 0x000000FF00000357ULL; break; /* and64 r3, 0xff */
                case 6: insn = (i + 2 < n_slots) ? 0x0000000000010315ULL : 0x00000001000000B7ULL; break; /* jeq r3, 0, +1 */
                default: insn = 0x000000000000300FULL; break; /* add64 r0, r3 */
            }
            memcpy(text_buf + i * 8, &insn, 8);
        }
        uint64_t exit_insn = 0x0000000000000095ULL;
        memcpy(text_buf + (n_slots - 1) * 8, &exit_insn, 8);

        SinterArenaHdr arenas[4] = {
            { (uint64_t)(uintptr_t)text_buf, text_cap - 1, n_slots * 8, 0 },
            { (uint64_t)(uintptr_t)tabs[0],  2047,         1280,        0 },
            { (uint64_t)(uintptr_t)lead_buf, lead_cap - 1, lead_cap,    0 },
            { (uint64_t)(uintptr_t)out_buf,  out_cap - 1,  n_slots * 16, 0 }
        };
        uint64_t last_r = 0;
        for (size_t it = 0; it < iters; it++) {
            last_r = fn_vl(arenas, n_slots, ver_flags_of(0), 0);
            if ((last_r >> 8) != n_slots) {
                fprintf(stderr, "bench verify failed: got 0x%llx expected (n_slots<<8)=0x%zx\n",
                        (unsigned long long)last_r, n_slots << 8);
                return 1;
            }
        }
        printf("BENCH_OK slots=%zu iters=%zu total_slots=%zu last_ret=0x%llx\n",
               n_slots, iters, n_slots * iters, (unsigned long long)last_r);
        return 0;
    }

    /* Mode B: Test 1 — Self-hosted `mach_flat_emit_x64` pass test! */
    {
        /* 4-op SinterSSA kernel:
         *   op 0: const64 r0 := 40        (tag=1, sub=3, a=0, w1=40)
         *   op 1: const64 r1 := 60        (tag=1, sub=3, a=1, w1=60)
         *   op 2: alu add64 r2 := r0 + r1 (tag=3, sub=0, a=2, b=0, c=1)
         *   op 3: ret r2                  (tag=23, sub=3, a=2)
         */
        uint8_t ops_buf[128];
        uint8_t reg_map[64];
        uint8_t emit_buf[256];
        memset(ops_buf, 0, sizeof(ops_buf));
        memset(reg_map, 0, sizeof(reg_map));
        memset(emit_buf, 0, sizeof(emit_buf));

        uint64_t s0_w0 = 1ULL | (3ULL << 8) | (0ULL << 16), s0_w1 = 40ULL;
        uint64_t s1_w0 = 1ULL | (3ULL << 8) | (1ULL << 16), s1_w1 = 60ULL;
        uint64_t s2_w0 = 3ULL | (0ULL << 8) | (2ULL << 16) | (0ULL << 32) | (1ULL << 48), s2_w1 = 0ULL;
        uint64_t s3_w0 = 23ULL | (3ULL << 8) | (2ULL << 16), s3_w1 = 0ULL;
        memcpy(ops_buf + 0,  &s0_w0, 8); memcpy(ops_buf + 8,  &s0_w1, 8);
        memcpy(ops_buf + 16, &s1_w0, 8); memcpy(ops_buf + 24, &s1_w1, 8);
        memcpy(ops_buf + 32, &s2_w0, 8); memcpy(ops_buf + 40, &s2_w1, 8);
        memcpy(ops_buf + 48, &s3_w0, 8); memcpy(ops_buf + 56, &s3_w1, 8);
        /* Map r0->rcx(1), r1->rdx(2), r2->rsi(6) */
        reg_map[0] = 1; reg_map[1] = 2; reg_map[2] = 6;

        SinterArenaHdr em_arenas[3] = {
            { (uint64_t)(uintptr_t)ops_buf,  63,  64,  0 },
            { (uint64_t)(uintptr_t)reg_map,  31,  32,  0 },
            { (uint64_t)(uintptr_t)emit_buf, 127, 128, 0 }
        };
        uint64_t emitted_len = fn_em(em_arenas, 4);
        printf("SELF_EMIT_X64 len=%llu bytes:", (unsigned long long)emitted_len);
        for (uint64_t i = 0; i < emitted_len; i++) printf(" %02x", emit_buf[i]);
        printf("\n");
        if (emitted_len != 30) {
            fprintf(stderr, "unexpected self-emit length %llu (expected 30)\n", (unsigned long long)emitted_len);
            return 1;
        }
#if defined(__x86_64__)
        /* Execute the self-emitted x86-64 bytes directly under strict W^X! */
        void *rx = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        memcpy(rx, emit_buf, (size_t)emitted_len);
        mprotect(rx, 4096, PROT_READ | PROT_EXEC);
        uint64_t (*jit_fn)(void) = (uint64_t (*)(void))rx;
        uint64_t jit_res = jit_fn();
        munmap(rx, 4096);
        printf("SELF_HOSTED_JIT_EXEC_X64: 40 + 60 = %llu\n", (unsigned long long)jit_res);
        if (jit_res != 100) return 1;
#endif
    }

    /* Mode B: Test 2 — Negative malformed sBPF refusal checks (#tooth at runtime!) */
    {
        uint8_t bad_buf[128];
        uint8_t lead_buf[128];
        uint8_t out_buf[256];
        memset(bad_buf, 0, sizeof(bad_buf));
        memset(lead_buf, 0, sizeof(lead_buf));
        memset(out_buf, 0, sizeof(out_buf));
        /* Bad program: div64 r0, 0 (zero divisor!) */
        uint64_t bad_div0 = 0x0000000000000037ULL;
        memcpy(bad_buf, &bad_div0, 8);
        SinterArenaHdr arenas[4] = {
            { (uint64_t)(uintptr_t)bad_buf,  63,  8,   0 },
            { (uint64_t)(uintptr_t)tabs[0],  2047, 1280, 0 },
            { (uint64_t)(uintptr_t)lead_buf, 63,  64,  0 },
            { (uint64_t)(uintptr_t)out_buf,  127, 16,  0 }
        };
        uint64_t r = fn_vl(arenas, 1, ver_flags_of(0), 0);
        if (r != ~0ULL) {
            fprintf(stderr, "tooth FAIL: div-by-zero accepted!\n");
            return 1;
        }
        printf("RUNTIME_TOOTH_DIV0_REFUSED: OK (0x%llx)\n", (unsigned long long)r);
    }

    /* Mode B: Test 3 — Full `/srv/ws/fixtures/corpus-elf` 196+ ELF sweep if directory passed! */
    if (argc >= 4) {
        const char *corpus_dir = argv[3];
        DIR *d = opendir(corpus_dir);
        if (!d) {
            fprintf(stderr, "cannot open corpus dir %s\n", corpus_dir);
            return 1;
        }
        size_t total_elfs = 0, accepted_elfs = 0, refused_elfs = 0, total_slots = 0;
        struct dirent *de;
        while ((de = readdir(d)) != NULL) {
            if (de->d_name[0] == '.') continue;
            char path[1024];
            snprintf(path, sizeof(path), "%s/%s", corpus_dir, de->d_name);
            size_t elen = 0;
            uint8_t *elf = read_file_bytes(path, &elen);
            if (!elf) continue;
            const uint8_t *text = NULL;
            size_t tlen = 0;
            uint32_t ver = 0;
            uint64_t entry_pc = 0;
            if (extract_sbpf_text(elf, elen, &text, &tlen, &ver, &entry_pc) == 0 && tlen >= 8) {
                size_t n_slots = tlen / 8;
                size_t text_cap = next_pow2(n_slots * 8 + 64);
                size_t lead_cap = next_pow2(((n_slots + 63) / 64) * 8 + 64);
                size_t out_cap  = next_pow2(n_slots * 16 + 64);
                uint8_t *tbuf = (uint8_t *)calloc(1, text_cap + 32);
                uint8_t *lbuf = (uint8_t *)calloc(1, lead_cap + 32);
                uint8_t *obuf = (uint8_t *)calloc(1, out_cap + 32);
                uint64_t *ref_out = (uint64_t *)calloc(n_slots * 2 + 4, sizeof(uint64_t));
                memcpy(tbuf, text, tlen);

                SinterArenaHdr arenas[4] = {
                    { (uint64_t)(uintptr_t)tbuf,    text_cap - 1, tlen,         0 },
                    { (uint64_t)(uintptr_t)tabs[ver], 2047,       1280,         0 },
                    { (uint64_t)(uintptr_t)lbuf,    lead_cap - 1, lead_cap,     0 },
                    { (uint64_t)(uintptr_t)obuf,    out_cap - 1,  n_slots * 16, 0 }
                };
                uint64_t got = fn_vl(arenas, n_slots, ver_flags_of(ver), entry_pc);
                uint64_t exp = ref_verify_lower(text, n_slots, ver, entry_pc, tabs[ver], ref_out);
                if (got != exp) {
                    fprintf(stderr, "MISMATCH on %s (ver=%u, slots=%zu): got=0x%llx exp=0x%llx\n",
                            de->d_name, ver, n_slots, (unsigned long long)got, (unsigned long long)exp);
                    return 1;
                }
                if (got != ~0ULL) {
                    if (memcmp(obuf, ref_out, n_slots * 16) != 0) {
                        fprintf(stderr, "SLOT BYTES MISMATCH on %s\n", de->d_name);
                        return 1;
                    }
                    accepted_elfs++;
                    total_slots += n_slots;
                } else {
                    refused_elfs++;
                }
                total_elfs++;
                free(tbuf); free(lbuf); free(obuf); free(ref_out);
            }
            free(elf);
        }
        closedir(d);
        printf("CORPUS_SWEEP_PASS: %zu ELFs (%zu accepted, %zu refused, %zu lowered slots, 0 mismatches)\n",
               total_elfs, accepted_elfs, refused_elfs, total_slots);
        if (total_elfs < 196) {
            fprintf(stderr, "expected >= 196 corpus ELFs, saw %zu\n", total_elfs);
            return 1;
        }
    }
    return 0;
}
