// SPDX-License-Identifier: AGPL-3.0-only
#define _GNU_SOURCE
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <string.h>

extern char **lean_setup_args(int, char **);
extern lean_object *initialize_sinter_Sinter_Cli(uint8_t);
extern lean_object *sinter_compile_decision(lean_object *, lean_object *, uint8_t);

typedef struct { uint64_t base, mask, size, reserved; } arena;
typedef uint64_t (*entry_fn)(arena *);
typedef uint64_t (*unary_fn)(arena *, uint64_t);

#if defined(__linux__) && defined(__x86_64__)
static int execute(lean_object *image) {
    // Nullary DecisionImage constructors are equal, declined and different.
    // None can be produced by executing a compiled Boolean.
    if (lean_is_scalar(image)) {
        size_t tag = lean_unbox(image);
        return tag >= 2 && tag <= 4 ? (int)tag : -1;
    }
    if (lean_obj_tag(image) == 1) {
        size_t bit = lean_unbox(lean_ctor_get(image, 0));
        return bit < 2 ? (int)bit : -1;
    }
    if (lean_obj_tag(image) != 0) return -1;
    lean_object *bytes = lean_ctor_get(image, 0);
    size_t n = lean_sarray_size(bytes), pc = lean_unbox(lean_ctor_get(image, 1));
    uint64_t arg = lean_unbox(lean_ctor_get(image, 2));
    if (pc >= n || n >= (1ULL << 31)) return -1;
    int flags = MAP_PRIVATE | MAP_ANONYMOUS, bit = -1;
    uint8_t *rx = mmap(NULL, n, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (rx == MAP_FAILED) return -1;
    size_t heap = 1ULL << 30, work = 1ULL << 26, size = heap + work + 8192;
    uint64_t *mem = mmap(NULL, size, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (mem != MAP_FAILED) {
        memcpy(rx, lean_sarray_cptr(bytes), n);
        if (!mprotect(rx, n, PROT_READ | PROT_EXEC)) {
            arena arenas[] = {{(uintptr_t)mem,heap-1,heap,0},
                              {(uintptr_t)mem + heap + 4096,work-1,work,0}};
            mem[0] = 128;
            mem[1] = heap;
            uint64_t result = arg ? ((unary_fn)(rx + pc))(arenas, arg)
                                  : ((entry_fn)(rx + pc))(arenas);
            if (mem[0] >= 128 && mem[0] <= heap && mem[1] == heap &&
                (result == 1 || result == 3)) bit = (int)(result >> 1);
        }
        munmap(mem, size);
    }
    munmap(rx, n);
    return bit;
}

static lean_object *serve(int argc, char **argv) {
    int pairs = argc == 2 && !strcmp(argv[1], "decide-pair-worker");
    lean_object *state = lean_box(0);
    int trace = getenv("LEAN_SINTER_TRACE") != NULL;
    for (char line[24]; fgets(line, sizeof line, stdin);) {
        const char *end = line;
        size_t len = 0;
        while (*end >= '0' && *end <= '9' && len <= 67108864)
            len = 10 * len + (*end++ - '0');
        if (len < 48 || len > 67108864 || strcmp(end, "\n")) break;
        lean_object *bin = lean_alloc_sarray(1, len, len);
        if (fread(lean_sarray_cptr(bin), 1, len, stdin) != len) { lean_dec(bin); break; }
        lean_object *r = sinter_compile_decision(state, bin, trace);
        state = lean_box(0);
        int bit = -1;
        lean_object *opt = lean_io_result_is_ok(r) ? lean_io_result_get_value(r) : lean_box(0);
        if (!lean_is_scalar(opt)) {
            lean_object *pair = lean_ctor_get(opt, 0);
            bit = execute(lean_ctor_get(pair, 1));
            if (bit >= 0 && bit <= 4) {
                lean_object *next = lean_ctor_get(pair, 0);
                lean_inc(next);
                state = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(state, 0, next);
            } else bit = -1;
        }
        lean_dec(r);
        // The legacy endpoint uses ! for a fatal error. Only the pair
        // endpoint uses ! for inequality and x for an invalid session.
        const char *reply = bit == 4 ? (pairs ? "R2!" : "R2?") :
                            bit == 3 ? "R2?" : bit == 2 ? "R2=" :
                            bit == 1 ? "R21" : bit == 0 ? "R20" : (pairs ? "R2x" : "R2!");
        if (puts(reply) < 0 || fflush(stdout) || bit < 0) break;
    }
    lean_dec(state);
    return lean_io_result_mk_ok(lean_box(0));
}

int sinter_worker(int argc, char **argv) {
    struct rlimit zero = {0, 0};
    if (setrlimit(RLIMIT_CORE, &zero)) return 2;
    argv = lean_setup_args(argc, argv);
    lean_object *r = initialize_sinter_Sinter_Cli(1);
    lean_io_mark_end_initialization();
    if (lean_io_result_is_error(r)) { lean_dec(r); return 2; }
    lean_dec(r);
    lean_init_task_manager();
    r = lean_run_main(serve, argc, argv);
    lean_finalize_task_manager();
    int status = lean_io_result_is_ok(r) ? 0 : 2;
    lean_dec(r);
    return status;
}
#else
int sinter_worker(int argc, char **argv) { (void)argc; (void)argv; return 2; }
#endif
