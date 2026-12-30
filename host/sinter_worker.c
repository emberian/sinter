// SPDX-License-Identifier: AGPL-3.0-only
// The only binary interface to the compiler is a checked KEnv frame.
// Neither the socket nor a disk cache can supply executable bytes.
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

static int execute(lean_object *bytes, size_t pc, uint64_t arg) {
    size_t n = lean_sarray_size(bytes);
    if (pc >= n || n >= (1ULL << 31)) return -1;
    int flags = MAP_PRIVATE | MAP_ANONYMOUS;
    uint8_t *rx = mmap(NULL, n, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (rx == MAP_FAILED) return -1;
    int bit = -1;
    size_t heap = 1ULL << 30, work = 1ULL << 26;
    size_t size = heap + work + 8192;
    uint64_t *mem = mmap(NULL, size, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (mem != MAP_FAILED) {
        memcpy(rx, lean_sarray_cptr(bytes), n);
        if (!mprotect(rx, n, PROT_READ | PROT_EXEC)) {
            arena arenas[2] = {
                {(uintptr_t)mem,heap-1,heap,0},
                {(uintptr_t)mem + heap + 4096,work-1,work,0}
            };
            mem[0] = 128;
            mem[1] = heap;
            uint64_t result = arg ? ((unary_fn)(rx + pc))(arenas, arg)
                                  : ((entry_fn)(rx + pc))(arenas);
            if (mem[0] >= 128 && mem[0] <= heap && mem[1] == heap &&
                (result == 1 || result == 3))
                bit = (int)(result >> 1);
        }
        munmap(mem, size);
    }
    munmap(rx, n);
    return bit;
}

#if defined(__linux__) && defined(__x86_64__)
#include "sinter_graph.h"
#endif

static lean_object *serve(int argc, char **argv) {
    (void)argc; (void)argv;
    lean_object *state = lean_box(0);
    char line[24];
    int trace = getenv("LEAN_SINTER_TRACE") != NULL;
    while (fgets(line, sizeof line, stdin)) {
        const char *end = line;
        size_t len = 0;
        while (*end >= '0' && *end <= '9' && len <= 67108864)
            len = 10 * len + (*end++ - '0');
        if (len < 48 || len > 67108864 || strcmp(end, "\n")) break;
        lean_object *bin = lean_alloc_sarray(1, len, len);
        if (fread(lean_sarray_cptr(bin), 1, len, stdin) != len) {
            lean_dec(bin);
            break;
        }
        lean_object *r = sinter_compile_decision(state, bin, trace);
        state = lean_box(0);
        int bit = -1;
        if (lean_io_result_is_ok(r)) {
            lean_object *opt = lean_io_result_get_value(r);
            if (!lean_is_scalar(opt)) {
                lean_object *pair = lean_ctor_get(opt, 0);
                lean_object *image = lean_ctor_get(pair, 1);
                if (lean_obj_tag(image) == 0) {
                    bit = execute(lean_ctor_get(image, 0), lean_unbox(lean_ctor_get(image, 1)),
                                  lean_unbox(lean_ctor_get(image, 2)));
                }
#if defined(__linux__) && defined(__x86_64__)
                else if (lean_obj_tag(image) == 1) {
                    bit = run_graph(lean_ctor_get(image, 0), lean_ctor_get(image, 1), trace);
                }
#endif
                if (bit >= 0) {
                    state = lean_alloc_ctor(1, 1, 0);
                    lean_object *next = lean_ctor_get(pair, 0);
                    lean_inc(next);
                    lean_ctor_set(state, 0, next);
                }
            }
        }
        lean_dec(r);
        if (puts(bit < 0 ? "R2?" : bit ? "R21" : "R20") < 0 || fflush(stdout) || bit < 0) break;
    }
    lean_dec(state);
    return lean_io_result_mk_ok(lean_box(0));
}

int sinter_worker(int argc, char **argv) {
#if defined(__linux__) && defined(__x86_64__)
    struct rlimit zero = {0, 0};
    if (setrlimit(RLIMIT_CORE, &zero)) return 2;
    argv = lean_setup_args(argc, argv);
    lean_object *r = initialize_sinter_Sinter_Cli(1);
    lean_io_mark_end_initialization();
    if (lean_io_result_is_error(r)) return 2;
    lean_dec(r);
    lean_init_task_manager();
    r = lean_run_main(serve, argc, argv);
    lean_finalize_task_manager();
    int status = lean_io_result_is_ok(r) ? 0 : 2;
    lean_dec(r);
    return status;
#else
    return 2;
#endif
}
