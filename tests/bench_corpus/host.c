// SPDX-License-Identifier: AGPL-3.0-only
// Nat input, unboxed UInt64 result. Keep startup outside the timed region.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t Word;
typedef struct { Word base, mask, size, reserved; } Arena;
typedef Word (*Native)(Arena *, Word);
typedef Word (*Reference)(lean_object *);
typedef lean_object *(*Init)(uint8_t);

static void *symbol(void *lib, const char *name) {
    void *ptr = dlsym(lib, name);
    if (!ptr) { fprintf(stderr, "%s\n", dlerror()); exit(2); }
    return ptr;
}

static Word now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) abort();
    return (Word)t.tv_sec * 1000000000 + t.tv_nsec;
}

// VmHWM starts at exec. Linux ru_maxrss can include the Python parent
// between fork and exec, which masks small workloads.
static long peak_kb(void) {
    FILE *fp = fopen("/proc/self/status", "r");
    char line[256];
    long kb = 0;
    if (!fp) return 0;
    while (fgets(line, sizeof line, fp))
        if (sscanf(line, "VmHWM: %ld", &kb) == 1) break;
    fclose(fp);
    return kb;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    void *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!lib) { fprintf(stderr, "%s\n", dlerror()); return 2; }
    Word n = strtoull(argv[3], NULL, 10);
    Arena arenas[2];
    Word *heap = NULL;
    Native native = NULL, drain = NULL;
    Reference ref = NULL;
    if (!strcmp(argv[2], "sinter")) {
        for (int i = 0; i < 2; i++) {
            Word size = 1ULL << (i ? 27 : 31);
            void *p = calloc(1, size + 64);
            if (!p) return 3;
            arenas[i] = (Arena){(uintptr_t)p, size-1, size, 0};
        }
        heap = (Word *)(uintptr_t)arenas[0].base;
        heap[0] = 128;
        heap[1] = arenas[0].size;
        native = symbol(lib, "bench");
        drain = symbol(lib, "mach_drain_drops");
    } else {
        lean_object *r = ((Init)symbol(lib, "initialize_Workload"))(1);
        if (!lean_io_result_is_ok(r)) return 4;
        ((void (*)(void))symbol(lib, "lean_io_mark_end_initialization"))();
        ref = symbol(lib, "corpus_entry");
    }

    Word t = now();
    Word result = native ? native(arenas, 2*n+1) : ref(lean_box(n));
    if (native) drain(arenas, UINT64_MAX);
    Word ns = now() - t;
    long rss = peak_kb();
    if (rss <= 0) return 5;
    if (heap && (heap[0] > heap[1] || heap[2])) {
        fprintf(stderr, "arena overflow or pending drops\n");
        return 6;
    }
    printf("%016" PRIx64 " %" PRIu64 " %ld %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           result, ns, rss, heap ? heap[0] : 0,
           heap ? heap[3] : 0, heap ? heap[4] : 0);
    return 0;
}
