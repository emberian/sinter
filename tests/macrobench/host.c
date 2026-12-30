// SPDX-License-Identifier: AGPL-3.0-only
// ABI adapter only. Both libraries receive the same tagged natural number.
#include <dlfcn.h>
#include <inttypes.h>
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t word;
typedef struct { word base, mask, size, reserved; } Arena;
typedef word (*Native)(Arena *, word);
typedef lean_object *(*Reference)(lean_object *);
typedef word (*Native2)(Arena *, word, word);
typedef lean_object *(*Reference2)(lean_object *, lean_object *);
typedef lean_object *(*Initializer)(uint8_t);
static void *symbol(void *image, const char *s) {
    void *p = dlsym(image, s);
    if (!p) { fprintf(stderr, "%s\n", dlerror()); exit(1); }
    return p;
}
static word stamp(clockid_t id) {
    struct timespec ts;
    if (clock_gettime(id, &ts)) abort();
    return (word)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

// Linux process high water mark since exec, read outside the timed interval.
static long peak_kib(void) {
    FILE *status = fopen("/proc/self/status", "r");
    if (!status) return 0;
    char line[256];
    long kib = 0;
    while (fgets(line, sizeof line, status)) {
        if (sscanf(line, "VmHWM: %ld", &kib) == 1) break;
    }
    fclose(status);
    return kib;
}

int main(int argc, char **argv) {
    if (argc != 4 && argc != 5) return 2;
    void *image = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!image) { fprintf(stderr, "%s\n", dlerror()); return 2; }
    word n = strtoull(argv[3], NULL, 10);
    Native fn = NULL, drain = NULL;
    Reference ref = NULL;
    Arena a[2];
    word *heap = NULL;
    if (!strcmp(argv[2], "sinter")) {
        for (int i = 0; i < 2; ++i) {
            word size = 1ULL << (i ? 27 : 31);
            void *p = calloc(1, size + 64);
            if (!p) return 3;
            a[i] = (Arena){(uintptr_t)p, size-1, size, 0};
        }
        heap = (word *)(uintptr_t)a[0].base;
        heap[0] = 128;
        heap[1] = a[0].size;
        fn = symbol(image, "bench");
        drain = symbol(image, "mach_drain_drops");
    } else {
        lean_object *r = ((Initializer)symbol(image, argv[2]))(1);
        if (!lean_io_result_is_ok(r)) return 4;
        ((void (*)(void))symbol(image, "lean_io_mark_end_initialization"))();
        ref = symbol(image, "macro_entry");
    }
    // The solver consumes the unmodified sparse fixture as signed tokens
    // encoded with zigzag. Both sides construct their own input in Lean.
    Native2 solve = NULL;
    Reference2 referenceSolve = NULL;
    word xs = 0;
    if (argc == 5) {
        FILE *input = fopen(argv[4], "r");
        if (!input) return 6;
        void *init = symbol(image, "macro_input");
        void *push = symbol(image, "macro_push");
        if (fn) {
            solve = symbol(image, "bench");
            xs = ((Native)init)(a, 2*3000+1);
        } else {
            referenceSolve = symbol(image, "macro_entry");
            xs = (uintptr_t)((Reference)init)(lean_box(3000));
        }
        int64_t v;
        while (fscanf(input, "%" SCNd64, &v) == 1) {
            word z = ((word)v << 1) ^ (word)-(v < 0);
            if (fn) xs = ((Native2)push)(a, xs, z*2+1);
            else xs = (uintptr_t)((Reference2)push)((lean_object *)(uintptr_t)xs, lean_box(z));
        }
        if (!feof(input)) return 7;
        fclose(input);
    }
    word t = stamp(CLOCK_MONOTONIC_RAW), cpu = stamp(CLOCK_THREAD_CPUTIME_ID);
    word result;
    if (fn) {
        result = solve ? solve(a, 2*n+1, xs) : fn(a, 2*n+1);
        drain(a, UINT64_MAX);
    } else {
        result = (uintptr_t)(referenceSolve ? referenceSolve(lean_box(n), (lean_object *)(uintptr_t)xs)
                                            : ref(lean_box(n)));
    }
    cpu = stamp(CLOCK_THREAD_CPUTIME_ID) - cpu;
    t = stamp(CLOCK_MONOTONIC_RAW) - t;
    if (!(result & 1) || (heap && (heap[0] > heap[1] || heap[2]))) return 5;
    long rss = peak_kib();
    if (rss <= 0) return 8;
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %ld\n",
           result >> 1, t, cpu, heap ? heap[0] : 0, heap ? heap[3] : 0, heap ? heap[4] : 0, rss);
    return 0;
}
