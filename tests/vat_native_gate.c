/* SPDX-License-Identifier: AGPL-3.0-only */
#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { VIEWS = 12, FRAMES = 10000 };
typedef struct { unsigned char *data; uint64_t mask, len, pad; } Arena;
typedef uint64_t (*Validate)(Arena *, uint64_t, uint64_t);
typedef uint64_t (*Revoke)(Arena *, uint64_t);
typedef uint64_t (*Tick)(Arena *, uint64_t, uint64_t, uint64_t);
static Arena a[VIEWS];
static uint64_t probes[4], samples[FRAMES], trace[FRAMES];
static Revoke revoke_mem;
static _Atomic int go;
#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "FAIL %s\n", #x); exit(1); } } while (0)
static void read_exact(FILE *f, void *p, size_t n) { REQUIRE(fread(p, 1, n, f) == n); }
static void load(const char *path) {
    FILE *f = fopen(path, "rb");
    REQUIRE(f);
    read_exact(f, probes, sizeof probes);
    for (int i = 0; i < VIEWS; i++) {
        uint64_t n, cap = 16;
        read_exact(f, &n, 8);
        REQUIRE(n > 0 && n <= (1u << 30));
        while (cap < n) cap *= 2;
        a[i] = (Arena){calloc(1, cap + 16), cap - 1, n, 0};
        REQUIRE(a[i].data);
        read_exact(f, a[i].data, n);
    }
    REQUIRE(fgetc(f) == EOF && !ferror(f));
    fclose(f);
}
static void release(void) { for (int i = 0; i < VIEWS; i++) free(a[i].data); }
static uint64_t nanos(void) {
    struct timespec t;
    REQUIRE(!clock_gettime(CLOCK_MONOTONIC_RAW, &t));
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}
static int order(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}
/* Hash all logical bytes, including the complete tape and cached scene, outside timing. */
static uint64_t digest(uint64_t h) {
    for (int i = 0; i < VIEWS; i++) {
        REQUIRE(a[i].len % 8 == 0);
        for (size_t j = 0; j < a[i].len; j += 8) {
            uint64_t word;
            memcpy(&word, a[i].data+j, 8);
            h = (h ^ word) * UINT64_C(1099511628211);
        }
    }
    return h;
}
static void *worker(void *arg) {
    while (!go) {}
    REQUIRE(revoke_mem(a, (uintptr_t)arg) == 1);
    return NULL;
}
int main(int argc, char **argv) {
    REQUIRE(argc == 3 || argc == 5);
    void *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!lib) { fprintf(stderr, "%s\n", dlerror()); return 1; }
    Validate validate = (Validate)dlsym(lib, "sinter_vat_validate_cap");
    revoke_mem = (Revoke)dlsym(lib, "sinter_vat_revoke_membrane");
    Tick tick = (Tick)dlsym(lib, "sinter_vat_tick_and_emit_chrome_cmd");
    REQUIRE(validate && revoke_mem && tick);
    /* Optional transport mode. The library owns all continuation state. */
    if (argc == 5) {
        load(argv[2]);
        int n = atoi(argv[4]);
        REQUIRE(n > 0 && n <= FRAMES);
        uint64_t result = 0;
        for (int i = 0; i < n; i++) {
            uint64_t t = nanos();
            result = tick(a, 100, 50000, 32);
            samples[i] = nanos() - t;
            REQUIRE(result != UINT64_MAX && (i + 1 == n || result == UINT64_MAX-1));
        }
        FILE *f = fopen(argv[3], "wb");
        REQUIRE(f && fwrite(probes, sizeof probes, 1, f) == 1);
        for (int i = 0; i < VIEWS; i++) {
            REQUIRE(fwrite(&a[i].len, 8, 1, f) == 1);
            REQUIRE(fwrite(a[i].data, a[i].len, 1, f) == 1);
        }
        REQUIRE(!fclose(f));
        qsort(samples, n, sizeof *samples, order);
        printf("%d slices result=%" PRIx64 " p50=%.3f p99.9=%.3f max=%.3f us\n", n, result,
               samples[(n-1)/2]/1000., samples[n-1-n/1000]/1000., samples[n-1]/1000.);
        release(); dlclose(lib); return 0;
    }
    load("vat.small");
    FILE *oracle = fopen("vat.small.expected", "rb");
    REQUIRE(oracle);
    uint64_t expected;
    read_exact(oracle, &expected, 8);
    REQUIRE(tick(a, 1, 5, 32) == UINT64_MAX);
    REQUIRE(tick(a, 1, 4, 32) == expected);
    for (int i = 0; i < VIEWS; i++) {
        unsigned char *buf = malloc(a[i].len);
        REQUIRE(buf);
        read_exact(oracle, buf, a[i].len);
        REQUIRE(!memcmp(buf, a[i].data, a[i].len));
        free(buf);
    }
    fclose(oracle);
    release();
    load("vat.scene");
    REQUIRE(validate(a, probes[0], 1) == 1);
    for (int i = 1; i < 4; i++) REQUIRE(validate(a, probes[i], 1) == UINT64_MAX);
    REQUIRE(validate(a, probes[0], 4) == UINT64_MAX);
    REQUIRE(revoke_mem(a, 64) == 0 && validate(a, probes[0], 1) == 1);
    REQUIRE(revoke_mem(a, 1) == 1 && validate(a, probes[0], 1) == UINT64_MAX);
    uint64_t total = 0, count = 0;
    for (int i = 0; i < FRAMES; i++) {
        uint64_t t = nanos();
        count = tick(a, 100, 50000, 32);
        samples[i] = nanos() - t;
        REQUIRE(i == 0 ? count == 50000 : count > 100 && count < 50000);
        total += count;
        trace[i] = digest(count);
    }
    REQUIRE(total == 20000004 && trace[0] != trace[1] && trace[1] != trace[2]);
    FILE *out = fopen(argv[2], "wb");
    REQUIRE(out && fwrite(trace, sizeof trace, 1, out) == 1 && !fclose(out));
    FILE *draw = fopen("vat.draw", "wb");
    REQUIRE(draw && fwrite(&count, 8, 1, draw) == 1 && fwrite(a[5].data, 32, count, draw) == count);
    REQUIRE(fwrite(a[9].data, 1, a[9].len, draw) == a[9].len);
    REQUIRE(fwrite(a[2].data, 1, a[2].len, draw) == a[2].len && !fclose(draw));
    qsort(samples, FRAMES, sizeof *samples, order);
    pthread_t threads[64];
    for (uintptr_t i = 0; i < 64; i++) REQUIRE(!pthread_create(&threads[i], NULL, worker, (void *)i));
    go = 1;
    for (int i = 0; i < 64; i++) REQUIRE(!pthread_join(threads[i], NULL));
    uint64_t all;
    memcpy(&all, a[0].data, 8);
    REQUIRE(all == UINT64_MAX);
    printf("PASS oracle, capabilities, atomic OR. %d frames, 100 vats, 50000 nodes, %" PRIu64
           " commands, last=%016" PRIx64 " p50=%.3f us p99.9=%.3f us\n",
           FRAMES, total, trace[FRAMES-1], samples[4999]/1000., samples[9989]/1000.);
    release();
    return dlclose(lib);
}
