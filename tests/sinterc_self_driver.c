/* SPDX-License-Identifier: AGPL-3.0-only */
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t Word;
typedef struct { Word base, mask, length, pad; } Arena;
typedef Word (*Alloc)(Arena *, Word);
typedef Word (*Compile)(Arena *, Word, Word);
static Arena views[2];
static unsigned char *heap;
static Alloc allocate;
#define CHECK(cond) do { if (!(cond)) { fprintf(stderr, "failed %s\n", #cond); exit(1); } } while (0)

static void init_arena(unsigned i, Word n) {
    void *p = mmap(NULL, n + 16, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CHECK(p != MAP_FAILED);
    views[i] = (Arena){(uintptr_t)p, n-1, n, 0};
}

static Word *buffer(Word p) {
    CHECK(p >= 128 && !(p & 7) && p <= views[0].length-24);
    Word *w = (Word *)(heap + p);
    CHECK((w[0] >> 32) == 0xfffc && w[1] <= w[2] && w[2] <= views[0].length-p-24);
    return w;
}

static Word input(const char *path) {
    FILE *f = fopen(path, "rb");
    CHECK(f && !fseek(f, 0, SEEK_END));
    long len = ftell(f);
    CHECK(len >= 0 && !fseek(f, 0, SEEK_SET));
    Word p = allocate(views, len);
    Word *w = buffer(p);
    CHECK(w[2] >= (Word)len && fread(w+3, 1, len, f) == (size_t)len && !fclose(f));
    w[1] = len;
    return p;
}

int main(int argc, char **argv) {
    if (argc != 6) {
        fprintf(stderr, "usage %s lib.so symbol input spec-file output\n", argv[0]);
        return 2;
    }
    void *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!lib) { fprintf(stderr, "%s\n", dlerror()); return 1; }
    allocate = (Alloc)dlsym(lib, "mach_bytes_alloc");
    Compile compile = (Compile)dlsym(lib, argv[2]);
    CHECK(allocate && compile);
    init_arena(0, 1ULL << 34);
    init_arena(1, 1ULL << 30);
    heap = (unsigned char *)(uintptr_t)views[0].base;
    ((Word *)heap)[0] = 128;
    ((Word *)heap)[1] = views[0].length;
    Word data = input(argv[3]), names = input(argv[4]);
    struct timespec start, end;
    CHECK(!clock_gettime(CLOCK_MONOTONIC, &start));
    Word p = compile(views, data, names);
    CHECK(!clock_gettime(CLOCK_MONOTONIC, &end));
    Word *out = buffer(p);
    CHECK(out[1] != 0);
    FILE *f = fopen(argv[5], "wb");
    CHECK(f && fwrite(out+3, 1, out[1], f) == out[1] && !fclose(f));
    fprintf(stderr, "%s returned %llu bytes in %.6f s\n", argv[2],
        (unsigned long long)out[1], end.tv_sec-start.tv_sec+(end.tv_nsec-start.tv_nsec)*1e-9);
    return 0;
}
