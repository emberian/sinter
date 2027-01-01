// SPDX-License-Identifier: AGPL-3.0-only
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t (*kernel)(uint64_t *, uint64_t, uint64_t);

static uint64_t apply(size_t op, uint64_t x, uint64_t k) {
    switch (op) {
    case 0: return x ^ k;
    case 1: return x + k;
    case 2: return x - k;
    case 3: return x | k;
    default: return x & k;
    }
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    void *obj = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!obj) { fprintf(stderr, "%s\n", dlerror()); return 2; }
    const char *names[] = {"wordXor", "wordAdd", "wordSub", "wordOr", "wordAnd"};
    enum { N = 256, header = 3, guard = 2 };
    uint64_t buffer[N + guard], prior[N + guard];
    uint64_t view[] = {(uintptr_t)buffer, N*8-1, N*8, 0};
    uint64_t keys[] = {0, 1, UINT64_MAX, UINT64_C(0xFEDCBA9876543210)};
    for (size_t i = 0; i < N+guard; i++) prior[i] = i*UINT64_C(0x4F892532DE617889);
    for (size_t op = 0; op < sizeof names/sizeof *names; op++) {
        kernel f = (kernel)dlsym(obj, names[op]);
        if (!f) { fprintf(stderr, "missing symbol %s\n", names[op]); return 2; }
        for (size_t n = 0; n <= N-header; n++) {
            for (size_t j = 0; j < sizeof keys/sizeof *keys; j++) {
                memcpy(buffer, prior, sizeof buffer);
                if (f(view, n, keys[j]) != n) return 1;
                for (size_t i = 0; i < N+guard; i++) {
                    uint64_t want = i >= header && i-header < n ?
                        apply(op, prior[i], keys[j]) : prior[i];
                    if (buffer[i] != want) {
                        fprintf(stderr, "%s failed at n=%zu slot=%zu\n", names[op],n,i);
                        return 1;
                    }
                }
            }
        }
    }
    dlclose(obj);
    puts("PASS mapped words and frame through every tail");
    return 0;
}
