// SPDX-License-Identifier: AGPL-3.0-only
// Run with the binarytrees.st shared object exporting make and the runtime.
#define _GNU_SOURCE
#include <assert.h>
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>

typedef uint64_t Word;
typedef struct { Word *base; Word mask, size, reserved; } Arena;
typedef Word (*Unary)(Arena *, Word);

int main(int argc, char **argv) {
    assert(argc == 2);
    void *image = dlopen(argv[1], RTLD_NOW);
    if (!image) {
        fprintf(stderr, "%s\n", dlerror());
        return 1;
    }
    Unary make = dlsym(image, "make");
    Unary retain = dlsym(image, "mach_dup_val");
    Unary drop = dlsym(image, "mach_drop_lazy");
    assert(make && retain && drop);
    const Word n = 1 << 20;
    Word *heap = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    assert(heap != MAP_FAILED);
    Arena arenas[2] = {{heap, n-1, n, 0}, {NULL, 0, 0, 0}};
    heap[0] = 128;
    heap[1] = n;
    Word leaf = make(arenas, 1); // tagged depth zero
    assert(leaf >= 4096 && leaf < 32768 && !(leaf % 8));
    assert((uint32_t)heap[leaf/8] == 0 && heap[leaf/8+1] == 1 && heap[leaf/8+2] == 1);
    assert(heap[3] == 0);
    // Protect even the counter and the work list head to detect incidental writes.
    assert(mprotect(heap, n, PROT_READ) == 0);
    assert(make(arenas, 1) == leaf);
    assert(retain(arenas, leaf) == leaf);
    assert(drop(arenas, leaf) == 0);
    assert(munmap(heap, n) == 0);
    dlclose(image);
    puts("PASS read-only constant lookup, dup and drop");
}
