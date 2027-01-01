// SPDX-License-Identifier: AGPL-3.0-only
// Private child of the trusted Linux daemon. Lean owns the graph, ABI
// and relocation. This process owns executable memory and the two arenas.
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__linux__) && defined(__x86_64__)
#include <sys/mman.h>
#include <unistd.h>

enum { page = 4096, capacity = 1 << 28 };
typedef struct { uint32_t offset, room, used; } slot;
typedef struct { uint64_t *base; uint64_t mask, size, reserved; } arena;
typedef uint64_t (*entry_fn)(arena *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static int read_exact(void *dst, size_t n) {
    return fread(dst, 1, n, stdin) == n;
}

static void *region(size_t size) {
    return mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
}

// Inputs are emitted by makeLayout. Slot boundaries never change on edit.
static uint32_t layout(slot *slots, uint32_t count) {
    uint32_t pc;
    if (!read_exact(&pc, 4) || pc != 0) return 0;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t end;
        if (!read_exact(&end, 4) || end <= pc || end % page || end > INT32_MAX) return 0;
        slots[i] = (slot){pc, end - pc, 0};
        pc = end;
    }
    return pc;
}

static int compare(const uint8_t *src, uint32_t n) {
    uint8_t tmp[page];
    while (n) {
        uint32_t part = n < page ? n : page;
        if (!read_exact(tmp, part) || memcmp(tmp, src, part)) return 0;
        src += part;
        n -= part;
    }
    return 1;
}

// One edit changes permissions for its own pages. A batch makes
// one transition each way for the mapping. No writable page executes.
static int publish(uint8_t *code, uint32_t limit, slot *slots, uint32_t count,
                   uint32_t n, int check, int initial) {
    if (n > count || ((initial || check) && n != count)) return 0;
    int batch = n > 1 || initial;
    if (!check && batch && !initial && mprotect(code, limit, PROT_READ | PROT_WRITE)) return 0;
    for (uint32_t i = 0; i < n; ++i) {
        uint32_t row[2];
        if (!read_exact(row, sizeof row)) return 0;
        uint32_t id = row[0], len = row[1];
        if (id >= count || ((initial || check) && id != i)) return 0;
        slot *s = slots + id;
        if (!len || len > s->room) return 0;
        uint8_t *dst = code + s->offset;
        if (check) {
            if (s->used != len || !compare(dst, len)) return 0;
            continue;
        }
        size_t span = len > s->used ? len : s->used;
        if (!batch && mprotect(dst, span, PROT_READ | PROT_WRITE)) return 0;
        if (!read_exact(dst, len)) return 0;
        if (s->used > len) memset(dst + len, 0, s->used - len);
        if (!batch && mprotect(dst, span, PROT_READ | PROT_EXEC)) return 0;
        s->used = len;
    }
    return check || !batch || !mprotect(code, limit, PROT_READ | PROT_EXEC);
}

// Small Nats travel as decimal. Send the limbs of a larger Nat most
// significant first for Lean to format. Keep the long-result hex ABI.
static int result(const uint64_t *heap, uint64_t value) {
    if (value & 1) return printf("%" PRIu64 "\n", value >> 1) > 0;
    if (!value || value % 8 || value > capacity - 24) return 0;
    const uint64_t *p = heap + value / 8;
    uint64_t n = p[1];
    if (((p[0] >> 32) & 0xffff) != 0xfffb || n > p[2] || n > (capacity - 24 - value) / 8)
        return 0;
    if (n < 200) {
        if (!n) return puts("0") >= 0;
        putchar('B');
        while (n) printf(" %" PRIu64, p[2 + n--]);
    } else {
        while (n > 1 && p[2 + n] == 0) --n;
        printf("0x%" PRIx64, p[2 + n--]);
        while (n) printf("%016" PRIx64, p[2 + n--]);
    }
    return putchar('\n') != EOF && !ferror(stdout);
}

int sinter_live_worker(void) {
    uint32_t count;
    if (!read_exact(&count, 4) || !count || count > 65535 || sysconf(_SC_PAGESIZE) != page)
        return 2;
    slot *slots = calloc(count, sizeof *slots);
    if (!slots) return 2;
    uint32_t limit = layout(slots, count);
    if (!limit) return 2;
    uint8_t *code = region(limit);
    uint64_t *heap = region(capacity), *work = region(capacity);
    if (code == MAP_FAILED || heap == MAP_FAILED || work == MAP_FAILED) return 2;
    arena arenas[2] = {{heap, capacity-1, capacity, 0}, {work, capacity-1, capacity, 0}};
    int initial = 1;
    for (;;) {
        uint32_t header[3];
        uint64_t args[5];
        size_t n = fread(header, 1, sizeof header, stdin);
        if (!n && feof(stdin) && !initial) return 0;
        if (n != sizeof header || !read_exact(args, sizeof args)) return 2;
        uint32_t op = header[0], id = header[2];
        if ((op != 1 && op != 2) || (initial && op != 1)) return 2;
        if (!publish(code, limit, slots, count, header[1], op == 2, initial)) return 2;
        initial = 0;
        if (id == UINT32_MAX) {
            if (puts("-") < 0) return 2;
        } else {
            if (id >= count || !slots[id].used) return 2;
            memset(heap, 0, 32768);
            memset(work, 0, page);
            heap[0] = 128;
            heap[1] = capacity;
            entry_fn f = (entry_fn)(code + slots[id].offset);
            if (!result(heap, f(arenas, args[0], args[1], args[2], args[3], args[4]))) return 2;
        }
        if (fflush(stdout)) return 2;
    }
}
#else
int sinter_live_worker(void) { return 2; }
#endif
