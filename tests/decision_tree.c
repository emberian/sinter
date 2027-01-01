// SPDX-License-Identifier: AGPL-3.0-only
// Compile from the directory populated by tests/decision_tree.lean.
#include <assert.h>
#include <stdint.h>
#include <stdio.h>

#if defined(__aarch64__)
#define ARCH ".arm64"
#elif defined(__x86_64__)
#define ARCH ".x64"
#else
#error Unsupported ISA
#endif
#ifdef __APPLE__
#define SYM "_"
#else
#define SYM ""
#endif
#define LOAD(name) __asm__(".text\n.p2align 4\n.globl " SYM #name "\n" \
                          SYM #name ":\n.incbin \"" #name ARCH "\"\n")
LOAD(scalar);
LOAD(mixed);
LOAD(paired);
LOAD(wide);
typedef uint64_t Word;
typedef struct { Word *base; Word mask, size, reserved; } Arena;
extern Word scalar(Arena *, Word);
extern Word mixed(Arena *, Word);
extern Word paired(Arena *, Word);
extern Word wide(Arena *);

static Word tag(Word n) { return 2 * n + 1; }

int main(void) {
    Word bytes[34] = {0};
    Arena a = {bytes, 255, 256, 0};
    const Word results[] = {99,99,99,31,41,99,61,71,99,99};
    for (Word i = 0; i < 10; ++i) {
        assert(scalar(&a, tag(i)) == tag(results[i]));
        assert(mixed(&a, tag(i)) == tag(i == 1 ? 11 : i == 4 ? 41 : 99));
        bytes[16] = 1 | (i << 32) | (UINT64_C(1) << 48);
        assert(mixed(&a, 128) == tag(i == 2 ? 21 : i == 3 ? 31 : 99));
    }
    assert(scalar(&a, 128) == tag(99));
    assert(scalar(&a, UINT64_MAX) == tag(99));
    assert(mixed(&a, UINT64_MAX) == tag(99));
    puts("PASS 33 native table dispatches");
    assert(paired(&a, tag(1)) == tag(11));
    assert(paired(&a, tag(4)) == tag(41));
    for (Word i = 2; i <= 3; ++i) {
        bytes[16] = 1 | (i << 32) | (UINT64_C(1) << 48);
        assert(paired(&a, 128) == tag(i == 2 ? 21 : 31));
    }
    puts("PASS four exhaustive mixed-tag branches");
    assert(wide(&a) == tag(10 + 1 + 8));
    puts("PASS ten-argument direct call and tail permutation");
}
