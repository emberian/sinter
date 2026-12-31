// SPDX-License-Identifier: AGPL-3.0-only
// Standalone Sinter ABI. Tagged scalars and arena offsets are distinct.
#include <dlfcn.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t word;
typedef struct { word base, mask, size, reserved; } Arena;
typedef word (*One)(Arena *, word);
typedef word (*Two)(Arena *, word, word);
typedef word (*Three)(Arena *, word, word, word);
#define CHECK(c) do { if (!(c)) { fprintf(stderr, "line %d failed %s\n", __LINE__, #c); exit(1); } } while (0)
static Arena arenas[5];
static word *heap;
static void *image;
static word tag(word x) { return 2*x+1; }
static word scalar(word x) { CHECK(x & 1); return x >> 1; }
static word *object(word p) {
    CHECK(!(p % 8) && p >= 128 && p < heap[0]);
    return heap + p/8;
}
// A closed result can occupy a static row before the first dynamic
// allocation. Check staticOffset, closedCapacity and the exact
// header of an immutable, two-field scanned product.
static word *pair_result(word p) {
    if (p < heap[0]) return object(p);
    const word base = 16384, stride = 72, count = 113;
    CHECK(p >= base && p < base + count*stride && (p-base) % stride == 0);
    CHECK(p + stride <= arenas[0].size && heap[p/8] == ((word)2 << 48));
    return heap + p/8;
}
static word rc(word p) { return (uint32_t)*object(p); }
static void *sym(const char *s) {
    void *p = dlsym(image,s);
    if (!p) { fprintf(stderr, "%s\n",dlerror()); exit(2); }
    return p;
}
static One drop, drain;
static void release(word p) {
    drop(arenas,p);
    drain(arenas,UINT64_MAX);
    CHECK(heap[2] == 0);
}
static void test_primitives(void) {
    Arena *a = arenas;
    CHECK(((One)sym("optionCase"))(a,tag(0)) == tag(17));
    CHECK(((One)sym("optionCase"))(a,tag(5)) == tag(9));
    CHECK(((One)sym("optionRec"))(a,tag(0)) == tag(19));
    CHECK(((One)sym("optionRec"))(a,tag(5)) == tag(11));
    drain(a,UINT64_MAX);
    CHECK(((Two)sym("sub64"))(a,0,1) == UINT64_MAX);
    CHECK(((Two)sym("subSize"))(a,0,1) == UINT64_MAX);
    CHECK(((Two)sym("sub32"))(a,0,1) == UINT32_MAX);
    CHECK(((Two)sym("subNat"))(a,tag(0),tag(1)) == tag(0));
    CHECK(((Two)sym("shift32"))(a,3,33) == 6);
    CHECK(((Two)sym("shr32"))(a,0x80000000,63) == 1);
    CHECK(((Two)sym("div32"))(a,UINT32_MAX,4) == UINT32_MAX/4);
    CHECK(((Two)sym("mod32"))(a,UINT32_MAX,0) == UINT32_MAX);
    CHECK(((Two)sym("le32"))(a,UINT32_MAX,UINT32_MAX) == tag(1));
    CHECK(((Two)sym("eq32"))(a,42,42) == tag(1));
    CHECK(((Two)sym("lt32"))(a,UINT32_MAX,0) == tag(0));
    CHECK(((One)sym("round32"))(a,tag(0x100000002)) == tag(2));
    CHECK(((Two)sym("divSize"))(a,UINT64_MAX,2) == UINT64_MAX/2);
    CHECK(((Two)sym("modSize"))(a,UINT64_MAX,0) == UINT64_MAX);
    CHECK(((Two)sym("shrSize"))(a,UINT64_MAX,65) == UINT64_MAX/2);
    CHECK(((Two)sym("wideArray"))(a,UINT64_MAX,7) == (UINT64_MAX^7));
    word large = ((One)sym("nat_alloc"))(a,1);
    object(large)[0] = ((word)0xfff9 << 32) | 1;
    object(large)[1] = 1;
    object(large)[3] = (word)INT64_MIN;
    word signed_value = ((One)sym("signedArray"))(a,large);
    CHECK(object(signed_value)[0] >> 32 == 0xfff9 && object(signed_value)[1] == 1 &&
          object(signed_value)[3] == (word)INT64_MIN);
    release(signed_value);
    drain(a,UINT64_MAX);
    CHECK(((One)sym("intCtor"))(a,tag(41)) == tag(-42));
    CHECK(((One)sym("implemented"))(a,tag(12)) == tag(14));
    CHECK(((One)sym("partialSum"))(a,tag(12)) == tag(78));
    for (int64_t x=-19; x<=19; x++) for (int64_t y=-5; y<=5; y++) {
        CHECK(((Two)sym("intCalc"))(a,tag(x),tag(y)) == tag(x*y+x+y));
        int64_t q = y ? x/y : 0, r = y ? x%y : x;
        CHECK(((Two)sym("tdiv"))(a,tag(x),tag(y)) == tag(q));
        CHECK(((Two)sym("tmod"))(a,tag(x),tag(y)) == tag(r));
        if (y && r<0) { q += y<0 ? 1 : -1; r += y<0 ? -y : y; }
        CHECK(((Two)sym("ediv"))(a,tag(x),tag(y)) == tag(q));
        CHECK(((Two)sym("emod"))(a,tag(x),tag(y)) == tag(r));
        CHECK(((Two)sym("intLt"))(a,tag(x),tag(y)) == tag(x<y));
        CHECK(((Two)sym("intLe"))(a,tag(x),tag(y)) == tag(x<=y));
        CHECK(((Two)sym("intEq"))(a,tag(x),tag(y)) == tag(x==y));
    }
    One empty = sym("emptyArray");
    Two push = sym("pushArray"), repeat = sym("repeatArray");
    Three set = sym("setArray"), swap = sym("swapArray");
    word xs = empty(a,tag(2)), before = heap[3];
    CHECK(object(xs)[1] == 0 && object(xs)[2] == 2);
    CHECK(push(a,xs,tag(11)) == xs && push(a,xs,tag(22)) == xs);
    CHECK(set(a,xs,tag(0),tag(33)) == xs);
    CHECK(swap(a,xs,tag(0),tag(1)) == xs && object(xs)[3] == tag(22));
    CHECK(swap(a,xs,tag(1),tag(2)) == xs && object(xs)[4] == tag(33));
    CHECK(heap[3] == before);
    word grown = push(a,xs,tag(44));
    CHECK(grown != xs && heap[3] == before+1 && object(grown)[2] == 4);
    CHECK(object(grown)[1] == 3 && object(grown)[3] == tag(22) && object(grown)[5] == tag(44));
    word old = empty(a,tag(2));
    CHECK(old == xs);
    release(old);
    release(grown);
    for (int op=0; op<3; ++op) {
        xs = repeat(a,tag(2),tag(7));
        xs = set(a,xs,tag(1),tag(8));
        word pair = op == 2 ? ((One)sym("sharedSwap"))(a,xs)
                           : ((Two)sym(op ? "sharedPush" : "sharedSet"))(a,xs,tag(9));
        word l = object(pair)[1], r = object(pair)[2];
        CHECK(l == xs && l != r && rc(l) == 1 && rc(r) == 1);
        CHECK(object(l)[1] == 2 && object(l)[3] == tag(7) && object(l)[4] == tag(8));
        CHECK(object(r)[1] == (op == 1 ? 3u : 2u));
        CHECK(object(r)[3] == tag(op == 0 ? 9 : op == 1 ? 7 : 8));
        CHECK(object(r)[4] == tag(op == 2 ? 7 : 8));
        if (op == 1) CHECK(object(r)[5] == tag(9));
        release(pair);
        CHECK(!rc(l) && !rc(r));
    }
    // Queue a parent which owns two references. A live sibling must
    // force a copy even after both of those references have gone away.
    for (int alias=0; alias<=1; ++alias) for (int op=0; op<3; ++op) {
        xs = empty(a,tag(4));
        xs = push(a,xs,tag(11));
        xs = push(a,xs,tag(22));
        word parent = ((Two)sym("mach_alloc_obj"))(a,5,3);
        object(parent)[1] = object(parent)[3] = xs;
        object(parent)[2] = tag(0);
        *object(xs) += 2 + alias;
        CHECK(drop(a,parent) == 1 && heap[2] == 1);
        before = heap[3];
        word out = op == 0 ? set(a,xs,tag(1),tag(33)) :
                   op == 1 ? push(a,xs,tag(33)) : swap(a,xs,tag(0),tag(1));
        CHECK(!heap[2] && rc(out) == 1 && (out != xs) == alias);
        CHECK(heap[3] == before + alias);
        CHECK(object(out)[3] == tag(op == 2 ? 22 : 11));
        CHECK(object(out)[4] == tag(op == 2 ? 11 : op == 1 ? 22 : 33));
        if (op == 1) CHECK(object(out)[5] == tag(33));
        if (alias) {
            CHECK(rc(xs) == 1 && object(xs)[1] == 2);
            CHECK(object(xs)[3] == tag(11) && object(xs)[4] == tag(22));
            release(xs);
        }
        release(out);
    }
    for (int alias=0; alias<=1; ++alias) {
        Two alloc = sym("mach_alloc_obj");
        word child = alloc(a,5,1), parent = alloc(a,5,2);
        object(child)[1] = tag(42);
        object(parent)[1] = object(parent)[2] = child;
        *object(child) += 2 + alias;
        CHECK(drop(a,parent) == 1 && heap[2] == 1);
        word tok = ((One)sym("mach_reset_obj"))(a,child);
        CHECK(!heap[2] && tok == (alias ? 0 : child));
        if (alias) {
            CHECK(rc(child) == 1 && object(child)[1] == tag(42));
            release(child);
        } else {
            CHECK(!rc(tok));
            ((One)sym("mach_free_shell"))(a,tok);
        }
    }
    // At the budget boundary, even one unprocessed edge forbids reuse.
    for (word depth=64; depth<=65; ++depth) {
        Two alloc = sym("mach_alloc_obj");
        word child = alloc(a,5,1);
        object(child)[1] = tag(42);
        // Lease refill can drain queued drops. Allocate before enqueuing.
        word parents[65];
        for (word i=0; i<depth; ++i) parents[i] = alloc(a,5,1);
        for (word i=0; i<depth; ++i) {
            word parent = parents[i];
            object(parent)[1] = child;
            ++*object(child);
            CHECK(drop(a,parent) == 1);
        }
        CHECK(heap[2] == depth && rc(child) == depth+1);
        word tok = ((One)sym("mach_reset_obj"))(a,child);
        CHECK(heap[2] == depth-64 && tok == (depth == 64 ? child : 0));
        if (tok) {
            CHECK(!rc(tok));
            ((One)sym("mach_free_shell"))(a,tok);
        } else {
            CHECK(rc(child) == 1 && object(child)[1] == tag(42));
            drain(a,UINT64_MAX);
            CHECK(!heap[2] && !rc(child));
        }
    }
    // Transfer, clone, overwrite and drain repeated references to one box.
    word box = ((Two)sym("mach_alloc_obj"))(a,5,1);
    object(box)[1] = tag(33);
    xs = repeat(a,tag(2),box);
    CHECK(rc(box) == 2);
    xs = push(a,xs,tag(0));
    CHECK(rc(box) == 2);
    word pair = ((Two)sym("sharedSet"))(a,xs,tag(99));
    CHECK(rc(box) == 3);
    release(pair);
    CHECK(!rc(box));
}
static int compare_elem(const void *l, const void *r) {
    uint32_t x = *(const uint32_t *)l, y = *(const uint32_t *)r;
    return (x > y) - (x < y);
}
int main(int argc, char **argv) {
    CHECK(argc >= 3);
    image = dlopen(argv[1], RTLD_NOW);
    if (!image) { fprintf(stderr,"%s\n",dlerror()); return 2; }
    for (int i=0; i<5; i++) {
        word bytes = 1ULL << (i==0 ? 31 : i==1 ? 27 : i==2 ? 10 : 16);
        void *mem = calloc(1,bytes+64);
        CHECK(mem);
        arenas[i] = (Arena){(uintptr_t)mem,bytes-1,bytes,0};
    }
    heap = (word *)(uintptr_t)arenas[0].base;
    heap[0] = 128;
    heap[1] = arenas[0].size;
    drop = sym("mach_drop_lazy");
    drain = sym("mach_drain_drops");
    const char *k = argv[2];
    Arena *a = arenas;
    word n = argc>3 ? strtoull(argv[3],NULL,10) : 0;
    if (!strcmp(k,"primitives")) {
        test_primitives();
    } else if (!strcmp(k,"structural")) {
        // At most one cell per input constructor, no course-of-values pairs.
        CHECK(((One)sym("bench"))(a,tag(17)) == tag(3));
        CHECK(heap[3] <= 5);
        drain(a,UINT64_MAX);
        word prev = heap[3];
        CHECK(((One)sym("listBench"))(a,tag(5)) == tag(4));
        CHECK(heap[3] <= prev+4);
    } else if (!strcmp(k,"lia_arithmetic")) {
        Two divide = sym("roundedDiv"), mod = sym("roundedMod");
        for (int64_t x=-100; x<=100; ++x) for (int64_t y=-18; y<=18; ++y) {
            // Nearest integer, ties away from zero. Use C truncation as
            // an independent oracle for the upstream Euclidean formula.
            int64_t q = y ? x/y : 0;
            int64_t r = x - y*q;
            if (y && 2*llabs(r) >= llabs(y)) q += (x<0) == (y<0) ? 1 : -1;
            CHECK(divide(a,tag(x),tag(y)) == tag(q));
            CHECK(mod(a,tag(x),tag(y)) == tag(x-y*q));
        }
    } else if (!strcmp(k,"binarytrees.st")) {
        One make = sym("make"), check = sym("check");
        Three sum = sym("sumT");
        if (n < 6) n = 6;
        word t = make(a,n+1);
        printf("stretch tree of depth %" PRIu64 "\t check: %" PRIu64 "\n",n+1,check(a,t));
        release(t);
        word keep = make(a,n);
        for (word d=4; d<=n; d+=2) {
            word count = 1ULL << (n-d+4);
            word v = sum(a,d,count,0);
            printf("%" PRIu64 "\t trees of depth %" PRIu64 "\t check: %" PRIu64 "\n",count,d,v);
            drain(a,UINT64_MAX);
        }
        printf("long lived tree of depth %" PRIu64 "\t check: %" PRIu64 "\n",n,check(a,keep));
        release(keep);
    } else if (!strcmp(k,"deriv")) {
        word e = ((One)sym("start"))(a,tag(0));
        One step = sym("bench");
        for (word i=1; i<=n; i++) {
            word p = step(a,e);
            printf("%" PRIu64 " count: %" PRIu64 "\n",i,scalar(object(p)[1]));
            e = object(p)[2];
            object(p)[2] = tag(0);
            release(p);
        }
        release(e);
    } else if (!strcmp(k,"qsort")) {
        One sort = sym("bench");
        if (argc == 5) {
            // Isolate the first sort, before smaller calls populate the free list.
            word xs = sort(a,tag(79));
            CHECK(object(xs)[1] == 79 && rc(xs) == 1);
            word cap = object(xs)[2], total = 0, full = 0;
            // Small arrays use fixed-stride slots. A released slot retains
            // its header until recycled. Count distinct physical buffers.
            word array_tag = (object(xs)[0] >> 32) & 65535;
            for (word seg=32768; seg<heap[0]; seg+=32768) {
                word shift = object(seg)[784/8], off = object(seg)[808/8];
                CHECK(shift >= 4 && shift <= 12 && off >= 1024 && off < 32768);
                word stride = 1ULL << shift;
                for (word q=seg+off; q+stride<=seg+32768; q+=stride) {
                    if (((object(q)[0] >> 32) & 65535) != array_tag) continue;
                    ++total;
                    if (object(q)[2] == cap) ++full;
                }
            }
            CHECK(full == 1);
            release(xs);
            if (getenv("SINTER_ALLOC_STATS"))
                fprintf(stderr,"length=79 capacity=%" PRIu64 " buffers=%" PRIu64
                        " final_capacity_buffers=%" PRIu64 " allocations=%" PRIu64 "\n",
                        cap,total,full,heap[3]);
        }
        for (word j=0; j<n; j++) for (word i=0; i<n; i++) {
            word xs = sort(a,tag(i));
            word *buf = object(xs);
            CHECK(buf[1] == i);
            if (i) CHECK(((buf[0] >> 32) & 65535) == 0xfff8);
            for (word p=1; p<i; p++) CHECK(buf[2+p] <= buf[3+p]);
            // Untimed preflight also checks the precise input multiset.
            if (argc == 5 && !j && i) {
                uint32_t *ref = malloc(i*sizeof(*ref));
                CHECK(ref);
                uint32_t seed = i;
                for (word k=0; k<i; ++k) {
                    ref[k] = seed;
                    seed = seed*1664525u + 1013904223u;
                }
                qsort(ref,i,sizeof(*ref),compare_elem);
                for (word k=0; k<i; ++k) CHECK(buf[k+3] == ref[k]);
                free(ref);
            }
            release(xs);
        }
    } else if (!strcmp(k,"unionfind")) {
        word result = ((One)sym("bench"))(a,tag(n));
        CHECK(((*object(result) >> 32) & 65535) == 1);
        printf("ok %" PRIu64 "\n",scalar(object(result)[1]));
        release(result);
    } else if (!strcmp(k,"const_fold") || !strcmp(k,"rbmap_checkpoint")) {
        word p = argc==5 ? ((Two)sym("bench"))(a,tag(n),tag(strtoull(argv[4],NULL,10)))
                         : ((One)sym("bench"))(a,tag(n));
        word *pair = pair_result(p);
        printf("%" PRIu64 " %" PRIu64 "\n",scalar(pair[1]),scalar(pair[2]));
        release(p);
    } else {
        word v = scalar(((One)sym("bench"))(a,tag(n)));
        printf("%" PRIu64 "\n",v);
    }
    drain(a,UINT64_MAX);
    CHECK(heap[0] <= heap[1] && !heap[2]);
    if (getenv("SINTER_ALLOC_STATS"))
        fprintf(stderr,"bytes=%" PRIu64 " allocations=%" PRIu64 " reuse=%" PRIu64 " drops=%" PRIu64 "\n",
                heap[0],heap[3],heap[4],heap[5]);
    return 0;
}
