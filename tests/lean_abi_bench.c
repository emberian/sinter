// SPDX-License-Identifier: AGPL-3.0-only
// Linked with two separately compiled implementations of the same @& API.
// Stock symbols are renamed at build time. Neither body is visible here.
#include <lean/lean.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef lean_object *obj;
#define API(P) \
    extern obj P##noop(obj), P##sameBytes(obj), P##sameNats(obj); \
    extern obj P##select(obj, obj), P##appendHex(obj, obj), P##add(obj, obj); \
    extern uint8_t P##valid(obj); \
    extern obj P##count(obj, obj, uint8_t), P##fanin(obj, uint8_t); \
    extern obj P##choose(uint8_t, obj, obj), P##mixed(obj, uint8_t, obj, obj, obj)
API(l_Stock_);
API(l_LeanAbiTest_);
extern obj l_LeanAbiTest_choose___boxed(obj, obj, obj);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);

typedef struct {
    obj (*noop)(obj), (*sameBytes)(obj), (*sameNats)(obj);
    obj (*select)(obj, obj), (*appendHex)(obj, obj), (*add)(obj, obj);
    uint8_t (*valid)(obj);
    obj (*count)(obj, obj, uint8_t), (*fanin)(obj, uint8_t);
    obj (*choose)(uint8_t, obj, obj), (*mixed)(obj, uint8_t, obj, obj, obj);
} api;
#define IMPL(P) {P##noop, P##sameBytes, P##sameNats, P##select, P##appendHex, \
                 P##add, P##valid, P##count, P##fanin, P##choose, P##mixed}
static const api impl[] = {IMPL(l_Stock_), IMPL(l_LeanAbiTest_)};

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "ABI check failed: %s\n", #c); abort(); } } while (0)
static obj bytes(size_t n, uint8_t last) {
    obj x = lean_alloc_sarray(1, n, n + 16);
    memset(lean_sarray_cptr(x), 'a', n);
    if (n) lean_sarray_cptr(x)[n-1] = last;
    return x;
}

static obj array(size_t n, bool bits) {
    obj x = lean_alloc_array(n, n + 16);
    for (size_t i = 0; i < n; ++i)
        lean_array_set_core(x, i, lean_box(bits ? i & 1 : i));
    return x;
}

static void *worker(void *arg) {
    lean_initialize_thread();
    obj x = arg;
    for (size_t i = 0; i < 1000; ++i) {
        CHECK(l_LeanAbiTest_valid(x));
        obj y = l_LeanAbiTest_appendHex(x, lean_box(i & 15));
        CHECK(lean_sarray_size(y) == 18 && lean_sarray_cptr(y)[17] == "0123456789abcdef"[i & 15]);
        lean_dec(y);
    }
    lean_finalize_thread();
    return NULL;
}

static void stress(void) {
    obj bs = bytes(17, 'z'), xs = array(129, false), mask = array(129, true);
    obj b = l_LeanAbiTest_sameBytes(bs), x = l_LeanAbiTest_sameNats(xs);
    CHECK(b == bs && x == xs && bs->m_rc == 2 && xs->m_rc == 2);
    lean_dec(b);
    lean_dec(x);
    CHECK(bs->m_rc == 1 && xs->m_rc == 1);
    lean_inc_n(mask, 2);
    obj y = l_LeanAbiTest_choose___boxed(lean_box(1), mask, mask);
    CHECK(y == mask && mask->m_rc == 2);
    lean_dec(y);
    CHECK(mask->m_rc == 1);
    obj kept = l_LeanAbiTest_select(mask, xs);
    // Unique buffers have spare capacity. Updates must still leave them intact.
    for (size_t i = 0; i < 128; ++i) {
        y = l_LeanAbiTest_appendHex(bs, lean_box(i));
        CHECK(lean_sarray_size(y) == (i < 16 ? 18 : 19) && y != bs);
        CHECK(lean_sarray_size(bs) == 17 && bs->m_rc == 1 && lean_sarray_cptr(bs)[16] == 'z');
        lean_dec(y);
        y = l_LeanAbiTest_select(mask, xs);
        lean_dec(y);
    }
    CHECK(lean_array_size(kept) == 64 && lean_array_get_core(kept, 63) == lean_box(127));
    lean_dec(kept);
    lean_dec(mask);
    lean_dec(xs);
    // A returned handle never examines the slots, even for MT and MPZ data.
    obj wide = lean_alloc_array(1, 1);
    obj big = lean_nat_shiftl(lean_box(1), lean_box(145));
    y = l_LeanAbiTest_noop(big);
    CHECK(y == big && big->m_rc == 2);
    lean_dec(y);
    lean_array_set_core(wide, 0, big);
    lean_mark_mt(wide);
    x = l_LeanAbiTest_sameNats(wide);
    CHECK(x == wide);
    lean_dec(x);
    lean_dec(wide);
    lean_mark_mt(bs);
    pthread_t threads[4];
    for (unsigned i = 0; i < 4; ++i) CHECK(!pthread_create(&threads[i], NULL, worker, bs));
    for (unsigned i = 0; i < 4; ++i) CHECK(!pthread_join(threads[i], NULL));
    CHECK(lean_sarray_size(bs) == 17 && lean_sarray_cptr(bs)[16] == 'z');
    lean_dec(bs);
    puts("Lean ABI ownership and thread checks passed");
}

static uint64_t now(void) {
    struct timespec ts;
    CHECK(clock_gettime(CLOCK_MONOTONIC, &ts) == 0);
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

enum kernel { NOOP, BYTES, NATS, URI, CNF, AIG, MASK, HEX, ADD, CHOOSE, MIXED };
static const struct { enum kernel id; const char *name; unsigned calls; } cases[] = {
    {NOOP, "noop", 200000}, {BYTES, "sameBytes", 200000}, {NATS, "sameNats", 100000},
    {URI, "valid", 128}, {CNF, "count", 32}, {AIG, "fanin", 40},
    {MASK, "select", 16}, {HEX, "appendHex", 512}, {ADD, "add", 4096},
    {CHOOSE, "choose", 100000}, {MIXED, "mixed", 100000}
};
typedef struct { obj uri[2], bits[2], atoms, gates, xs, big, prefix; } inputs;

__attribute__((noinline))
static uint64_t batch(const api *k, const inputs *in, enum kernel id, unsigned calls) {
    uint64_t sum = 0;
    for (unsigned i = 0; i < calls; ++i) {
        unsigned j = i & 1;
        obj out;
        switch (id) {
        case NOOP: out = k->noop(lean_box(i)); break;
        case URI: sum += k->valid(in->uri[j]); continue;
        case CNF: out = k->count(in->atoms, lean_box(100), j); break;
        case AIG: out = k->fanin(in->gates, j); break;
        case ADD: out = k->add(in->big, lean_box(i)); break;
        case MIXED: out = k->mixed(lean_box(i), j, in->uri[j], in->bits[j], lean_box(i+1)); break;
        case BYTES: out = k->sameBytes(in->uri[j]); goto byte_result;
        case HEX: out = k->appendHex(in->prefix, lean_box(65535 + j));
        byte_result:
            sum += lean_sarray_size(out) + lean_sarray_cptr(out)[lean_sarray_size(out)-1];
            lean_dec(out);
            continue;
        case NATS: out = k->sameNats(j ? in->gates : in->xs); goto array_result;
        case CHOOSE:
            out = k->choose(j, in->bits[0], in->bits[1]);
            sum += lean_unbox(lean_array_get_core(out, 0));
            goto array_result;
        case MASK: out = k->select(in->bits[j], in->xs);
        array_result:
            sum += lean_array_size(out);
            lean_dec(out);
            continue;
        default: abort();
        }
        sum += lean_uint64_of_nat(out);
        lean_dec(out);
    }
    return sum;
}

lean_obj_res lean_abi_run(void) {
    stress();
    if (getenv("SINTER_ABI_TIMING")) {
        inputs in = {{bytes(2048, '%'), bytes(2048, 'A')}, {array(100000, true), array(100000, true)},
                     array(160, false), array(200001, false), array(100000, false),
                     lean_nat_shiftl(lean_box(1), lean_box(145)), bytes(2, 'b')};
        lean_array_set_core(in.bits[1], 0, lean_box(1));
        for (unsigned c = 0; c < sizeof(cases)/sizeof(*cases); ++c) {
            uint64_t ref = 0;
            for (unsigned r = 0; r < 8; ++r) {
                for (unsigned pos = 0; pos < 2; ++pos) {
                    unsigned k = pos ^ (r & 1);
                    uint64_t start = now();
                    uint64_t sum = batch(&impl[k], &in, cases[c].id, cases[c].calls);
                    uint64_t ns = now() - start;
                    if (!r && !pos) ref = sum;
                    CHECK(sum == ref);
                    if (r) printf("sample %s %u %u %" PRIu64 " %" PRIu64 "\n",
                                  cases[c].name, k, cases[c].calls, sum, ns);
                }
            }
            fflush(stdout);
        }
        for (unsigned j = 0; j < 2; ++j) {
            lean_dec(in.uri[j]);
            lean_dec(in.bits[j]);
        }
        lean_dec(in.atoms);
        lean_dec(in.gates);
        lean_dec(in.xs);
        lean_dec(in.big);
        lean_dec(in.prefix);
    }
    return lean_io_result_mk_ok(lean_box(0));
}
