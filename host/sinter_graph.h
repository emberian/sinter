// SPDX-License-Identifier: AGPL-3.0-only
// Demand-driven x86-64 lowering of DecisionGraph.Term. Private to the
// single-threaded socket loop in sinter_worker.c. The worker dies on UD2,
// resource exhaustion or an unsupported demand. No signal handler can
// resume a failed evaluation, and the kernel discards the whole session.
#include <time.h>
#include <unistd.h>

typedef lean_object Obj;
typedef struct GraphCell Cell;
typedef struct GraphOp Op;
typedef Cell **Env;
typedef Cell *(*Native)(Env);
struct GraphCell {
    Op *op;
    // Saturated data, partial applications and lambda captures use
    // reverse order so env[0] is always the most recent binder.
    union { Env env; Obj *nat; };
    size_t supplied;
};
enum { COLD, DELAY, LAMBDA, CTOR, REC, PRIM, NAT, ERASED, BOUND, REF };
struct GraphOp {
    int kind;
    size_t arity, params;
    const char *name;
    Native run;
    Cell *body;
    Obj *rules;
};
typedef struct {
    Obj *row;
    Cell *entry;
} GraphDecl;
enum { MAX_DECLS = 65536, MAX_ARGS = 1024, MAX_CODE = 1<<23 };
static GraphDecl decls[MAX_DECLS];
static Cell globals[MAX_DECLS];
static size_t ndecs, gbytes, gcompiled;
static Op cold = {.kind=COLD}, numeral = {.kind=NAT}, dead = {.kind=ERASED};
static Op index_op = {.kind=BOUND}, ref_op = {.kind=REF};
static Cell erased = {.op=&dead};
static Op *boolean[2], *zero_ctor, *succ_ctor;
static Cell *bits_ctor;
static Op *list_nil, *list_cons;
static uint64_t compile_ns;

static uint64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC,&t);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}

static int tracing;
static _Noreturn void refuse(const char *why, const char *where) {
    if (tracing) fprintf(stderr,"sinter: graph refusal %s (%s)\n",why,where ? where : "?");
    _exit(2);
}

#define FIELD(x,i) lean_ctor_get((x),(i))
static size_t small(Obj *n) {
    if (!lean_is_scalar(n) || lean_unbox(n) >= MAX_DECLS) refuse("index",NULL);
    return lean_unbox(n);
}
static const char *row_name(size_t id) {
    return lean_string_cstr(FIELD(decls[id].row,1));
}
// Declaration descriptors and their RX pages live for the session.
// The synthetic root owns no session state, so reclaim its storage and
// code at the end of each call, before releasing its Lean literals.
struct Temporary { struct Temporary *next; };
static struct Temporary *temporary;
static int building_root;
static void *descriptor(size_t n) {
    if (building_root) {
        struct Temporary *head = calloc(1,sizeof(*head)+n);
        if (!head) refuse("root allocation",NULL);
        head->next = temporary;
        temporary = head;
        return head+1;
    }
    void *p = calloc(1,n);
    if (!p) refuse("allocation",NULL);
    return p;
}

// Fresh region per evaluation. Lean Nat owns the arbitrary-precision limbs.
static char *region;
static size_t used, cap = (size_t)2<<30;
static void *alloc_words(size_t n) {
    if (n > cap-used) refuse("heap",NULL);
    void *p = region + used;
    used += n;
    return p;
}
struct BigNatLink { Obj *n; struct BigNatLink *next; };
static struct BigNatLink *owned;
static Cell *number(Obj *n) {
    if (!lean_is_scalar(n)) {
        struct BigNatLink *link = alloc_words(sizeof(*link));
        *link = (struct BigNatLink){n,owned};
        owned = link;
    }
    Cell *r = alloc_words(sizeof(Cell));
    *r = (Cell){.op=&numeral, .nat=n};
    return r;
}
static Cell *force(Cell *);
static Cell *apply(Cell *,size_t,Env);
static Cell *capture(Env outer,Cell *desc) {
    Cell *r = alloc_words(sizeof(Cell));
    *r = (Cell){.op=desc->op,.env=outer};
    return r;
}
static Cell *load(Cell *desc, Env outer) {
    if (desc->op == &index_op) return outer[desc->supplied];
    if (desc->op == &ref_op) return globals + desc->supplied;
    if (desc->op->kind == DELAY || desc->op->kind == LAMBDA) return capture(outer,desc);
    return desc;
}
static Cell *bind_value(Env outer, Cell *value, size_t depth, Cell *body) {
    Env e = alloc_words(sizeof(Cell*)*(depth+1));
    e[0] = value;
    if (depth) memcpy(e+1,outer,depth*sizeof(Cell*));
    return load(body,e);
}
static Cell *project(Cell *x,size_t index) {
    x = force(x);
    Op *o = x->op;
    if (o->kind != CTOR || x->supplied != o->arity || index >= o->arity-o->params)
        refuse("projection",o->name);
    return x->env[o->arity-1-o->params-index];
}

// Register allocation for a spine: RBX is the lexical environment. Arguments
// are lazy cells on the native stack in source order. All displacements,
// arities and global indices are checked before the page becomes executable.
// No jump address or opcode comes from the input.
static unsigned char staging[MAX_CODE];
static size_t cursor;
static unsigned char *page;
static void emit(const void *bytes,size_t n) {
    if (n > MAX_CODE-cursor) refuse("code size",NULL);
    memcpy(staging+cursor,bytes,n);
    cursor += n;
}
#define X(...) emit((unsigned char[]){__VA_ARGS__},sizeof((unsigned char[]){__VA_ARGS__}))
static void imm32(uint32_t n) { emit(&n,4); }
static void imm64(uintptr_t n) { emit(&n,8); }
static void call_runtime(uintptr_t fn) { X(0x48,0xb8); imm64(fn); X(0xff,0xd0); }
#define CALL(fn) call_runtime((uintptr_t)(fn))

static void emit_load(Cell *d) {
    if (d->op == &index_op) {
        X(0x48,0x8b,0x83); imm32(8*d->supplied); // mov rax,[rbx+8*i]
    } else if (d->op->kind == DELAY || d->op->kind == LAMBDA) {
        X(0x48,0x89,0xdf,0x48,0xbe); imm64((uintptr_t)d);
        CALL(capture);
    } else {
        if (d->op == &ref_op) d = globals+d->supplied;
        X(0x48,0xb8); imm64((uintptr_t)d);
    }
}
static const char *compiling;
static Cell *compile_term(Obj *t, size_t depth) {
    if (depth > MAX_ARGS) refuse("binder depth",compiling);
    int tag = lean_obj_tag(t);
    if (tag == 7) return &erased;
    Cell *d = descriptor(sizeof(Cell));
    if (tag == 0 || tag == 1) {
        size_t i = small(FIELD(t,0));
        if (i >= (tag ? ndecs : depth)) refuse("unbound",compiling);
        d->op = tag ? &ref_op : &index_op;
        d->supplied = i;
        return d;
    }
    if (tag == 2) {
        d->op = &numeral;
        d->nat = FIELD(t,0);
        return d;
    }
    Op *o = d->op = descriptor(sizeof(Op));
    o->name = compiling;
    if (tag == 4) {
        o->kind = LAMBDA;
        o->arity = small(FIELD(t,0));
        if (o->arity == 0) refuse("empty lambda",compiling);
        o->params = depth;
        o->body = compile_term(FIELD(t,1),depth+o->arity);
        return d;
    }
    o->kind = DELAY;
    o->params = depth;
    Cell *head = NULL, *body = NULL, **args = NULL;
    size_t n = 0;
    if (tag == 3) {
        head = compile_term(FIELD(t,0),depth);
        Obj *xs = FIELD(t,1);
        n = lean_array_size(xs);
        if (!n || n > MAX_ARGS) refuse("arity",compiling);
        args = calloc(n,sizeof(Cell*));
        if (!args) refuse("arguments",compiling);
        for (size_t i = 0; i < n; ++i) args[i] = compile_term(lean_array_get_core(xs,i),depth);
    } else if (tag == 5) {
        head = compile_term(FIELD(t,0),depth);
        body = compile_term(FIELD(t,1),depth+1);
    } else if (tag == 6) {
        head = compile_term(FIELD(t,1),depth);
    }
    o->run = (Native)(page+cursor);
    if (tag == 8) {
        X(0x0f,0x0b); // .trap / UD2
        return d;
    }
    X(0x53,0x48,0x89,0xfb); // push rbx; mov rbx,rdi
    if (tag == 3) {
        size_t frame = (n*8+15) & ~(size_t)15;
        X(0x48,0x81,0xec); imm32(frame);
        for (size_t i = 0; i < n; ++i) {
            emit_load(args[i]);
            X(0x48,0x89,0x84,0x24); imm32(i*8);
        }
        free(args);
        emit_load(head);
        X(0x48,0x89,0xc7,0xbe); imm32(n);
        X(0x48,0x89,0xe2); CALL(apply);
        X(0x48,0x81,0xc4); imm32(frame);
    } else if (tag == 5) {
        emit_load(head);
        X(0x48,0x89,0xdf,0x48,0x89,0xc6,0xba); imm32(depth);
        X(0x48,0xb9); imm64((uintptr_t)body);
        CALL(bind_value);
    } else if (tag == 6) {
        emit_load(head);
        X(0x48,0x89,0xc7,0xbe); imm32(small(FIELD(t,0)));
        CALL(project);
    } else refuse("expression",compiling);
    X(0x5b,0xc3);
    return d;
}

static Cell *compile_block(Obj *t,const char *name) {
    uint64_t start = now_ns();
    compiling = name;
    cursor = 0;
    page = mmap(NULL,MAX_CODE,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (page == MAP_FAILED) refuse("mmap",name);
    Cell *d = compile_term(t,0);
    size_t size = (cursor+4095)&~(size_t)4095;
    if (size < MAX_CODE) munmap(page+size,MAX_CODE-size);
    if (size) {
        memcpy(page,staging,cursor);
        if (mprotect(page,size,PROT_READ|PROT_EXEC)) refuse("mprotect",name);
    }
    gbytes += cursor;
    ++gcompiled;
    compile_ns += now_ns()-start;
    return d;
}

enum Primitive {
    SUCC, ADD, SUB, MUL, DIV, MOD, POW, GCD, BEQ, BLE, LAND, LOR, XOR, SHL, SHR,
    BITS, QUOT_MK, QUOT_LIFT, LENGTH, GET, DROP
};
static const struct { const char *name; size_t arity; int op; } prims[] = {
    {"List.length",2,LENGTH}, {"List.get",3,GET}, {"List.drop",3,DROP},
    {"Nat.succ",1,SUCC}, {"Nat.add",2,ADD}, {"Nat.sub",2,SUB},
    {"Nat.mul",2,MUL}, {"Nat.div",2,DIV}, {"Nat.mod",2,MOD},
    {"Nat.pow",2,POW}, {"Nat.gcd",2,GCD}, {"Nat.beq",2,BEQ}, {"Nat.ble",2,BLE},
    {"Nat.land",2,LAND}, {"Nat.lor",2,LOR}, {"Nat.xor",2,XOR},
    {"Nat.shiftLeft",2,SHL}, {"Nat.shiftRight",2,SHR},
    {"System.Platform.getNumBits",1,BITS}, {"Quot.mk",3,QUOT_MK}, {"Quot.lift",6,QUOT_LIFT}
};
static size_t width;
static int demanded_bits;
static Obj *as_nat(Cell *v) {
    v = force(v);
    if (v->op->kind != NAT) refuse("expected Nat",v->op->name);
    return v->nat;
}
static Cell *primitive(Op *op,Env e) {
    // Walk the actual List spine. List.get has a Fin index. The
    // bound is proof-only, but a missing cons must still fail closed.
    if (op->params == LENGTH || op->params == GET || op->params == DROP) {
        size_t count = 0;
        Cell *xs = op->params == GET ? e[1] : e[0];
        Obj *limit = op->params == LENGTH ? NULL :
            as_nat(op->params == GET ? project(e[0],0) : e[1]);
        while (!limit || !lean_is_scalar(limit) || count < lean_unbox(limit)) {
            xs = force(xs);
            if (xs->op == list_nil) break;
            if (xs->op != list_cons || xs->supplied != 3) refuse("list spine",op->name);
            xs = xs->env[0];
            ++count;
        }
        if (op->params == LENGTH) return number(lean_box(count));
        if (op->params == DROP) return xs;
        xs = force(xs);
        if (xs->op != list_cons || xs->supplied != 3) refuse("list bound",op->name);
        return xs->env[1];
    }
    if (op->params == QUOT_MK) return e[0];
    if (op->params == QUOT_LIFT) return apply(e[2],1,e);
    if (op->params == BITS) {
        if (sizeof(size_t) != 8 || !bits_ctor) refuse("word size",NULL);
        demanded_bits = 1;
        Cell *args[] = {&erased,&erased,number(lean_box(width)),&erased};
        return apply(bits_ctor,4,args);
    }
    if (op->params == SUCC) return number(lean_nat_succ(as_nat(e[0])));
    Obj *a = as_nat(e[1]), *b = as_nat(e[0]);
    switch (op->params) {
    case ADD: return number(lean_nat_add(a,b));
    case SUB: return number(lean_nat_sub(a,b));
    case MUL: return number(lean_nat_mul(a,b));
    case DIV: return number(lean_nat_div(a,b));
    case MOD: return number(lean_nat_mod(a,b));
    case GCD: return number(lean_nat_gcd(a,b));
    case POW:
        if (!lean_is_scalar(b) || lean_unbox(b) > (1u<<20)) refuse("power",NULL);
        return number(lean_nat_pow(a,b));
    case LAND: return number(lean_nat_land(a,b));
    case LOR: return number(lean_nat_lor(a,b));
    case XOR: return number(lean_nat_lxor(a,b));
    case SHL:
        if (!lean_is_scalar(b) || lean_unbox(b) > (1u<<24)) refuse("shift",NULL);
        return number(lean_nat_shiftl(a,b));
    case SHR: return number(lean_nat_shiftr(a,b));
    case BEQ: case BLE: {
        int bit = op->params == BEQ ? lean_nat_dec_eq(a,b) : lean_nat_le(a,b);
        if (!boolean[bit]) refuse("Bool",NULL);
        Cell *r = alloc_words(sizeof(Cell));
        *r = (Cell){.op=boolean[bit]};
        return r;
    }
    default: refuse("primitive",op->name);
    }
}

// The rule is applied to parameters, motives, minors and the fields of
// the major premise. Indices and ctor parameters are not passed again.
static Cell *iota(Op *r,Env e) {
    Cell *major = force(e[0]);
    Op *ctor = major->op;
    size_t count = lean_array_size(r->rules);
    Cell *pred = NULL;
    if (ctor->kind == NAT) {
        ctor = lean_nat_dec_eq(major->nat,lean_box(0)) ? zero_ctor : succ_ctor;
        if (!ctor) refuse("Nat constructor",r->name);
        if (ctor == succ_ctor) pred = number(lean_nat_sub(major->nat,lean_box(1)));
    }
    for (size_t i = 0; i < count; ++i) {
        Obj *rule = lean_array_get_core(r->rules,i);
        size_t id = small(FIELD(rule,0));
        if (id >= ndecs || !decls[id].entry) refuse("rule",r->name);
        Op *c = decls[id].entry->op;
        // The kernel permits large elimination of a proof only for
        // singleton elimination. Its fields are themselves proofs.
        if (ctor == &dead) {
            size_t parent = small(FIELD(decls[id].row,4));
            if (count != 1 || parent >= ndecs || small(FIELD(decls[parent].row,7)) != 4)
                refuse("erased major",r->name);
        } else if (c != ctor) continue;
        size_t fields = c == succ_ctor ? 1 : c->arity - c->params;
        size_t n = r->params + fields;
        if (n > MAX_ARGS || (ctor != &dead && major->op->kind != NAT &&
             (ctor->kind != CTOR || major->supplied != ctor->arity))) refuse("major",r->name);
        Cell *args[n+1];
        for (size_t j = 0; j < r->params; ++j) args[j] = e[r->arity-1-j];
        for (size_t j = 0; j < fields; ++j)
            args[r->params+j] = pred ? pred : ctor == &dead ? &erased : major->env[fields-1-j];
        Cell *slot = r->body+i;
        if (!slot->op) *slot = *compile_block(FIELD(rule,1),r->name);
        return apply(load(slot,NULL),n,args);
    }
    refuse("no iota rule",r->name);
}

static Cell *apply(Cell *fn,size_t n,Env args) {
    while (n) {
        fn = force(fn);
        Op *o = fn->op;
        size_t have = fn->supplied;
        if (have >= o->arity) refuse("nonfunction",o->name);
        size_t take = n < o->arity-have ? n : o->arity-have;
        size_t saved = have + (o->kind == LAMBDA ? o->params : 0);
        Env e = alloc_words((saved+take)*sizeof(Cell*));
        for (size_t i=0; i<take; ++i) e[take-1-i] = args[i];
        if (saved) memcpy(e+take,fn->env,saved*sizeof(Cell*));
        n -= take;
        args += take;
        if (have+take < o->arity || o->kind == CTOR) {
            fn = alloc_words(sizeof(Cell));
            *fn = (Cell){.op=o,.env=e,.supplied=have+take};
        } else if (o->kind == LAMBDA) fn = load(o->body,e);
        else if (o->kind == REC) fn = iota(o,e);
        else if (o->kind == PRIM) fn = primitive(o,e);
        else refuse("head",o->name);
    }
    return fn;
}

static Cell *force(Cell *x) {
    Op *o = x->op;
    if (o == &cold) {
        size_t id = x-globals;
        GraphDecl *d = decls+id;
        if (!d->entry) d->entry = compile_block(FIELD(d->row,5),row_name(id));
        *x = *force(load(d->entry,NULL));
    } else if (o->kind == DELAY) {
        if (tracing && ((const uint8_t *)o->run)[0] == 0x0f)
            fprintf(stderr,"sinter: graph trap %s\n",o->name);
        *x = *force(o->run(x->env));
    }
    return x;
}

static void register_row(Obj *row) {
    size_t id = small(FIELD(row,0));
    if (decls[id].row) refuse("duplicate",NULL);
    lean_inc(row);
    decls[id].row = row;
    const char *s = row_name(id);
    if (strlen(s) + 1 != lean_string_size(FIELD(row,1))) refuse("embedded NUL",NULL);
    size_t kind = small(FIELD(row,7));
    Op *o = descriptor(sizeof(Op));
    o->arity = small(FIELD(row,2));
    o->params = small(FIELD(row,3));
    o->name = s;
    if (o->arity > MAX_ARGS || o->params > o->arity) refuse("arity",s);
    Cell *d = descriptor(sizeof(Cell));
    d->op = o;
    decls[id].entry = d;
    for (size_t i=0; i<sizeof(prims)/sizeof(*prims); ++i) {
        if (!strcmp(s,prims[i].name)) {
            o->kind = PRIM;
            o->params = prims[i].op;
            o->arity = prims[i].arity;
            if (o->params == SUCC) succ_ctor = o;
            return;
        }
    }
    if (kind == 0 || kind == 4) {
        decls[id].entry = NULL;
        free(d); free(o);
    } else if (kind == 1) {
        o->kind = CTOR;
        if (!strcmp(s,"Nat.zero")) {
            zero_ctor = &numeral;
            d->op = &numeral;
            free(o);
            d->nat = lean_box(0);
        }
        if (!strcmp(s,"Bool.false")) boolean[0] = o;
        if (!strcmp(s,"Bool.true")) boolean[1] = o;
        if (!strcmp(s,"Subtype.mk")) bits_ctor = d;
        if (!strcmp(s,"List.nil")) list_nil = o;
        if (!strcmp(s,"List.cons")) list_cons = o;
    } else if (kind == 2) {
        if (o->params >= o->arity) refuse("recursor",s);
        o->kind = REC;
        o->rules = FIELD(row,6);
        o->body = descriptor((1+lean_array_size(o->rules))*sizeof(Cell));
    } else if (kind == 3) {
        // Panic and unsupported quotient demands cannot return a value.
        decls[id].entry = compile_block(lean_box(8),s);
        free(d); free(o);
    } else refuse("row",s);
}

static int evaluate(Cell *root,size_t word_bits) {
    width = word_bits;
    demanded_bits = 0;
    used = 0;
    for (size_t i=0; i<ndecs; ++i) {
        if (!decls[i].row) refuse("missing row",NULL);
        globals[i] = (Cell){.op=&cold};
    }
    Cell *result = force(load(root,NULL));
    if (result->op->kind != CTOR || result->supplied) refuse("result",result->op->name);
    int b = result->op == boolean[1] ? 1 : result->op == boolean[0] ? 0 : -1;
    while (owned) {
        lean_dec(owned->n);
        owned = owned->next;
    }
    return b;
}
static int run_graph(Obj *rows,Obj *term,int trace) {
    tracing = trace;
    if (!region) {
        region = mmap(NULL,cap,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        if (region == MAP_FAILED) return -1;
    }
    gbytes = gcompiled = 0;
    compile_ns = 0;
    uint64_t start = now_ns();
    size_t n = lean_array_size(rows);
    if (n > MAX_DECLS-ndecs) return -1;
    ndecs += n;
    for (size_t i=0; i<n; ++i) register_row(lean_array_get_core(rows,i));
    uint64_t ready = now_ns();
    uint64_t registration = ready - start;
    compile_ns = 0;
    building_root = 1;
    Cell *entry = compile_block(term,"root");
    building_root = 0;
    unsigned char *root_page = page;
    size_t root_size = cursor;
    int bit = evaluate(entry,64);
    // getNumBits is opaque. An answer which depends on choosing the
    // native word width is not licensed by the logical subtype.
    if (demanded_bits && bit != evaluate(entry,32)) {
        if (trace) fprintf(stderr,"sinter: width-dependent result\n");
        bit = -1;
    }
    if (root_size) munmap(root_page,root_size);
    while (temporary) {
        struct Temporary *next = temporary->next;
        free(temporary);
        temporary = next;
    }
    if (trace) fprintf(stderr,"sinter: graph compiled=%zu bytes=%zu heap=%zu bits=%d jit_us=%lu eval_us=%lu\n",
                      gcompiled,gbytes,used,demanded_bits,(registration+compile_ns)/1000,(now_ns()-ready-compile_ns)/1000);
    return bit;
}
#undef FIELD
#undef X
#undef CALL
