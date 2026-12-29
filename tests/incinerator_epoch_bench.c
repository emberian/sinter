/* /- SPDX-License-Identifier: AGPL-3.0-only -/ */
/* Host clock, OS thread, independent heap oracle and mimalloc baseline.
 * All Incinerator workloads and collection run in the emitted ELF.
 * Each invocation measures one cold heap in a fresh process. */
#define _GNU_SOURCE
#include <assert.h>
#include <dlfcn.h>
#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <time.h>

typedef uint64_t U;
typedef struct { void *base; U mask, length, pad; } View;
typedef U (*F0)(View *);
typedef U (*F1)(View *, U);
typedef U (*F2)(View *, U, U);
typedef U (*F4)(View *, U, U, U, U);
static View arena[5], worker[5];
static F0 collect;
static F1 chain, wide, promote, reserve, mark, sweep;
static F2 tree, ring, alloc, barrier;
static F4 tick, writes;
enum { SEG = 32768, HDR = 1024, OWN = 256, MARK = 512, SUMMARY = 768,
       SHIFT = 784, CAP = 800, LEASE = 816, SPAN = 832,
       POOL = 120, PHASE = 128, EPOCH = 136, ACK = 152, GRAY = 160,
       LOG = 3, N = 1000000, PAYLOAD = 50000000 };
#define CHECK(x) do { if (!(x)) { fprintf(stderr,"check failed at %d: %s\n",__LINE__,#x); abort(); } } while (0)
#define W(v,off) (((U *)(v).base)[(off)/8])
#define H(off) W(arena[0],off)
static U now(void) {
    struct timespec t;
    CHECK(clock_gettime(CLOCK_MONOTONIC_RAW, &t) == 0);
    return t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}
static void *symbol(void *lib, const char *name) {
    void *p = dlsym(lib, name);
    if (!p) { fprintf(stderr, "%s\n",dlerror()); exit(2); }
    return p;
}
static View view(U bytes) {
    void *p = mmap(NULL,bytes+16,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    CHECK(p != MAP_FAILED);
    return (View){p,bytes-1,bytes,0};
}
static void setup(void *lib) {
    const U sizes[] = {1<<27,1<<20,1024,1<<27,1<<25};
    for (int i=0; i<5; i++) worker[i] = arena[i] = view(sizes[i]);
    worker[2] = view(1024);
    W(worker[2],48) = 1;
    H(0) = 128;
    H(8) = sizes[0];
    collect = symbol(lib,"bench_collect");
    tree = symbol(lib,"bench_tree");
    chain = symbol(lib,"bench_chain");
    wide = symbol(lib,"bench_wide");
    ring = symbol(lib,"bench_ring");
    writes = symbol(lib,"bench_writes");
    alloc = symbol(lib,"mach_alloc_obj");
    reserve = symbol(lib,"mach_array_alloc");
    promote = symbol(lib,"mach_promote_shared_rc0");
    barrier = symbol(lib,"mach_satb_write_barrier");
    tick = symbol(lib,"mach_incin_handshake_tick");
    mark = symbol(lib,"mach_incin_mark_step");
    sweep = symbol(lib,"mach_sweep_segment2048");
}
static U seg(U p) { return p & ~(U)(SEG-1); }
static bool bit(U p, U map) {
    U s=seg(p), shift=H(s+SHIFT);
    if (!shift) return false;
    U i=(p-s-H(s+808))>>shift;
    CHECK(i < H(s+CAP));
    return (H(s+map+8*(i/64))>>(i%64))&1;
}
/* Walk extents independently, count real allocations and check every
 * summary and reserved bit, including the last incomplete word. */
static U audit(void) {
    U total=0, s=SEG;
    while (s < H(0)) {
        U span=H(s+SPAN);
        CHECK(span && !(span % SEG) && s+span<=H(0));
        if (H(s+SHIFT)) {
            U cap=H(s+CAP), sum=0;
            CHECK(H(s+LEASE)==0);
            for (U w=0;w<32;w++) {
                U a=H(s+8*w), o=H(s+OWN+8*w);
                U pad=cap<=64*w ? UINT64_MAX :
                    cap>=64*(w+1) ? 0 : UINT64_MAX<<(cap%64);
                CHECK((a & pad)==pad && (o & pad)==pad && !(o & ~a));
                CHECK(!H(s+MARK+8*w));
                sum |= (U)(a==UINT64_MAX)<<w;
                total += __builtin_popcountll(a & ~pad);
            }
            CHECK(sum==H(s+SUMMARY));
        }
        s+=span;
    }
    CHECK(s==H(0));
    return total;
}
static void empty(U bump) {
    CHECK(!H(PHASE) && !H(GRAY) && H(0)==bump && H(POOL)==SEG);
    CHECK(H(SEG+SPAN)==bump-SEG && !H(SEG+SHIFT) && !H(SEG+824));
    for (U h=48;h<120;h+=8) CHECK(!H(h));
    CHECK(!audit());
}

static void *(*mi_alloc)(size_t);
static void (*mi_release)(void *);
static U *mi_tree(U n, bool compact) {
    if (!n) return NULL;
    if (compact && n==1) {
        U *p=mi_alloc(16);
        p[0]=UINT64_C(0x0100000100000000); p[1]=n;
        return p;
    }
    U *a=mi_tree((n-1)/2,compact), *b=mi_tree(n/2,compact);
    U *p=mi_alloc(32);
    p[0]=UINT64_C(0x0102000100000000);
    p[1]=(U)a; p[2]=(U)b; p[3]=n;
    return p;
}
static void mi_drop(U *p) {
    if (!p) return;
    if (p[0]>>48==258) { mi_drop((U *)p[1]); mi_drop((U *)p[2]); }
    mi_release(p);
}
static void trees(void *lib,bool mi,const char *shape) {
    bool compact=!strcmp(shape,"mixed"), unary=!strcmp(shape,"16");
    CHECK(unary || compact || !strcmp(shape,"32"));
    U begin, built, end;
    if (mi) {
        mi_alloc=symbol(lib,"mi_malloc");
        mi_release=symbol(lib,"mi_free");
        int (*version)(void)=symbol(lib,"mi_version");
        printf("mi_version=%d ", version());
        U *p=NULL;
        begin=now();
        if (unary) {
            for (int i=0;i<N;i++) {
                U *q=mi_alloc(16);
                q[0]=UINT64_C(0x0001000100000000); q[1]=(U)p; p=q;
            }
        } else p=mi_tree(N,compact);
        built=now();
        if (unary) while (p) { U *q=(U *)p[1]; mi_release(p); p=q; }
        else mi_drop(p);
        end=now();
    } else {
        setup(lib);
        begin=now();
        U root=unary ? chain(arena,N) : tree(arena,N,compact);
        built=now();
        CHECK(root>SEG && (unary || H(root+24)==N));
        U bump=H(0);
        collect(arena);
        end=now();
        CHECK(H(24)==N);
        if (!compact) {
            U cap=unary ? 1984 : 992;
            CHECK(bump==SEG*(1+(N+cap-1)/cap));
        }
        empty(bump);
        printf("segments=%lu ",bump/SEG-1);
    }
    struct rusage r;
    CHECK(!getrusage(RUSAGE_SELF,&r));
    printf("%s %s n=%d build=%.3f release=%.3f ns/node=%.3f peak_MB=%.3f\n",
        mi?"mimalloc":"incinerator",shape,N,(built-begin)/(double)N,
        (end-built)/(double)N,(end-begin)/(double)N,r.ru_maxrss*1024.0/1e6);
}
static void churn(void) {
    U a=chain(arena,PAYLOAD/16), bump=H(0), count=bump/SEG-1;
    CHECK(count==(PAYLOAD+31743)/31744 && seg(a)==bump-SEG);
    collect(arena);
    empty(bump);
    U b=wide(arena,PAYLOAD/128);
    CHECK(seg(b)==seg(a) && H(0)==bump);
    for (U s=SEG;s<bump;s+=SEG) CHECK(H(s+SHIFT)==7 && H(s+CAP)==248);
    collect(arena);
    empty(bump);
    U p=reserve(arena,9000);
    CHECK(p==SEG+HDR && H(SEG+SPAN)==3*SEG && H(0)==bump);
    promote(arena,p);
    collect(arena);
    empty(bump);
    printf("churn bytes=%d segments=%lu matched=%lu bump_delta=%lu array_segments=3\n",
        PAYLOAD,count,count,H(0)-bump);
}

static atomic_uint sync_state;
static U write_slot, target;
static void *mutate(void *unused) {
    (void)unused;
    while (!atomic_load(&sync_state)) sched_yield();
    writes(worker,write_slot,target,1,100);
    atomic_store(&sync_state,2);
    while (atomic_load(&sync_state)==2) sched_yield();
    writes(worker,write_slot,target,1,49900);
    atomic_store(&sync_state,4);
    return NULL;
}
static U advance(U id,U budget) { return tick(arena,id,2,H(EPOCH),budget); }
static void check_ring(U root,U count,bool live,U raw) {
    U p=root;
    for (U i=0;i<count;i++) {
        CHECK(p>=SEG && p<H(0) && (i==0 || p!=root));
        CHECK(bit(p,0)==live && !bit(p,OWN));
        CHECK(!(uint32_t)H(p) && H(p+24)==raw);
        CHECK(H(H(p+16)+8)==p && H(H(p+8)+16)==p);
        p=H(p+16);
    }
    CHECK(p==root);
}
static void cycles(void) {
    /* The first half has no incoming pointer. The live half is reached
     * through a local array, a register root and a disappearing edge. */
    U dead=ring(arena,50000,1);
    U live=ring(arena,40000,dead);
    U snapshot=ring(arena,10000,dead);
    U holder=reserve(arena,9000);
    H(holder+8)=1; H(holder+24)=live; H(holder+32)=dead;
    U root=alloc(arena,1,1);
    H(root+8)=snapshot;
    promote(arena,root);
    W(arena[LOG],8)=8; W(arena[LOG],16)=root;
    U epoch=H(EPOCH);
    CHECK(advance(0,1)==1);
    CHECK(tick(arena,1,2,epoch,1)==1 && !H(ACK));
    CHECK(advance(0,1)==1 && advance(0,1)==1 && H(ACK)==1);
    CHECK(advance(1,1)==2 && advance(0,1)==2 && advance(1,1)==3);
    CHECK(!H(seg(live)+LEASE) && !H(seg(root)+LEASE));
    CHECK(mark(arena,0)==0 && mark(arena,1)==1 && bit(root,MARK));
    /* The root is marked, but its only edge has not yet been read. */
    barrier(worker,root+8,1);
    CHECK(W(worker[LOG],worker[LOG].length/64)==8);
    write_slot=root+8; target=live;
    pthread_t thread;
    CHECK(!pthread_create(&thread,NULL,mutate,NULL));
    atomic_store(&sync_state,1);
    while (atomic_load(&sync_state)==1) sched_yield();
    U steps=0, overlap=0;
    atomic_store(&sync_state,3);
    for (;;) {
        U n=mark(arena,17);
        CHECK(n<=17);
        steps+=n;
        if (atomic_load(&sync_state)==3) overlap+=n;
        if (n<17) break;
    }
    CHECK(!pthread_join(thread,NULL));
    CHECK(overlap && !bit(snapshot,MARK) && bit(live,MARK));
    /* Final publication reopens Mark for the deleted edge. */
    CHECK(advance(0,17)==3 && advance(1,17)==3 && H(GRAY));
    for (U i=0;H(PHASE);i++) {
        CHECK(i<100000);
        advance(i%2,101);
    }
    CHECK(audit()==50002 && H(root+8)==live && H(holder+24)==live);
    check_ring(dead,50000,false,1);
    check_ring(live,40000,true,dead);
    check_ring(snapshot,10000,true,dead);
    /* Removing the explicit root releases both it and floating garbage.
     * Only the owned array keeps the other ring alive this time. */
    W(arena[LOG],8)=0;
    collect(arena);
    CHECK(audit()==40001 && !bit(root,0));
    check_ring(live,40000,true,dead);
    check_ring(snapshot,10000,false,dead);
    promote(arena,holder);
    collect(arena);
    empty(H(0));
    printf("cycles n=100000 writes=50001 concurrent_mark_units=%lu mark_units=%lu "
           "dead_reclaimed=50000 snapshot_preserved=10000 live_preserved=40000 final_live=0\n",
           overlap,steps);
}
/* Lost-edge negative control and a partially scanned, shared array.
 * The unlogged trial checks only allocation bits after the cut. */
static void mutation_test(bool log) {
    U a=reserve(arena,9000);
    U old=ring(arena,2,1);
    U later=ring(arena,3,1);
    U spare=ring(arena,4,1);
    H(a+8)=8192;
    for (U i=0;i<8192;i++) H(a+24+i*8)=1;
    H(a+24+8191*8)=old;
    H(a+24+8192*8)=spare;
    promote(arena,a);
    W(arena[LOG],8)=8; W(arena[LOG],16)=a;
    CHECK(advance(0,1)==1 && advance(0,1)==1 && advance(1,1)==2);
    CHECK(advance(1,1)==2 && advance(0,1)==3);
    CHECK(mark(arena,3)==3 && H(168)==a+40 && H(176)==a+24+8192*8);
    if (log) barrier(arena,a+24+8191*8,1);
    else H(a+24+8191*8)=1;
    barrier(arena,a+24,later);
    for (U i=0; H(PHASE);i++) {
        CHECK(i<10000);
        advance(i%2,32);
    }
    CHECK(bit(old,0)==log && bit(later,0) && !bit(spare,0));
    CHECK(audit()==(log ? 6 : 4));
    W(arena[LOG],8)=0;
    collect(arena);
    empty(H(0));
}
static void early_logs(void) {
    U a=ring(arena,2,1), b=ring(arena,2,1);
    U cell=alloc(arena,1,2);
    H(cell+8)=a; H(cell+16)=b;
    CHECK(advance(0,1)==1);
    barrier(worker,cell+8,1);
    CHECK(advance(0,1)==1 && advance(1,1)==2);
    barrier(worker,cell+16,1);
    CHECK(advance(0,1)==2 && advance(1,1)==3);
    for (U i=0; H(PHASE);i++) {
        CHECK(i<10000);
        advance(i%2,1);
    }
    CHECK(audit()==5 && bit(a,0) && bit(b,0));
    promote(arena,cell);
    collect(arena);
    empty(H(0));
    printf("Sync1/Sync2 log, missing-barrier control, insertion and array continuation passed\n");
}
static void partial_lists(void) {
    U a=alloc(arena,1,0);
    for (U i=1;i<1984;i++) CHECK(alloc(arena,1,0)==a+i*16);
    U b=alloc(arena,1,0);
    CHECK(H(48)==seg(b) && H(seg(b)+LEASE));
    promote(arena,a);
    CHECK(sweep(arena,a)==0xfffffffe && H(seg(b)+824)==seg(a));
    for (U i=1;i<1984;i++) promote(arena,a+i*16);
    CHECK(sweep(arena,a)==0 && H(48)==seg(b) && !H(seg(b)+824));
    CHECK(alloc(arena,1,0)==b+16);
    promote(arena,b);
    promote(arena,b+16);
    collect(arena);
    empty(H(0));
    /* Free the middle extent last so it must merge both neighbours. */
    U x=reserve(arena,1000), y=reserve(arena,1000), z=reserve(arena,1000);
    CHECK(y==x+SEG && z==y+SEG);
    promote(arena,z); sweep(arena,z);
    promote(arena,x); sweep(arena,x);
    promote(arena,y); sweep(arena,y);
    empty(H(0));
    CHECK(reserve(arena,9000)==x);
    printf("non-head unlink, active lease, two-sided extent merge passed\n");
}
int main(int argc,char **argv) {
    CHECK(argc>=3);
    void *lib=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL);
    if (!lib) { fprintf(stderr,"%s\n",dlerror()); return 2; }
    if (argc==4) trees(lib,!strcmp(argv[2],"mi"),argv[3]);
    else {
        setup(lib);
        if (!strcmp(argv[2],"cycles")) cycles();
        else if (!strcmp(argv[2],"edges")) {
            mutation_test(true); mutation_test(false); early_logs(); partial_lists();
        }
        else if (!strcmp(argv[2],"churn")) churn();
        else return 2;
    }
    return 0;
}
