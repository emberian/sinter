// SPDX-License-Identifier: AGPL-3.0-only
#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef uint64_t U;
typedef struct { void *base; U mask, length, pad; } View;
typedef U (*F1)(View *, U);
typedef U (*F2)(View *, U, U);
typedef U (*F3)(View *, U, U, U);
typedef U (*F4)(View *, U, U, U, U);
enum { N=8, SEG=32768, ROUNDS=64, BATCH=256, HEAP=1<<26 };
static View views[N][5];
static F1 drop,drain,remote,reserve,promote;
static F2 alloc,push;
static F3 update,add;
static F4 tick,transfer;
static pthread_barrier_t gate;
static U targets[N], arrays[N], received[N], deleted[N], roots[N];
#define CHECK(c) do { if (!(c)) { fprintf(stderr,"line %d failed %s\n",__LINE__,#c); abort(); } } while (0)
#define W(v,k) (((U *)(v).base)[(k)/8])
#define H(k) W(views[0][0],k)
static U observe(U offset) { return __atomic_load_n(&H(offset),__ATOMIC_ACQUIRE); }
static void sync_all(void) {
  int r = pthread_barrier_wait(&gate);
  CHECK(!r || r == PTHREAD_BARRIER_SERIAL_THREAD);
}
static View arena(U bytes) {
  void *p = aligned_alloc(64,bytes+64);
  CHECK(p);
  memset(p,0,bytes+64);
  return (View){p,bytes-1,bytes,0};
}
static U segment(U p) { return p & ~(U)(SEG-1); }
static U bit(U p, U map) {
  U s=segment(p), i=(p-s-H(s+808))>>H(s+784);
  CHECK(i<H(s+800));
  return (observe(s+map+8*(i/64))>>(i%64))&1;
}
static void release(View *v,U p) {
  CHECK(drop(v,p)==1);
  CHECK(drain(v,32)>=1);
}
static void traffic(View *v, U id, U round) {
  U dst=(id+1)%N, src=(id+N-1)%N;
  for (U j=0;j<BATCH;j++) {
    U stamp=1+round*BATCH+j, p=alloc(v,11,0x200);
    CHECK(p>=SEG && !(p&7) && H(segment(p)+840)==id);
    H(p+8)=stamp*N+id;
    H(p+16)=~H(p+8);
    while (transfer(v,0,id,dst,p)!=1) sched_yield();
    U q;
    while ((q=transfer(v,1,0,id,0))==1) sched_yield();
    CHECK(H(q+8)==stamp*N+src && H(q+16)==~H(q+8));
    CHECK((uint32_t)H(q)==1 && H(segment(q)+840)==src);
    received[id]++;
    release(v,q);
    CHECK(update(v,arrays[id],0,targets[(j+id)%N])==arrays[id]);
    CHECK(H(arrays[id]+24)==targets[(j+id)%N]);
    add(v,24576-16,1,0);
  }
}
static void acknowledge(View *v,U id,U phase) {
  U epoch=observe(136);
  CHECK(observe(128)==phase);
  // The runtime is the only mechanism aggregating the eight votes.
  // The next barrier is after publication, so a lost vote times out.
  do {
    tick(v,id,N,epoch,7);
    if (observe(256*id+216)==epoch) break;
  } while (observe(136)==epoch);
  while (observe(136)==epoch) sched_yield();
  CHECK(observe(136)==epoch+1 && observe(256*id+216)==epoch);
  sync_all();
  if (!id) {
    CHECK(!H(152));
    for (U i=0;i<N;i++) CHECK(H(256*i+216)==epoch);
  }
  sync_all();
}
static void cycle(View *v,U id,U round,int run) {
  if (!id) CHECK(tick(v,0,N,H(136),7)==1);
  sync_all();
  acknowledge(v,id,1);
  if (run && !round) {
    // Remove the last reference before the collector snapshots the array.
    CHECK(update(v,arrays[id],1,1)==arrays[id]);
    CHECK(bit(deleted[id],512));
  }
  if (run) traffic(v,id,round);
  acknowledge(v,id,2);
  if (run) {
    for (U i=0;i<N;i++) CHECK(bit(targets[i],512));
    // Explicit roots should be on the gray stack. More than one
    // seven-unit tick is needed to pop and scan these eight objects.
    CHECK(observe(160)>=8*N);
    sync_all();
    traffic(v,id,round+1);
  }
  do { acknowledge(v,id,3); } while (observe(128)==3);
  CHECK(observe(128)==4);
  sync_all();
  if (!id) {
    while (observe(128)==4) tick(v,0,N,H(136),7);
    CHECK(!H(128) && !H(152) && !H(160));
  }
  sync_all();
}
// Seven simultaneous publishers target one empty mailbox. Losers
// retain their unique RC and can free the packet immediately.
static void contend(View *v,U id) {
  static U sent[N];
  U p=id ? alloc(v,11,0x200) : 0;
  if (id) H(p+8)=id;
  sync_all();
  if (id) {
    U result=transfer(v,0,id,0,p);
    CHECK(result==1 || result==p);
    sent[id]=(result==1);
    if (!sent[id]) { CHECK((uint32_t)H(p)==1); release(v,p); }
  }
  sync_all();
  if (!id) {
    U total=0;
    for (U k=1;k<N;k++) total+=sent[k];
    CHECK(total==1);
    U q=transfer(v,1,0,0,0);
    CHECK(q>=SEG && H(q+8)<N && sent[H(q+8)]);
    release(v,q);
  }
  sync_all();
}
static void *worker(void *arg) {
  U id=(uintptr_t)arg;
  View *v=views[id];
  // Put every target in one mark word. The first concurrent updates
  // must preserve all eight independently claimed bits.
  if (!id) for (U k=0;k<N;k++) {
    U obj=alloc(v,12,256);
    H(obj+8)=0x11110000+k;
    targets[k]=promote(v,obj);
    CHECK(segment(obj)==segment(targets[0]) && (uint32_t)H(obj)==0);
  }
  sync_all();
  U root=alloc(v,13,1);
  H(root+8)=targets[id];
  roots[id]=promote(v,root);
  CHECK((uint32_t)H(root)==0);
  U row=id*(v[3].length/64);
  W(v[3],row+8)=8;
  W(v[3],row+16)=root;
  U disappearing=alloc(v,14,256);
  H(disappearing+8)=0xcccc0000+id;
  deleted[id]=promote(v,disappearing);
  arrays[id]=push(v,push(v,reserve(v,4),1),deleted[id]);
  sync_all();
  contend(v,id);
  for (U round=0;round<ROUNDS;round+=2) {
    U big=reserve(v,9000);
    CHECK(H(segment(big)+832)==3*SEG);
    H(big+24+8999*8)=0x123456780000ULL+id;
    sync_all();
    CHECK(H(big+24+8999*8)==0x123456780000ULL+id);
    release(v,big);
    cycle(v,id,round,1);
    CHECK(H(targets[id]+8)==0x11110000+id);
    CHECK(bit(roots[id],0) && H(roots[id]+8)==targets[id]);
    if (!round) CHECK(bit(deleted[id],0) && H(deleted[id]+8)==0xcccc0000+id);
  }
  W(v[3],row+8)=0;
  release(v,arrays[id]);
  sync_all();
  remote(v,id);
  sync_all();
  cycle(v,id,0,0);
  return NULL;
}
static void audit(void) {
  U count=0, end=H(0);
  CHECK(end<=HEAP && H(24576)==N*ROUNDS*BATCH);
  for (U i=0;i<N;i++) {
    CHECK(received[i]==ROUNDS*BATCH && !W(views[i][2],64+8*i));
    CHECK(!H(256*i+16) && !H(256*i+208));
    for (U h=48;h<120;h+=8) CHECK(!H(256*i+h));
  }
  unsigned char seen[HEAP/SEG]={0};
  for (U p=H(120);p;p=H(p+824)) {
    CHECK(p>=SEG && p<end && !(p%SEG) && !H(p+784));
    U span=H(p+832);
    CHECK(span && !(span%SEG) && span<=end-p);
    for (U q=p;q<p+span;q+=SEG) { CHECK(!seen[q/SEG]++); count++; }
  }
  CHECK((1+count)*SEG==end);
  printf("threads=%d transfers=%u updates=%u epochs=%"PRIu64" pooled_segments=%"PRIu64
         " lost_acks=0 corruption=0 leaks=0\n",N,N*ROUNDS*BATCH,N*ROUNDS*BATCH+N,H(136),count);
}
int main(int argc,char **argv) {
  alarm(120);
  CHECK(argc==2);
  void *lib=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL);
  CHECK(lib);
#define LOAD(f,n) CHECK((f=dlsym(lib,n)))
  LOAD(alloc,"mach_alloc_obj"); LOAD(drop,"mach_drop_lazy"); LOAD(drain,"mach_drain_drops");
  LOAD(remote,"mach_incin_drain_remote"); LOAD(reserve,"mach_array_alloc");
  LOAD(promote,"mach_promote_shared_rc0"); LOAD(push,"mach_array_push"); LOAD(update,"mach_array_set");
  LOAD(transfer,"mach_domain_channel_transfer"); LOAD(tick,"mach_incin_handshake_tick"); LOAD(add,"add");
  View *v=views[0];
  v[0]=arena(HEAP); v[2]=arena(1024); v[3]=arena(1<<20); v[4]=arena(1<<20);
  H(0)=128; H(8)=HEAP;
  F3 store,load,cas,sub,band,bor,bxor,swap;
  LOAD(store,"store"); LOAD(load,"load"); LOAD(cas,"cas"); LOAD(sub,"sub");
  LOAD(band,"band"); LOAD(bor,"bor"); LOAD(bxor,"bxor"); LOAD(swap,"swap");
  U i=HEAP+24579;
  CHECK(store(v,i,8,0)==8 && load(v,i,0,0)==8);
  CHECK(cas(v,i,7,99)==8 && cas(v,i,8,12)==8);
  CHECK(add(v,i,3,0)==12 && sub(v,i,4,0)==15 && band(v,i,6,0)==11);
  CHECK(bor(v,i,8,0)==2 && bxor(v,i,12,0)==10 && swap(v,i,0,0)==6 && !H(24592));
  pthread_t threads[N];
  CHECK(!pthread_barrier_init(&gate,NULL,N));
  for (U k=0;k<N;k++) {
    if(k) memcpy(views[k],v,sizeof(views[k]));
    views[k][1]=arena(65536); W(views[k][1],0)=k;
    CHECK(!pthread_create(&threads[k],NULL,worker,(void*)(uintptr_t)k));
  }
  for (U k=0;k<N;k++) CHECK(!pthread_join(threads[k],NULL));
  audit();
  for (U k=0;k<N;k++) free(views[k][1].base);
  for (int k=0;k<5;k++) if (k!=1) free(v[k].base);
  pthread_barrier_destroy(&gate);
  dlclose(lib);
}
