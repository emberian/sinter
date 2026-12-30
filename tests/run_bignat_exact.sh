#!/usr/bin/env bash
# -- SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
mkdir -p build/bignat
LEAN_NUM_THREADS=2 lake env env LEAN_NUM_THREADS=2 lean -o build/bignat/Exact.olean tests/bignat_exact.lean
dir=build/bignat
root=$(LEAN_NUM_THREADS=2 lean --print-prefix)
lib=$root/lib/lean/Init
compiler=${SINTERC:-.lake/build/bin/sinterc}
for entry in exactFactorial fieldTest fieldModulus exactArithmetic exactAlias exactShift exactSigned exactIntProd exactWord exactEq exactCompare exactOps exactSignedOrd; do
  "$compiler" compile-olean "$lib/Prelude.olean" "$dir/Exact.olean" --entry "$entry" --exe -o "$dir/$entry" || exit 1
done
"$compiler" compile-olean "$lib/Prelude.olean" "$dir/Exact.olean" --entry exactFactorial \
  --full-runtime --out-dir "$dir" --name numbers
python3 - <<'PY'
import math,subprocess,random
d='build/bignat/'
invocations=0
def check(fn,*args,want):
    global invocations
    invocations+=1
    p=subprocess.run([d+fn,*map(str,args)],capture_output=True,timeout=10)
    actual=p.stdout.strip().decode()
    expected=" ".join(map(str,want)) if type(want)==tuple else str(want)
    assert (p.returncode,actual)==(0,expected),(fn,args,p.returncode,actual,expected,p.stderr[:200])
    if fn in ['exactFactorial','fieldTest','fieldModulus']: print(fn,args,actual)
P=2**255-19
check('exactFactorial',100,want=math.factorial(100))
check('fieldModulus',want=P)
check('fieldTest',7,want=(1<<128)+77)
rng=random.Random(4255)
pairs=[(0,0),(0,1),(6,3),(2**62-1,1),(2**62,2**62-1),(2**61,2**61-1),(2**128,0),(2**255-19,19),(2**256-1,2**128-1),(2**128,2**128)]+[(rng.getrandbits(rng.randrange(1,650)),rng.getrandbits(rng.randrange(1,400))) for _ in range(25)]
for x,y in pairs:
    check('exactArithmetic',x,y,want=divmod(x,y) if y else (0,x))
    check('exactAlias',x,want=(2*x,x))
    check('exactEq',x,y,want=int(x==y))
    check('exactCompare',x,y,want=(int(x<y),int(x<=y)))
    check('exactOps',x,y,want=(x+y,max(x-y,0)))
    check('exactSignedOrd',x,y,want=int(x<y))
    check('exactSigned',x,y,want=tuple(map(abs,divmod(-1-x,y))) if y else (0,1+x))
    check('exactIntProd',x,y,want=abs((-x-1)*y-(-x-1+y)))
    check('exactWord',x,want=x%(1<<64))
    for k in [0,1,61,62,63,64,65,128,255,530]:
        check('exactShift',x,k,want=(x<<k,x>>k))
check('exactShift',0,2**128,want=(0,0))
print('PASS',invocations,'standalone invocations')

import ctypes as C
lib=C.CDLL(d+'libnumbers.so')
U=C.c_uint64
size=1<<24
heap=(U*(size//8))()
work=(U*(size//8))()
views=(U*8)(C.addressof(heap),size-1,size,0,C.addressof(work),size-1,size,0)
heap[0],heap[1]=128,size

def call(name,*args):
    f=getattr(lib,name)
    f.argtypes=[C.c_void_p]+[U]*len(args)
    f.restype=U
    return f(views,*args)

def release(p):
    queued=call('mach_drop_lazy',p)
    if queued:
        assert call('mach_drain_drops',1)==1
    assert heap[2]==0

def small(x,signed):
    return -(1<<61)<=x<1<<61 if signed else 0<=x<1<<62

def box(x,signed=False,extra=0):
    if small(x,signed):
        return U(2*x+1).value
    n=(abs(x).bit_length()+63)//64
    p=call('nat_alloc',n+extra)
    k=p//8
    assert heap[k]==0xfffb00000001
    heap[k]=(0xfff9 if x<0 else 0xfffb)<<32|1
    heap[k+1]=n
    for i in range(n):
        heap[k+3+i]=abs(x)>>(64*i)
    return p

def read(p,signed=False):
    if p&1:
        x=(C.c_int64(p).value if signed else p)//2
        assert small(x,signed)
        return x
    assert 128<=p<size and p%8==0
    k=p//8
    hdr,n,cap=heap[k:k+3]
    assert hdr&0xffffffff==1 and hdr>>32 in ([0xfff9,0xfffb] if signed else [0xfffb])
    assert 0<n<=cap and heap[k+2+n]
    x=sum(heap[k+3+i]<<(64*i) for i in range(n))
    if hdr>>32==0xfff9:
        x=-x
    assert not small(x,signed)
    return x

# Require pointer identity for an exclusive allocation and distinct storage
# after retaining the same value. A live, even pointer in a limb is just data.
x=2**128+3
p=box(x,extra=1)
allocs=heap[3]
q=call('nat_add_slow',p,3)
assert p==q and read(p)==x+1 and heap[3]==allocs
assert call('mach_dup_val',p)==p and heap[p//8]&0xffffffff==2
r=call('nat_sub_slow',p,3)
assert r!=p and read(r)==x and read(p)==x+1
drops=heap[5]
victim=box((1<<64)+p)
release(victim)
assert read(p)==x+1 and heap[5]==drops+1
release(r)
release(p)
assert heap[5]==drops+3
# 4097 limbs exceed one 32 KiB Incinerator segment.
large=box(1<<(64*4096))
release(large)
again=box(1<<(64*4096))
assert large==again
release(again)
print('PASS COW, raw pointer alias, drop and multi-segment reuse')

tests=0
for x,y in pairs:
    for op,want in [('add',x+y),('sub',max(x-y,0)),('mul',x*y),('div',x//y if y else 0),
                    ('mod',x%y if y else x),('eq',x==y),('lt',x<y),('le',x<=y),
                    ('and',x&y),('or',x|y),('xor',x^y)]:
        r=call('nat_'+op+'_slow',box(x),box(y))
        assert read(r)==want,(op,x,y,read(r),want)
        release(r)
        tests+=1
    for a in [x,-x]:
        for b in [y,-y]:
            tq=(abs(a)//abs(b))*(-1 if a*b<0 else 1) if b else 0
            eq=(a//abs(b))*(-1 if b<0 else 1) if b else 0
            for op,want in [('add_slow',a+b),('sub_slow',a-b),('mul_slow',a*b),
                            ('eq_slow',a==b),('lt_slow',a<b),('le_slow',a<=b),
                            ('ediv',eq),('emod',a-eq*b),('tdiv',tq),('tmod',a-tq*b)]:
                r=call('int_'+op,box(a,True),box(b,True))
                assert read(r,True)==want,(op,a,b,read(r,True),want)
                release(r)
                tests+=1
print('PASS',tests,'direct numeric calls')
PY
