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
for entry in exactFactorial fieldTest fieldModulus exactArithmetic exactAlias exactShift exactSigned exactIntProd exactWord exactFused exactLiteral exactDigits exactPred exactPredReuse exactResidue exactBits exactEq exactCompare exactOps exactSignedOrd exactFloat exactFloatLiteral; do
  "$compiler" compile-olean "$lib/Prelude.olean" "$dir/Exact.olean" --entry "$entry" --exe -o "$dir/$entry" || exit 1
done
"$compiler" compile-olean "$lib/Prelude.olean" "$lib/Data/SInt/Basic.olean" "$dir/Exact.olean" \
  --entry exactSignedWord --exe -o "$dir/exactSignedWord"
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
# Compare raw bits, including the carry to infinity and halfway cases
# whose sticky bit is separated from the guard by several zero limbs.
float_rng = random.Random(31025)
cases = {0,1,2**62-1,2**62,2**64-1,2**64,2**1024,2**1025}
for e in [53,54,61,62,63,64,65,116,117,118,126,127,128,129,255,511,1023]:
    ulp = 1 << (e-52)
    for base in [1<<e,(1<<e)+ulp,(2<<e)-ulp]:
        cases.update(base+ulp//2+delta for delta in (-1,0,1))
cases.update(float_rng.getrandbits(float_rng.randrange(1026)) for _ in range(96))
cases = sorted(cases)
oracle = subprocess.run(['lean','--run','tests/bignat_float_oracle.lean'],
    input=''.join(f'{n}\n' for n in cases),capture_output=True,text=True,check=True)
bits = list(map(int,oracle.stdout.splitlines()))
assert len(bits) == len(cases)
for n,expected in zip(cases,bits):
    check('exactFloat',n,want=expected)
check('exactFloatLiteral',want=bits[cases.index(2**64+2049)])
print('PASS',len(cases),'Float.ofNat cases and Float numeral vs native Lean')
for n in [0,1,2**62,2**63-1,2**63,2**64-1,2**64,2**192+123]:
    check('exactSignedWord',n,0,want=n%(2**64))
    check('exactSignedWord',0,n,want=(-n)%(2**64))
P=2**255-19
check('exactFactorial',100,want=math.factorial(100))
check('fieldModulus',want=P)
check('fieldTest',7,want=(1<<128)+77)
rng=random.Random(4255)
pairs=[(0,0),(0,1),(6,3),(2**62-1,1),(2**62,2**62-1),(2**61,2**61-1),(2**128,0),(2**255-19,19),(2**256-1,2**128-1),(2**128,2**128)]+[(rng.getrandbits(rng.randrange(1,650)),rng.getrandbits(rng.randrange(1,400))) for _ in range(25)]
for x,y in pairs + [(2**62-1,2**62-1),(2**62,3),(2**130+3,2**130+3),(3,7)]:
    check('exactLiteral',x,y,want=((x+y)%17,(x+y)%(2**62-1)))
    check('exactDigits',x,want=(x//64,x//4%16))
    check('exactPred',x,want=x-1 if x else 42)
    check('exactPredReuse',x,want=(x-1,x) if x else (0,42))
    check('exactResidue',x,want=41 if x%128==3 else 42)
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
    for m in [0, 1, 2**64-2**32+1, 2**160+5]:
        check('exactFused',x,y,m,want=(x*y%m,(x+y)%m) if m else (x*y,x+y))
    check('exactBits',x,64,want=(x&(1<<64),x|(1<<64)))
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

for n,expected in zip(cases,bits):
    x=box(n,extra=1)
    if not x&1:
        call('mach_dup_val',x)
    assert call('nat_to_float',x) == expected
    assert read(x) == n
    release(x)
print('PASS shared Nat conversion and reference counts')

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
# Exercise every normalization shift and quotient windows at radix
# boundaries, including a high estimate that needs two corrections.
windows = [(q*y + r, y)
           for B in (1 << 32, 1 << 64)
           for y in (B*B//2 + B-1, B*B-1, B**4//2 + B**3-1)
           for q in (B-3, B-1, B, B+1, B**3-1)
           for r in (0, 1, y-1)]
B = 1 << 64
windows.extend([(B**2//2, B**2//2+B-1), (2*B, B+1), (B**8-1, 1)])
for s in range(64):
    d = ((B//2) >> s)*B + B-1
    windows.append((B*d-1, d))
for i in range(2048):
    bits = 1 + i % 1024
    y = (1 << (bits-1)) | rng.getrandbits(bits-1)
    windows.append((rng.getrandbits(bits+1+i%512), y))
for x,y in windows:
    for op,want in zip(('div','mod'),divmod(x,y)):
        r=call('nat_'+op+'_slow',box(x),box(y))
        assert read(r)==want,(op,x,y,read(r),want)
        release(r)
        tests+=1
print('PASS',tests,'direct numeric calls')

# Keep the source boxes live across signed consumers. A magnitude
# observation must preserve the sign of every retained reference, even
# when a signed box would fit in an unsigned tagged word.
retained=0
for x in [2**61-1,2**61,2**61+1,2**62-1,2**62,2**63,B-1,B,B**3+1,B**5-1]:
    for y in [0,1,2,2**61,2**62-1,B-1,B,B**4-1,x]:
        for a,b in [(x,y),(-x,y),(x,-y),(-x,-y)]:
            tq=(x//y)*(-1 if a*b<0 else 1) if y else 0
            eq=(a//y)*(-1 if b<0 else 1) if y else 0
            for op,want in [('mul_slow',a*b),('add_slow',a+b),('sub_slow',a-b),
                            ('eq_slow',a==b),('lt_slow',a<b),('le_slow',a<=b),
                            ('ediv',eq),('emod',a-eq*b),('tdiv',tq),('tmod',a-tq*b)]:
                p,q=box(a,True,1),box(b,True,1)
                call('mach_dup_val',p)
                call('mach_dup_val',q)
                before=heap[3]
                r=call('int_'+op,p,q)
                if op in ('eq_slow','lt_slow','le_slow'):
                    assert heap[3]==before
                assert read(r,True)==want,(a,b,op,want)
                release(r)
                assert read(p,True)==a and read(q,True)==b
                release(p)
                release(q)
                retained+=1
print('PASS',retained,'retained signed calls')

# A sign may change in place only at RC=1. For the RC=0 root,
# restore the test allocation's reference after checking immutability.
for n in [2**62,B,B**4-1]:
    for rc in (0,1,2):
        p=box(n)
        if rc==0:
            heap[p//8]-=1
        elif rc==2:
            call('mach_dup_val',p)
        result=call('int_pack',p,1)
        assert (p==result)==(rc==1)
        assert read(result,True)==-n
        if rc!=1:
            if rc==0:
                assert heap[p//8]&0xffffffff==0
                heap[p//8]+=1
            assert read(p)==n
            release(p)
        release(result)
print('PASS exclusive, retained and immortal sign packing')

# Prefix quotient with just enough slack, one less and one more.
# Include two-limb prefixes and all four corners of the suffix box.
guarded=0
for P in [B,B**2,B**6]:
    for q in [0,1,2,3,10,2**32-1,2**62-1,2**62,2**63-1,B-2]:
        for y in [q+1,max(q+1,B//2),B-1]:
            for r in {max(0,q-1),q,min(q+1,y-1)}:
                for a,b in [(0,P-1),(P-1,0),(0,0),(P-1,P-1)]:
                    x=(q*y+r)*P+a
                    d=y*P+b
                    left,right=box(x),box(d)
                    before=heap[3]
                    t=call('nat_div_slow',left,right)
                    assert read(t)==x//d,(x,d,read(t))
                    if q<=r:
                        assert heap[3]==before
                    release(t)
                    guarded+=1
print('PASS',guarded,'quotient guard boundaries')

# A one-word modulus needs no scratch even when both inputs are
# shared. Only a large result without a reusable box may allocate.
for d in (1, 3, 2**62, B-1):
    for x in (B, 2*B-3, B**33-2):
        for shared in (False, True):
            a,b = box(x),box(d)
            if shared:
                for p in (a,b):
                    if not p&1:
                        call('mach_dup_val',p)
            before = heap[3]
            r = call('nat_mod_slow',a,b)
            assert read(r) == x%d
            assert heap[3]-before == int(shared and x%d >= 2**62)
            if shared:
                assert read(a) == x and read(b) == d
                release(a)
                release(b)
            elif x%d >= 2**62:
                assert r == a
            release(r)
for x,y in [(B**7-1,B**9-1), (B**7-1, 17), (B**2-1, B-1)]:
    a,b = box(x),box(y)
    before = heap[3]
    r = call('nat_mul_slow',a,b)
    assert read(r) == x*y and heap[3] == before+1
    release(r)
print('PASS division and multiplication allocation counts')

prime = B - 2**32 + 1
cases = [(a,b,m) for m in (0,1,2,2**32-1,2**62,prime,B-1,B,B+1)
         for a,b in [(B-1,B-1), (B-1,2), (B,2), (1,B+1), (2**62-1,2), (1,0)]]
for i in range(4096):
    w = 1+i%64
    cases.append((rng.getrandbits(64),rng.getrandbits(64),(1<<(w-1))|rng.getrandbits(w-1)))
# Check reciprocal rounding, the 65th remainder bit and box reuse
# independently of the frontend's constant recognition.
for m in (97,998244353,2013265921,2130706433,2**61-1,prime,B-59,B-10):
    cases.extend((rng.getrandbits(64),rng.getrandbits(64),m) for _ in range(256))
reductions=0
for a,b,m in cases:
    if 2 <= m < B:
        mu=B*B//m
        x,y=box(a),box(b)
        before=heap[3]
        r=call('nat_mul_mod_barrett',x,y,m,mu//B,mu%B)
        want=a*b%m
        assert read(r)==want,(a,b,m,read(r),want)
        if max(a,b)<B:
            assert heap[3]-before == int(want>=2**62 and max(a,b)<2**62)
            if want>=2**62 and max(a,b)>=2**62:
                assert r in (x,y)
        release(r)
        reductions+=1
    for op,want in [('nat_add_once',a+b-m if a+b>=m else a+b),
                    ('nat_sub_wrap',a-b if a>=b else max(m-(b-a),0))]:
        r = call(op,box(a),box(b),box(m))
        assert read(r)==want,(op,a,b,m,read(r),want)
        release(r)
    for op,v in [('nat_mul_mod',a*b),('nat_add_mod',a+b)]:
        x,y,d = box(a),box(b),box(m)
        before = heap[3]
        r = call(op,x,y,d)
        want = v%m if m else v
        assert read(r)==want,(op,a,b,m,read(r),want)
        if 0<m<B and max(a,b)<B:
            # Only a promoted result without an available box may allocate.
            assert heap[3]-before == int(want>=2**62 and max(a,b)<2**62)
            if want>=2**62 and max(a,b)>=2**62:
                assert r in (x,y)
        release(r)
x=box(B-2)
call('mach_dup_val',x)
r=call('nat_mul_mod',x,x,box(prime))
assert read(r)==(B-2)**2%prime
release(r)
x=box(B-2)
call('mach_dup_val',x)
mu=B*B//(B-59)
r=call('nat_mul_mod_barrett',x,x,B-59,mu//B,mu%B)
assert read(r)==(B-2)**2%(B-59)
release(r)
print('PASS',reductions,'reciprocal reductions and shared inputs')
print('PASS',2*len(cases),'modular results and',2*len(cases),'conditional corrections, allocation counts and aliasing')

for i in [0,1,61,62,63,64,127,128,191,192,255,256,599,600,65535]:
    bit=1<<i
    for a in [0,1,B-1,B,B**10+5,bit]:
        x=box(a)
        before=heap[3]
        r=call('nat_test_bit',x,box(i))
        assert read(r)==int(bool(a&bit)) and heap[3]==before
        r=call('nat_mask_bit',box(a),box(i))
        assert read(r)==a&bit
        release(r)
        x=box(a)
        before=heap[3]
        r=call('nat_set_bit',x,box(i))
        assert read(r)==a|bit
        if a>=2**62 and i//64 < (a.bit_length()+63)//64:
            assert x==r and heap[3]==before
        release(r)
        x=box(a)
        call('mach_dup_val',x)
        r=call('nat_set_bit',x,box(i))
        assert read(x)==a and read(r)==a|bit
        release(x)
        release(r)
assert read(call('nat_test_bit',box(B+1),box(B)))==0
print('PASS bit lookup, mask, growth and shared/unique updates')
PY
