#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run on Linux x86-64 from the repo root after building Sinter and sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d .lake/foundry-XXXXXXXX)
trap 'rm -rf "$out"' EXIT
cli=.lake/build/bin/sinterc
if grep -nE '(^|[^[:alnum:]_])(sorry|axiom|native_decide|csimp)([^[:alnum:]_]|$)' Sinter/Foundry/*.lean; then
  exit 1
fi
for name in crc64 horner4; do
  "$cli" specialize-dsl "$name" --out-dir "$out" --target all
  "$cli" specialize-dsl "$name" --wasm -o "$out/$name.wasm"
  test -s "$out/lib$name.dylib"
  readelf -d "$out/lib$name.so" > "$out/$name.dynamic"
  if grep -q '(NEEDED)' "$out/$name.dynamic"; then exit 1; fi
  objdump -d "$out/lib$name.so" > "$out/$name.asm"
  grep -qw ret "$out/$name.asm"
  if grep -Eq '\b(callq?|syscall|int)\b|\bjmpq?[[:blank:]]+\*' "$out/$name.asm"; then
    cat "$out/$name.asm"
    exit 1
  fi
done
grep -qw pmulld "$out/horner4.asm"
grep -qw paddd "$out/horner4.asm"
test "$(grep -Ec '[[:space:]]j[a-z]+[[:space:]]' "$out/crc64.asm")" = 2
if grep -Eq '[[:space:]]j[a-z]+[[:space:]]' "$out/horner4.asm"; then exit 1; fi
if "$cli" specialize-dsl unbound --out-dir "$out"; then exit 1; fi
if "$cli" specialize-dsl crc64 --fast --out-dir "$out"; then exit 1; fi
if "$cli" specialize-dsl crc64 --wasm; then exit 1; fi
if "$cli" specialize-dsl horner4 --wasm -o "$out/o" --target all; then exit 1; fi

lake env lean -DwarningAsError=true --run tests/foundry_reference.lean "$out"
python3 - "$out" <<'PY'
import ctypes as c, json, os, pathlib, random, statistics, sys, time
out = pathlib.Path(sys.argv[1])
word = c.c_uint64
def load(name, symbol, arity):
    f = getattr(c.CDLL(str(out / (name+'.so'))),symbol)
    f.restype = word
    f.argtypes = [c.c_void_p]+[word]*arity
    return f
fast = load('libcrc64','crc64',2)
tensor = load('libhorner4','horner4',3)
interpret = load('stack','interpret',2)
checked = load('checked','interpret',2)
cached = load('cached','interpret',2)
program = (out/'program').read_bytes()
assert len(program) <= 16
code = c.create_string_buffer(program, 32)
stack = c.create_string_buffer(272)
view = (word*8)(c.addressof(code),15,len(program),0, c.addressof(stack),255,256,0)
# Reject underflow, leftover words, unknown opcode, missing end and overflow.
for bad in ([6,13], [1,13], [255], [0,11,12], [3,13]):
    code.raw = bytes(bad)
    view[2] = len(bad)
    assert checked(view,1,123) == 2**64-1
code.raw = program
view[2],view[6] = len(program),32
assert checked(view,1,123) == 2**64-1
view[6] = 256
# Prove that the baseline fetches the supplied instruction stream.
# One round is now just count := count - 1.
code.raw = bytes([0,11,12,13])
assert interpret(view,1,123) == cached(view,1,123) == checked(view,1,123) == 123
code.raw = program
assert interpret(view,1,123) != 123

def crc(n, s):
    for _ in range(n):
        s = (s>>1) ^ (0xc96c5795d7870f42 if s&1 else 0)
    return s

def poly(a,b,k):
    # Differentiate [3,5,4,7,1] directly, independently of Horner.
    def pair(w):
        def lane(x):
            return (k*(5+8*x+21*x**2+4*x**3)) & 0xffffffff
        return lane(w&0xffffffff) | (lane(w>>32)<<32)
    return pair(a)^pair(b)

rng = random.Random(0x12e)
cases = []
for i in range(512):
    n = i if i<65 else rng.randrange(500)
    s = [0,1,2**64-1,2**63][i] if i<4 else rng.getrandbits(64)
    y = crc(n,s)
    assert fast(None,n,s) == y == interpret(view,n,s) == cached(view,n,s) == checked(view,n,s), (n,s,y)
    cases.append(['crc64',str(n),str(s),str(y)])
    a,b,k = [rng.getrandbits(64) for _ in range(3)]
    if i<3: k = [0,1,2**64-1][i]
    z = poly(a,b,k)
    assert tensor(None,a,b,k) == z, (a,b,k,z)
    cases.append(['horner4',str(a),str(b),str(k),str(z)])
(out/'cases.json').write_text(json.dumps(cases))
# Large calls exclude setup, library loading and interpreter compilation.
if hasattr(os,'sched_getaffinity'):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
n = 1000000
s = 0x84db01974ea22597
expected = crc(n,s)
variants = [(checked,view),(interpret,view),(cached,view),(fast,None)]
samples = [[] for _ in variants]
cpu_samples = [[] for _ in variants]
for i in range(10):
    for j in [(i+k)%4 for k in range(4)]:
        fn,ptr = variants[j]
        cpu = time.thread_time_ns()
        t = time.perf_counter_ns()
        y = fn(ptr,n,s)
        elapsed = time.perf_counter_ns() - t
        cpu = time.thread_time_ns() - cpu
        assert y == expected
        if i:
            samples[j].append(elapsed)
            cpu_samples[j].append(cpu)
for clock,values in [('wall',samples), ('thread CPU',cpu_samples)]:
    checked_ns,a,cached_ns,b = map(statistics.median,values)
    print(f'crc64 {n} bits, 9 trials, {clock} checked={checked_ns} ns stack={a} ns cached={cached_ns} ns specialized={b} ns')
    print(f'speedup={checked_ns/b:.2f}x vs checked, {a/b:.2f}x vs stack, {cached_ns/b:.2f}x vs cached')
batch = 20000
samples = []
args = (None,0xf1ed04ac00012345,0xe505003800defacd,71)
assert tensor(*args) == poly(*args[1:])
for _ in range(9):
    start = time.perf_counter_ns()
    for _ in range(batch):
        tensor(*args)
    samples.append((time.perf_counter_ns()-start)/batch)
print(f'horner4 {batch} calls, median {statistics.median(samples):.1f} ns/call including Python ctypes')
print('x86-64 1024 comparisons passed with null arena, no calls or runtime dependencies')
PY

node --input-type=module - "$out" <<'JS'
import fs from 'node:fs';
import assert from 'node:assert/strict';
const root = process.argv[2], fn = {};
for (const name of ['crc64','horner4']) {
  const {module,instance} = await WebAssembly.instantiate(fs.readFileSync(root+'/'+name+'.wasm'),{});
  assert.deepEqual(WebAssembly.Module.imports(module),[]);
  assert.deepEqual(Object.keys(instance.exports),[name]);
  fn[name] = instance.exports[name];
}
const rows = JSON.parse(fs.readFileSync(root+'/cases.json'));
for (const [name,...args] of rows) {
  const want = BigInt(args.pop());
  assert.equal(BigInt.asUintN(64,fn[name](...args.map(BigInt))),want);
}
console.log('Wasm',rows.length,'comparisons passed');
JS
