#!/usr/bin/env bash
# /- SPDX-License-Identifier: AGPL-3.0-only -/
# Run from the repository root after building sinterc.
set -euo pipefail
out=$(mktemp -d .lake/wasm-backend-XXXXXXXX)
trap 'rm -rf "$out"' EXIT
cli=.lake/build/bin/sinterc
bench=tests/lean4_compile_bench
node --version
LEAN_NUM_THREADS=2 lean -o "$out/counted.olean" tests/counted_nat_rec.lean
LEAN_NUM_THREADS=2 lean -o "$out/tree.olean" tests/real_lean_prog.lean
{ cat "$bench/rbmap.lean"; echo; cat "$bench/entries/rbmap.lean"; } > "$out/map.lean"
LEAN_NUM_THREADS=2 lean -o "$out/map.olean" "$out/map.lean"
cat > "$out/cow.lean" <<'LEAN'
/- SPDX-License-Identifier: AGPL-3.0-only -/
def cow (x : Nat) : Nat :=
  let a := Array.replicate 2 x
  let b := a.set! 0 (x + 1)
  a[0]! * 10 + b[0]!
LEAN
LEAN_NUM_THREADS=2 lean -o "$out/cow.olean" "$out/cow.lean"

compile_pair() {
  local name=$1
  shift
  "$cli" compile-olean "$@" --out-dir "$out" --name "$name"
  "$cli" compile-olean "$@" --wasm -o "$out/$name.wasm"
}
sysroot=$(LEAN_NUM_THREADS=2 lean --print-prefix)
compile_pair sum "$sysroot/lib/lean/Init/Prelude.olean" "$out/counted.olean" --entry sum=countedSum --no-runtime
compile_pair tree "$sysroot/lib/lean/Init/Prelude.olean" "$out/tree.olean" --entry tree=real_tree_bench --entry branch=real_branch_bench
compile_pair map "$out/map.olean" --entry map=bench --allow-partial
compile_pair cow "$out/cow.olean" --entry cow=cow
"$cli" compile-olean "$out/cow.olean" --entry cow=cow --wasm --wasm-large-memory -o "$out/large.wasm"
if "$cli" compile-olean "$out/cow.olean" --entry cow=cow --wasm-large-memory; then exit 1; fi

python3 - "$out" <<'PY'
import ctypes as c
import json, os, sys, time
root = sys.argv[1]
word = c.c_uint64
rows = []
for lib, name, args, expected in [
    ('sum', 'sum', [0, 1, 4, 1000000], lambda n: n*(n-1)//2),
    ('tree', 'tree', [0, 2, 6, 8], lambda d: (1 << d)*(12+3*d)//2),
    ('tree', 'branch', [0, 10], lambda x: (x+2)*(x+3)),
    ('map', 'map', [10, 512], lambda n: (n+9)//10),
    ('cow', 'cow', [2, 41], lambda x: 11*x+1),
]:
    obj = c.CDLL(os.path.join(root, 'lib'+lib+'.so'))
    fn = getattr(obj, name)
    fn.argtypes = (c.c_void_p, word)
    fn.restype = word
    for n in args:
        size, work_size = 1<<24, 1<<20
        heap = (word * (size//8+2))()
        work = (word * (work_size//8+2))()
        heap[0],heap[1] = 128,size
        views = (word * 8)(c.addressof(heap),size-1,size,0,c.addressof(work),work_size-1,work_size,0)
        start = time.perf_counter_ns()
        value = fn(views, 2*n+1)
        ns = time.perf_counter_ns()-start
        assert value == 2*expected(n)+1, (lib,name,n,value)
        if name in ('tree','map') and n >= 6:
            assert heap[4] > 0, ('no in-place reuse',name,n)
        rows.append([lib,name,n,str(value),list(map(str,heap[:6])),ns])
with open(os.path.join(root, 'expected.json'),'w') as f:
    json.dump(rows,f)
PY

# Exercise the complete optimizer including the frontend's SIMD, data,
# loop, signed zero and return_call example.
LEAN_PATH=.lake/build/lib/lean LEAN_NUM_THREADS=2 lean --run tests/wasm_backend.lean "$out"
for name in simd oob abi dead sum; do
  "$cli" optimize-wasm "$out/$name.wasm" -o "$out/$name.opt.wasm"
done
printf '\000asm\001\000\000\000\001\200\200\200\200\020' > "$out/bad.wasm"
if "$cli" optimize-wasm "$out/bad.wasm" -o "$out/rejected"; then exit 1; fi
test ! -e "$out/rejected"
if "$cli" optimize-wasm "$out/indirect.wasm" -o "$out/rejected"; then exit 1; fi
test ! -e "$out/rejected"

node --input-type=module - "$out" <<'JS'
import fs from 'node:fs';
import assert from 'node:assert/strict';
const root = process.argv[2];
const read = path => fs.readFileSync(root+'/'+path);
async function instantiate(name) {
  const bytes = read(name+'.wasm');
  const {module, instance} = await WebAssembly.instantiate(bytes, {});
  assert.deepEqual(WebAssembly.Module.imports(module), []);
  return instance.exports;
}
for (const [lib, name, n, value, expected, native] of JSON.parse(read('expected.json'))) {
  const m = await instantiate(lib);
  const start = process.hrtime.bigint();
  const got = m[name](2n*BigInt(n)+1n);
  const ns = process.hrtime.bigint()-start;
  assert.equal(got, BigInt(value));
  const ctrl = new BigUint64Array(m.memory.buffer,0,6);
  assert.deepEqual(Array.from(ctrl,String), expected);
  console.log(`PASS ${name}(${n}) = ${got>>1n}, alloc=${ctrl[3]} reuse=${ctrl[4]}, ${read(lib+'.wasm').length} B, call V8=${ns} ns native=${native} ns`);
}
const large = await instantiate('large');
assert.equal(new BigUint64Array(large.memory.buffer,0,2)[1], 256n << 20n);
assert.equal(large.cow(83n), 905n);
const indirect = await instantiate('indirect');
assert.equal(indirect.π(), -(1n << 63n));
assert.equal(indirect.table.get(0)(), indirect.π());
const optimizedSum = await instantiate('sum.opt');
assert.equal(optimizedSum.sum(2000001n), 999999000001n);
console.log('PASS table, element, UTF-8 and optimized million-iteration scalar loop');
assert(read('dead.opt.wasm').length < read('dead.wasm').length);
for (const [name, args] of [['simd',[2]],['abi',[-2]],['dead',[56n]]]) {
  const orig = await instantiate(name);
  const opt = await instantiate(name+'.opt');
  assert.deepEqual(Object.keys(opt), Object.keys(orig));
  assert.equal(opt.run(...args), orig.run(...args));
  if (orig.memory) assert.deepEqual(new Uint8Array(opt.memory.buffer),new Uint8Array(orig.memory.buffer));
  if (orig.g) assert.equal(opt.g.value, orig.g.value);
  console.log(`PASS optimize ${name} ${read(name+'.wasm').length} -> ${read(name+'.opt.wasm').length} B`);
}
for (const name of ['oob','oob.opt']) {
  const m = await instantiate(name);
  assert.throws(() => m.run(), WebAssembly.RuntimeError);
  assert(new Uint8Array(m.memory.buffer).every(x => x === 0));
}
const swap = await instantiate('swap');
assert.equal(swap.run(11n,22n,3n),22n);
assert.equal(swap.run(11n,22n,4n),11n);
const irr = await instantiate('two');
assert.equal(irr.run(3n,1n),1n);
assert.equal(irr.run(4n,1n),0n);
assert.equal(irr.run(3n,0n),0n);
const chain = await instantiate('chain');
assert.equal(chain.run(1234n),1234n);
console.log('PASS out-of-bounds trap, cyclic edge copies, two-entry SCC and 48-block chain');
const r = await instantiate('regions');
for (const n of [0n,1n,3n,100n])
  assert.equal(r.counted(n,5n),5n+n*25n+n*(n+1n)/2n);
for (const c of [0n,1n,1n<<40n]) for (const d of [0n,2n]) {
  assert.equal(r.diamond(c,d,3n,7n),31n);
  assert.equal(r.choose(c,d,3n,7n),c ? (d ? 3n : 7n) : d);
}
for (const [index,expected] of [[0n,11n],[1n,22n],[2n,11n],[3n,33n],[1n<<32n,33n],[-1n,33n]])
  assert.equal(r.table(index),expected);
console.log('PASS nested selects, diamond numbering, multi-block motion across a call and full-width br_table');
JS
