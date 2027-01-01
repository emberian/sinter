#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run with lake env after building Sinter.Backend.WasmEmit and sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cli=${SINTERC:-.lake/build/bin/sinterc}
lean -DwarningAsError=true --run tests/WasmSignedRemainder.lean "$out"
for name in rem32 rem64 div32 div64; do
  "$cli" optimize-wasm "$out/$name.wasm" -o "$out/$name.opt.wasm"
done
node --input-type=module - "$out" <<'JS'
import assert from 'node:assert/strict';
import fs from 'node:fs';
function load(name) {
  const bytes = fs.readFileSync(process.argv[2]+'/'+name+'.wasm');
  return new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
}
for (const bits of [32,64]) {
  const min = -(1n << BigInt(bits-1));
  const args = [min,min+1n,-29n,-2n,-1n,0n,1n,2n,17n,-min-1n];
  const cast = x => bits === 32 ? Number(x) : x;
  const raw = load('raw'+bits).run;
  for (const [name,division] of [['rem',false],['div',true]]) {
    const src = load(name+bits).run, opt = load(name+bits+'.opt').run;
    for (const x of args) for (const y of args) {
      const overflow = x === min && y === -1n;
      for (const f of [src,opt]) {
        if (y === 0n || (division && overflow))
          assert.throws(() => f(cast(x),cast(y)), WebAssembly.RuntimeError);
        else assert.equal(f(cast(x),cast(y)),cast(division ? x/y : x%y));
      }
      if (division) continue;
      // Original SSA uses i64 slots even for a low-word operation.
      if (y === 0n || overflow) assert.throws(() => raw(x,y), WebAssembly.RuntimeError);
      else assert.equal(raw(x,y),bits === 32 ? BigInt.asUintN(32,x%y) : x%y);
    }
  }
}
const wide = load('wide');
const mask = (1n << 64n) - 1n;
function check(x,y,z) {
  const n = (z << 64n) | x;
  const u = v => BigInt.asUintN(64,v);
  assert.equal(u(wide.quot(x,y,z)),z < y ? n/y : mask);
  assert.equal(u(wide.rem(x,y,z)),z < y ? n%y : z);
}
for (const x of [0n,1n,1n<<63n,mask]) for (const y of [0n,1n,2n,1n<<63n,mask])
  for (const z of [0n,1n,(y-1n)&mask,y,mask]) check(x,y,z);
let state = 17n;
function word() { return state = (state*6364136223846793005n + 1n) & mask; }
for (let i=0; i<1024; ++i) check(word(),word(),i%2 ? word() : 0n);
console.log('PASS Wasm source, optimized and SSA signed arithmetic, unsigned 128/64 division');
JS
