// SPDX-License-Identifier: AGPL-3.0-only
const fs = require("fs");
const assert = require("assert/strict");
const mod = new WebAssembly.Module(fs.readFileSync(process.argv[2]));
const a = new WebAssembly.Instance(mod).exports;
assert(a.memory.buffer instanceof SharedArrayBuffer);
const i = 0x1000023n; // wrap in view zero, add 16, round down to 48
const w = new BigUint64Array(a.memory.buffer, 48, 1);
for (const [name, x, y, old, value] of [
  ["store", 8,0,8,8], ["load",0,0,8,8], ["cas",7,99,8,8], ["cas",8,12,8,12],
  ["add",3,0,12,15], ["sub",4,0,15,11], ["band",6,0,11,2], ["bor",8,0,2,10],
  ["bxor",12,0,10,6], ["swap",9,0,6,9]
]) {
  assert.equal(a[name](i,BigInt(x),BigInt(y)),BigInt(old),name);
  assert.equal(w[0],BigInt(value),name);
}
console.log("Wasm shared-memory atomic probes passed");
