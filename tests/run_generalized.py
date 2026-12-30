#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Differential tests for the generated native code. All inputs are runtime Nats."""
import os
from pathlib import Path
import random
import subprocess

from bench_corpus.run_corpus import closure

root = Path(__file__).resolve().parents[1]
out = root / "build/generalized"
out.mkdir(parents=True, exist_ok=True)
tools = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
lib, deps = closure(tools, out, ("Init",))
compiler = os.getenv("SINTERC", root / ".lake/build/bin/sinterc")
rng = random.Random(182)
widths = (65, 96, 128, 160, 192, 255, 256, 321, 384, 421, 449, 512)
words = {"UInt8": 8, "UInt16": 16, "UInt32": 32, "USize": 64}
moduli = [2, 3, 97, 998244353, 2013265921, 2130706433, 2**61-1, 2**64-2**32+1,
          2**64-59, 2**64-1, 2**63, 2**63+2, 2**32, 6, 1000000000, 2**64-10]
moduli.extend(rng.randrange(2, 2**64) for _ in range(5))
source = []
checks = {}


def add(name, body):
    source.append(body)
    checks[name] = []


def case(name, args, *result):
    checks[name].append((args, result))


for i, m in enumerate(moduli):
    name = f"remainder{i}"
    add(name, f"""def modulus{i} : Nat := {m}
def {name} (a b : Nat) : Nat := Nat.mod (Nat.mul a b) modulus{i}
""")
    word = 2**64-1
    pairs = [(0, 1), (word, word), (m-1, m-1), (m, m), (word, m), (1 << 63, word),
             (1 << 64, word), (1 << 127, 1 << 191), (1, word)]
    pairs += [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(48)]
    for x, y in pairs:
        case(name, (x, y), x*y % m)

for ty, w in words.items():
    name = f"raw{w}"
    add(name, f"""def adjust{w} (x y : {ty}) : {ty} :=
  let z := if x < y then x+1 else x ^^^ y
  (z*y - x) <<< y

def {name} (a b : Nat) : Nat × Nat :=
  let x := {ty}.ofNat a
  let y := {ty}.ofNat b
  let z := adjust{w} x y
  let xs := #[x, z, y]
  (xs[1]!.toNat, ((z / y) ^^^ (x % y)).toNat)
""")
    mask = 2**w - 1
    pairs = [(mask, 1), (1, mask), (mask, 0), (mask, mask), (1, w), (mask+1, 1)]
    pairs += [(rng.getrandbits(130), rng.getrandbits(96)) for _ in range(32)]
    for a, b in pairs:
        x, y = a & mask, b & mask
        z = x + 1 if x < y else x ^ y
        z = ((z*y - x) << (y % w)) & mask
        case(name, (a, b), z, (z//y) ^ (x % y) if y else x)

    unary = f"unary{w}"
    add(unary, f"""def {unary} (a : Nat) : Nat × Nat :=
  let x := {ty}.ofNat a
  ((~~~x).toNat, (-x).toNat)
""")
    for x in [0, 1, mask, mask+1, mask//2, (1 << 130) + 5]:
        case(unary, (x,), mask ^ (x & mask), (-x) & mask)

    table = f"table{w}"
    data = [(i * 31337 + mask) & mask for i in range(69)]
    add(table, f"""def {table} (i : Nat) : Nat × Nat :=
  let xs : Array {ty} := #[{", ".join(map(str, data))}]
  (xs[i]!.toNat, xs.size)
""")
    for i, x in enumerate(data):
        case(table, (i,), x, len(data))

for w in (0, 1, 8, 13, 32, 64, 75, 128):
    name = f"fixed{w}"
    add(name, f"""def {name} (x : Nat) : Nat × Nat :=
  let a := BitVec.ofNat {w} x
  let b := a.rotateLeft 1 ^^^ a.rotateRight 37
  (b.toNat, ((a <<< 9) ^^^ (a >>> {w})).toNat)
""")
    mask = 2**w - 1
    for x in (0, 1, 3, mask, (1 << 140) + 187, (1 << max(0, w-1))):
        a = x & mask
        l, r = (1 % w, 37 % w) if w else (0, 0)
        rotated = ((a << l) | (a >> (w-l))) ^ ((a >> r) | (a << (w-r)))
        case(name, (x,), rotated & mask, (a << 9) & mask)

for w in widths:
    name = f"bits{w}"
    add(name, f"""def {name} (x y k : Nat) : Nat × Nat :=
  let a := BitVec.ofNat {w} x
  let b := BitVec.ofNat {w} y
  let c := (a ^^^ b) &&& (~~~b ||| a)
  let d := c.extractLsb' 0 37 ++ a.extractLsb' 19 {w-37}
  let r := (d.rotateLeft k) ^^^ (b.rotateRight 71)
  (r.toNat, ((a <<< k) ^^^ (b >>> k)).toNat)

def extract{w} (x k : Nat) : Nat × Nat :=
  let a := BitVec.ofNat {w} x
  let b := (~~~a).extractLsb' k {w}
  (b.toNat, if b == a then 1 else 0)
""")
    checks[f"extract{w}"] = []
    mask = 2**w - 1
    for k in (0, 1, 37, 63, 64, 65, 127, 192, w-1, w, w+1, 2*w+3, 2**130+31):
        x, y = rng.getrandbits(615), rng.getrandbits(600)
        a, b = x & mask, y & mask
        c = (a ^ b) & (~b | a)
        d = ((c & ((1 << 37)-1)) << (w-37)) | ((a >> 19) & ((1 << (w-37))-1))
        l, r = k % w, 71 % w
        rot = ((d << l) | (d >> (w-l))) ^ ((b >> r) | (b << (w-r)))
        shift = ((a << k) ^ (b >> k)) & mask if k < w else 0
        case(name, (x, y, k), rot & mask, shift)
        val = (mask ^ a) >> k if k < w else 0
        case(f"extract{w}", (x, k), val, int(val == a))

src = out / "Generalized.lean"
obj = src.with_suffix(".olean")
src.write_text("\n".join(source))
subprocess.run([tools / "lean", "-o", obj, src], cwd=root, check=True)
runs = 0
for name, examples in checks.items():
    exe = out / name
    subprocess.run([compiler, "compile-olean", *(lib / path for path in deps), obj,
                    "--allow-partial", "--entry", name, "--exe", "-o", exe], check=True)
    for args, want in examples:
        got = tuple(map(int, subprocess.check_output([exe, *map(str, args)], timeout=10).split()))
        assert got == want, (name, args, want, got)
        runs += 1
    print("PASS", name, len(examples), flush=True)
print("PASS", runs, "native differential checks")
