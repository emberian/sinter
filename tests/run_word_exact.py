#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Check the compiled BitVec ABI, high words, masks, counts and aliases."""
import os
from pathlib import Path
import random
import subprocess

from bench_corpus.run_corpus import closure

root = Path(__file__).resolve().parents[1]
out = root / "build/words"
out.mkdir(parents=True, exist_ok=True)
tools = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
lib, modules = closure(tools, out, ("Init",))
obj = out / "Words.olean"
subprocess.run([tools / "lean", "-o", obj, root / "tests/word_exact.lean"], check=True)
compiler = os.getenv("SINTERC", root / ".lake/build/bin/sinterc")
for name in ["narrow", "lane", "digest", "boundary", "aliasLane", "digestRotate", "literalEq", "corrections"]:
    subprocess.run([compiler, "compile-olean", *(lib / path for path in modules), obj,
                    "--allow-partial", "--entry", name, "--exe", "-o", out / name], check=True)

runs = 0


def check(name, *args, want):
    global runs
    got = tuple(map(int, subprocess.check_output([out / name, *map(str, args)], timeout=10).split()))
    assert got == want, (name, args, want, got)
    runs += 1


rng = random.Random(42)
word, full = (1 << 64) - 1, (1 << 256) - 1
pairs = [(0, 0), (word, 0), (word, word), (1 << 63, 3), (32, 130), (full, full), (1 << 255, 1 << 64)]
pairs += [(rng.getrandbits(340), rng.getrandbits(300)) for _ in range(24)]
for x, y in pairs:
    a, b = x & full, y & full
    c = (a ^ b) & (~b | a)
    rev = sum(((c >> (i * 64)) & word) << ((3 - i) * 64) for i in range(4))
    check("digest", x, y, want=(int(c == a), rev))
    check("corrections", x, y, want=(x+y-97 if x+y>=97 else x+y, x-y if x>=y else max(97-(y-x),0)))
    check("literalEq", x, want=(0, int((x & word) == 1 << 63)))
    check("digestRotate", x, want=tuple(((a << i) | (a >> (256-i))) & full for i in (13,192)))
    check("boundary", x, want=(x & word, a))
    check("aliasLane", x, y, want=(x & word, (~y ^ x) & word))
    for k in [0, 1, 12, 13, 63, 64, 65, (1 << 128) + 7]:
        for w, name in [(13, "narrow"), (64, "lane")]:
            mask = (1 << w) - 1
            a, b, r = x & mask, y & mask, k % w
            z = ((~(a*b-b) | a) + b if w == 13 else (~a & b) + a*b) & mask
            rot = ((z << r) | (z >> (w-r))) & mask
            shift = ((a << k) ^ (b >> k)) & mask if k < w else 0
            check(name, x, y, k, want=(rot, shift))
print("PASS", runs, "compiled word checks")
