#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
lake build Sinter.Core.NatLoopUnswitch sinterc
lake env lean -DwarningAsError=true --run tests/ApaNatChecks.lean
out=build/apa_nat_bce
mkdir -p "$out"
lake env lean -DwarningAsError=true -o "$out/Probe.olean" tests/apa_nat_bce.lean
PYTHONPATH=tests python3 - "$out" <<'PY'
from pathlib import Path
from subprocess import check_output, run
import signal, resource, sys
from bench_corpus.run_corpus import closure

out = Path(sys.argv[1]).resolve()
tools = Path(check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
lib, deps = closure(tools, out, ("Init",))
compiler = [".lake/build/bin/sinterc", "compile-olean", *(lib / x for x in deps),
            out / "Probe.olean", "--allow-partial"]
shared = ("proofSum", "checkUGet", "firstN", "triangle", "foldSum", "foldDigits", "countRange", "arrayWord", "byteWord", "checkInclusive")
for name in (*shared, "strideThree", "countUntil", "sumUntil", "checkedBang", "cow"):
    run([*compiler, "--entry", name, "--exe", "-o", out / name], check=True)

def check(name, *args, want):
    got = tuple(map(int, check_output([out / name, *map(str, args)], timeout=10).split()))
    expected = want if isinstance(want, tuple) else (want,)
    if got != expected:
        raise SystemExit(f"{name}{args} returned {got}, expected {expected}")

# The process port traps when this bang read has no scalar fallback.
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
if run([out / "checkedBang", "7"], timeout=10).returncode != -signal.SIGILL:
    raise SystemExit("lost the out-of-bounds trap at i = a.size")
for n in range(5):
    check("firstN", n, want=11*n*(n+1)//2)
if run([out / "firstN", "5"], timeout=10).returncode != -signal.SIGILL:
    raise SystemExit("separate bound exceeded array size")
check("foldDigits", 4, want=10123)
for n in [0, 1, 2, 31, 10000]:
    check("checkUGet", n, want=13*n)
    check("proofSum", n, want=17*n)
    check("arrayWord", n, want=7*n)
    check("byteWord", n, want=5*n)
    check("triangle", n, want=n*(n-1)//2)
    check("foldSum", n, want=n*(n-1)//2)
    check("countRange", n, want=n)
    check("checkInclusive", n, want=3*n+40)
    check("cow", n, want=(n,2*n+3))

# Each large case takes at most four iterations. The result depends on
# all limbs of the induction word, not just its low bits.
for stop in (5, 2**62-1, 2**62, 2**63+5, 2**129+9):
    for i in (stop-4, stop, stop+1):
        check("strideThree", i, stop, want=i+3*((max(0,stop-i)+2)//3))
        for acc in (0, 2**62-2, 2**131):
            check("countUntil", i, stop, acc, want=acc+max(0,stop-i))
            check("sumUntil", i, stop, acc, want=acc+sum(range(i,stop)))
    print("PASS count and sum, stop =", stop)
print("PASS strict loop, off-by-one, COW, packed bytes, flat words and Nat.rec")

entries = [item for name in shared for item in ("--entry", name + "=" + name)]
run([*compiler, *entries, "--wasm", "-o", out / "probe.wasm"], check=True)
PY
node - "$out/probe.wasm" <<'JS'
const wasm = new WebAssembly.Module(require('fs').readFileSync(process.argv[2]))
const e = new WebAssembly.Instance(wasm, {}).exports
function check(name, n, want) {
  const got = e[name](2n*n+1n)
  if (got !== 2n*want+1n) throw Error(`${name}(${n}) returned ABI word ${got}`)
}
for (const n of [0n, 1n, 2n, 31n, 10000n]) {
  check('countRange', n, n)
  check('foldSum', n, n*(n-1n)/2n)
  check('triangle', n, n*(n-1n)/2n)
  check('checkInclusive', n, 3n*n+40n)
  check("checkUGet", n, 13n*n)
  check("proofSum", n, 17n*n)
  check('arrayWord', n, 7n*n)
  check('byteWord', n, 5n*n)
}
for (let n = 0n; n <= 4n; n++) check("firstN", n, 11n*n*(n+1n)/2n)
check('foldDigits', 4n, 10123n)
console.log('PASS Wasm words, bytes, inclusive default and ascending folds')
JS
