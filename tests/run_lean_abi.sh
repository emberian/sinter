#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run from the repository root with a Linux lean4-sinter installation.
set -euo pipefail
root=$(realpath "${1:?pass a lean4-sinter installation}")
stock=$(lean --print-prefix)
tool=$root/bin/lean4-sinter
compiler=$root/providers/bin/sinterc
manifest=$root/lib/lean/sinter-oleans.txt
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp tests/LeanAbi{,Use}.lean tests/lean_abi_bench.c "$tmp/"
cd "$tmp"
"$stock/bin/lean" -o LeanAbi.olean -c LeanAbi.c LeanAbi.lean
"$stock/bin/leanc" -O3 -DNDEBUG -DLEAN_EXPORTING -fPIC -c LeanAbi.c -o stock.o
"$stock/bin/ld.lld" -shared -z noexecstack -o stock.so stock.o
# Keep native stencils private to this run, including when comparing compiler revisions.
base=("$compiler" compile-olean --lib-list "$manifest" --catalog "$tmp/catalog.bin"
    LeanAbi.olean --fuel 2048 --out-dir "$tmp")
abi=("${base[@]}" --lean-abi-so)
plugins=()
links=()
for f in select appendHex valid count fanin add choose mixed noop sameBytes sameNats; do
    entry=LeanAbiTest.$f
    # Compile the actual release definition, keeping the same caller symbol.
    if [[ $f == valid ]]; then entry=l_LeanAbiTest_valid=Std.Http.URI.isValidPercentEncoding; fi
    "${abi[@]}" --entry "$entry" --name "$f"
    lib="$tmp/lib$f.so"
    grep -Fxq 'containsPartialDefs=false' "lib$f.metadata"
    nm -D --defined-only "$lib" | awk '{print $3}' | sort > exports
    printf 'l_LeanAbiTest_%s\nl_LeanAbiTest_%s___boxed\n' "$f" "$f" | diff -u - exports
    nm -D -u "$lib" > imports
    grep -q ' U lean_nat_big_add$' imports
    if grep -q ' U sinter_' imports; then exit 1; fi
    readelf -d "$lib" > dynamic
    if grep -Eq 'NEEDED|TEXTREL' dynamic; then exit 1; fi
    plugins+=("--load-dynlib=$lib")
    links+=("$lib")
done
# Replay the same image after filling the private declaration cache.
"${abi[@]}" --entry LeanAbiTest.select --name repeat
cmp libselect.so librepeat.so
refuse() {
    if "${abi[@]}" --name refused "$@" > refusal.log 2>&1; then
        echo "unexpected success $*" >&2
        exit 1
    fi
    test ! -e librefused.so
    grep -q 'sinterc:' refusal.log
}
refuse
refuse --entry LeanAbiTest.wide
refuse --entry LeanAbiTest.tooMany
refuse --entry LeanAbiTest.add --entry LeanAbiTest.select
refuse --entry LeanAbiTest.add --allow-partial
refuse --entry LeanAbiTest.add --fast
refuse --entry LeanAbiTest.add --no-runtime
refuse --entry LeanAbiTest.add --plugin
refuse --entry LeanAbiTest.add --target arm64
refuse --entry sinter_lean_body=LeanAbiTest.add
# Exercise the interpreter's owning calls and the borrowed raw calls from C.
"$tool" --load-dynlib="$tmp/stock.so" LeanAbiUse.lean > stock.out
"$tool" "${plugins[@]}" LeanAbiUse.lean > plugin.out
diff -u stock.out plugin.out
grep -Fx 'Lean ABI checks passed' plugin.out
sed 's/^#eval show IO Unit from do$/def _root_.main : IO Unit := do/' LeanAbiUse.lean > Raw.lean
"$stock/bin/lean" -c Raw.c Raw.lean
"$stock/bin/leanc" -O3 -DNDEBUG -o raw Raw.c "${links[@]}" -Wl,--export-dynamic
./raw > raw.out
diff -u stock.out raw.out

# The masked backend must never interpret a host address as an arena offset.
"${abi[@]}" --sandbox-heap --entry LeanAbiTest.select --name masked
"$tool" --load-dynlib="$tmp/libmasked.so" "${plugins[@]:1}" LeanAbiUse.lean > masked.out
diff -u stock.out masked.out

# Keep one caller and one set of live Lean objects for both native APIs.
# Rename the stock exports so the loader cannot interpose either version.
sed 's/l_LeanAbiTest_/l_Stock_/g' LeanAbi.c > Stock.c
cat > Bench.lean <<'LEAN'
import LeanAbi
@[extern "lean_abi_run"] opaque runAbi : IO Unit
def main : IO Unit := runAbi
LEAN
LEAN_PATH=. "$stock/bin/lean" -c Bench.c Bench.lean
"$stock/bin/leanc" -O3 -DNDEBUG -DLEAN_EXPORTING -fPIC -c Stock.c -o Stock.o
# The bundled compiler's sysroot omits the Linux thread and timing headers.
cc -O3 -DNDEBUG -I"$stock/include" -Wall -Wextra -Werror -pthread -c lean_abi_bench.c -o driver.o
"$stock/bin/leanc" -O3 -DNDEBUG -o bench Bench.c driver.o Stock.o "${links[@]}" \
    -pthread -Wl,--export-dynamic
if [[ ${2:-} == --bench ]]; then
    python3 - <<'PY'
import os, statistics, subprocess
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
out = subprocess.check_output(["./bench"], text=True,
                              env=dict(os.environ, SINTER_ABI_TIMING="1", LEAN_NUM_THREADS="1"))
times = {}
for line in out.splitlines():
    if not line.startswith("sample "):
        print(line)
        continue
    _, name, idx, calls, checksum, ns = line.split()
    times.setdefault((name, calls, checksum), [[], []])[int(idx)].append(int(ns) / int(calls))
for (name, calls, checksum), samples in times.items():
    assert all(len(s) == 7 for s in samples)
    stock, plugin = map(statistics.median, samples)
    print(f"{name} native calls={calls} checksum={checksum} stock={stock:.2f}ns "
          f"sinter={plugin:.2f}ns speedup={stock/plugin:.4g}x")
PY
else
    ./bench
fi

# Optional fresh-process comparison, including loading, elaboration and
# argument/result conversion. Use the same source for the two libraries.
if [[ ${2:-} == --bench ]]; then
    python3 - "$tool" <<'PY'
import os, pathlib, statistics, subprocess, sys, time
p = pathlib.Path
decls = p("LeanAbiUse.lean").read_text().split("#eval", 1)[0]
cases = [
    ("valid", 2048, 12, "(valid (bytes.set! (bytes.size-1) (if i % 2 == 1 then 65 else 37))).toNat"),
    ("count", 160, 24, "count xs 100 (i % 2 == 1)"),
    ("fanin", 200001, 40, "fanin xs (i % 2 == 1)"),
    ("select", 100000, 16, "(select (bs.set! 0 (i % 2 == 1)) xs).size"),
]
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
for name, n, repeat, expr in cases:
    setup = f"  let xs := Array.range {n}"
    if name == "valid":
        setup = f'  let bytes := (String.ofList (List.replicate {n} \'a\')).toUTF8'
    if name == "select":
        setup += "\n  let bs := xs.map (· % 2 == 1)"
    p("Measure.lean").write_text(decls + f"""
#eval show IO Unit from do
{setup}
  let mut total := 0
  let start ← IO.monoNanosNow
  for i in [:{repeat}] do
    total := total + {expr}
  let finish ← IO.monoNanosNow
  IO.println s!"{{total}} {{finish-start}}"
end LeanAbiTest
""")
    times = [[], []]
    inner = [[], []]
    ref = None
    for r in range(8):
        for idx in ([0, 1] if r % 2 == 0 else [1, 0]):
            lib = p(["stock.so", f"lib{name}.so"][idx]).resolve()
            start = time.monotonic_ns()
            out = subprocess.check_output([sys.argv[1], f"--load-dynlib={lib}", "Measure.lean"],
                                          env=dict(os.environ, LEAN_NUM_THREADS="1"))
            wall = time.monotonic_ns() - start
            total, ns = map(int, out.split())
            if ref is None:
                ref = total
            if total != ref:
                raise RuntimeError((name, ref, total))
            if r:
                times[idx].append(wall / 1e6)
                inner[idx].append(ns / 1e6)
    for mode, samples in [("process", times), ("in-process", inner)]:
        stock, plugin = map(statistics.median, samples)
        print(f"{name} {mode} checksum={ref} stock={stock:.3f}ms sinter={plugin:.3f}ms "
              f"speedup={stock/plugin:.4g}x")
PY
fi
