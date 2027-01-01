#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run on x86-64 Linux. --preflight exercises the native fixtures and Stage 0.
# The default also checks the proof modules and requires a Stage 2 fixed point.
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
ulimit -c 0
ulimit -s 262144
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
preflight=false
if [[ ${1:-} == --preflight ]]; then preflight=true; shift; fi
if (( $# > 1 )) || [[ ${1:-} == -* ]]; then
  echo "usage: $0 [--preflight] [output-directory]" >&2
  exit 2
fi
out=${1:-build/self-bootstrap}
mkdir -p "$out"
build_targets=(sinterc sinter-self-check)
if ! $preflight; then build_targets+=(Sinter.Runtime.ByteChecks Sinter.Frontend.ExecutableChecks); fi
lake build "${build_targets[@]}"
cli=.lake/build/bin/sinterc
p="$(lean --print-prefix)/lib/lean"
r=.lake/build/lib/lean
bench=tests/lean4_compile_bench
cc -O2 -std=gnu11 -Wall -Wextra -Werror tests/sinterc_self_driver.c -ldl -o "$out/io"
cc -O2 -Wall -Wextra -Werror tests/real_lean_prog_host.c -ldl -o "$out/real"
cc -O2 -Wall -Wextra -Werror "$bench/host.c" -ldl -o "$out/bench"

bundle() {
  python3 - "$@" <<'PY'
import pathlib, struct, sys
with open(sys.argv[1], 'wb') as f:
    inputs = iter(sys.argv[2:])
    for src in inputs:
        parts = [src]
        if src == '--private-olean':
            f.write(struct.pack('<I', 0))
            path = next(inputs)
            parts = [path, path+'.server', path+'.private']
        for path in parts:
            data = pathlib.Path(path).read_bytes()
            f.write(struct.pack('<I', len(data)))
            f.write(data)
PY
}

elf() {
  local dyn
  dyn=$(readelf -dW "$1")
  echo "$1: $(stat -c %s "$1") bytes, $(grep -c "(NEEDED)" <<<"$dyn") DT_NEEDED"
  [[ $dyn == *'(SYMTAB)'* && $dyn != *'(NEEDED)'* ]] || return 1
}

# Include startup, file I/O, validation, layout and emission in both times.
timed() {
  python3 - "$@" <<'PY'
import subprocess, sys, time
start = time.monotonic_ns()
status = subprocess.run(sys.argv[2:]).returncode
print(f'{sys.argv[1]} wall_ns={time.monotonic_ns()-start} exit={status}', flush=True)
sys.exit(status)
PY
}

compile() {
  local stem=$1
  shift
  local entries=() spec
  while IFS= read -r spec || [[ -n $spec ]]; do entries+=(--entry "$spec"); done <"$out/$stem.spec"
  timed "$stem" "$cli" compile-olean "$@" --sandbox-heap --full-runtime --target x86_64 --fuel 4096 --allow-partial "${entries[@]}" --name "$stem" --out-dir "$out"
  elf "$out/lib$stem.so"
}

# Follow the import tables of the actual compiled modules in postorder.
# Keep the explicit companion-file policy below for Init and Std.
project_modules() {
  local root=$1 path
  LEAN_PATH="$r:$out" lean --run tests/real_apps_bench/Imports.lean "$root" |
    while IFS= read -r path; do
      case $path in
        "$r"/Sinter/*.olean) printf '%s\n' "$path" ;;
      esac
    done
}

# Forcing the same captured thunk twice must terminate even when Init.Core
# supplies the native getter projection rewrite.
cat >"$out/Force.lean" <<'LEAN'
def twiceForced (n : Nat) : Nat :=
  let t := Thunk.mk (fun _ => n + 1)
  t.get + t.get
LEAN
lake env lean -R "$out" -o "$out/Force.olean" "$out/Force.lean"
"$cli" compile-olean --private-olean "$p/Init/Prelude.olean" --private-olean "$p/Init/Core.olean" \
  "$out/Force.olean" --entry twiceForced --allow-partial --exe -o "$out/twiceForced"
[[ $(timeout 5 "$out/twiceForced" 6) == 14 ]]
[[ $(timeout 5 "$out/twiceForced" 18446744073709551616) == 36893488147419103234 ]]

# This fixture passes bytes through the same file ABI used for both compiler stages.
lean -o "$out/packed.olean" tests/packed_bytes.lean
printf 'packed=packedTest\nlarge=packedRoundTrip\ntext=packedText\nindices=packedIndices\ntags=packedTags\nequality=packedEquality\ndisplacement=packedDisplacement\ncapture=packedCapture' >"$out/packed.spec"
if "$cli" compile-olean --private-olean "$p/Init/Prelude.olean" "$out/packed.olean" \
    --entry packedTags --name forbidden --out-dir "$out" >"$out/unsafe.log" 2>&1; then
  echo 'accepted unsafe tag code in kernel-only mode' >&2
  exit 1
fi
grep -q bodylessOpaque "$out/unsafe.log"
compile packed --private-olean "$p/Init/Prelude.olean" "$p/Init/Data/SInt/Basic.olean" "$out/packed.olean"
python3 tests/packed_runtime.py "$out/libpacked.so"
python3 - "$out" <<'PY'
import pathlib, subprocess, sys
out = pathlib.Path(sys.argv[1])
def example(fn, a, b, expected):
    x, y, z = (out / f'packed.{name}' for name in 'xyz')
    x.write_bytes(a)
    y.write_bytes(b)
    subprocess.run([out/'io', out/'libpacked.so', fn, x, y, z], check=True)
    actual = z.read_bytes()
    if actual != expected: sys.exit(f'{fn}: {actual[:64]!r} != {expected[:64]!r}')
a = b'abcd'
b = b'\x02xyz'
example('packed', a, b, a+a+b'\xff'+b'a\xfecd'+b'\xfecdd'+'Aλ☃𐐷410'.encode()+b'\r\xfexyz')
example('indices', a, b, b'aa\xaa\xbb\x02\x04a\x00\x00')
example('indices', b'', b, b)
example('capture', a, b, b+b'\xfe')
example('tags', a, b, b+b'\0\x01\x02')
example('equality', b'aa', b'ab', b'aa')
example('equality', b'aa', b'bb', b'bb')
example('displacement', b'x', b'xyz', bytes([254, 255, 1]))
example('displacement', b'x'*300, b'xyz', bytes([41, 0, 0]))
large = bytes(range(256))*200
example('large', large, b, large+b'\x11')
for s in ('', 'ASCII', 'a\0λ☃𐐷', '𐐷'*300):
    example('text', s.encode(), b, (s+str(len(s))).encode())
for bad in [b'\x80', b'\xc0\x80', b'\xed\xa0\x80', b'\xf4\x90\x80\x80', b'\xf0\x9f']:
    example('text', bad, b, b)
PY

lean -o "$out/real_lean_prog.olean" tests/real_lean_prog.lean
real=(--private-olean "$p/Init/Prelude.olean" "$out/real_lean_prog.olean")
printf 'real_scalar_bench\nreal_tree_bench\nreal_branch_bench' >"$out/real.spec"
bundle "$out/real.bundle" "${real[@]}"
compile real "${real[@]}"
cat "$bench/rbmap_fbip.lean" "$bench/entries/rbmap_fbip.lean" >"$out/rbmap_fbip.lean"
lean -o "$out/rbmap_fbip.olean" "$out/rbmap_fbip.lean"
printf 'bench=bench' >"$out/rb.spec"
compile rb "$out/rbmap_fbip.olean"
printf '/- SPDX-License-Identifier: AGPL-3.0-only -/\ndef bench (n : Nat) := Nat.add n 11\n' >"$out/scalar.lean"
lean -o "$out/scalar.olean" "$out/scalar.lean"
printf 'bench=bench' >"$out/scalar.spec"
compile scalar "$out/scalar.olean"
targets() {
  "$out/real" "$out/libreal$1.so"
  "$out/bench" "$out/librb$1.so" rbmap_fbip 2000 >"$out/rb$1.txt"
  cmp "$bench/rbmap_fbip.lean.out.expected" "$out/rb$1.txt"
  [[ $("$out/bench" "$out/libscalar$1.so" scalar 31) == 42 ]]
}
targets ''
.lake/build/bin/sinter-self-check "$out" "$p/Init/Prelude.olean"
[[ $("$out/bench" "$out/libdispatch.so" dispatch 7) == 70 ]]
"$cli" compile-machkenv "$out/scalar.sinterkv" --sandbox-heap --full-runtime --fuel 4096 --entry bench=bench --name slab --out-dir "$out"
cmp "$out/libscalar.so" "$out/libslab.so"

core=(
  --private-olean "$p"/Init/Prelude.olean
  --private-olean "$p"/Init/Core.olean
  --private-olean "$p"/Init/Data/Repr.olean
  --private-olean "$p"/Init/PropLemmas.olean
  --private-olean "$p"/Init/SimpLemmas.olean
  --private-olean "$p"/Init/Data/Nat/Basic.olean
  --private-olean "$p"/Init/Data/Nat/Power2/Basic.olean
  --private-olean "$p"/Init/Data/List/Basic.olean
  --private-olean "$p"/Init/Data/Array/Basic.olean
  --private-olean "$p"/Init/Data/Range/Basic.olean
  --private-olean "$p"/Init/Data/Option/Basic.olean
  "$p"/Init/{Util,Data/UInt/Basic,Data/ToString/Basic,Data/ByteArray/Basic,Data/String/Defs}.olean
  "$p"/Init/{Control/Id,Data/List/BasicAux,Data/List/Control,Data/UInt/BasicAux}.olean
)
libraries=(
  "${core[@]}"
  --private-olean "$p"/Init/Data/BitVec/Package.olean
  --private-olean "$p"/Init/Data/Nat/Bitwise/Basic.olean
  "$p"/Init/{Control/State,Data/BitVec/BasicAux,Data/BitVec/Basic,Data/Int/Basic,Data/Int/Bitwise/Basic,Data/Array/DecidableEq,Data/Nat/Log2}.olean
  --private-olean "$p"/Init/Data/Order/PackageFactories.olean
  --private-olean "$p"/Init/Data/UInt/Package.olean
  --private-olean "$p"/Init/Data/String/Legacy.olean
  --private-olean "$p"/Init/Control/Except.olean
  --private-olean "$p"/Init/Control/Basic.olean
  --private-olean "$p"/Init/Control/Do.olean
  --private-olean "$p"/Init/Data/Hashable.olean
  --private-olean "$p"/Init/Data/Stream.olean
  --private-olean "$p"/Init/Data/String/Bootstrap.olean
  "$p"/Init/{Data/SInt/Basic,Data/String/PosRaw,Data/Char/Basic,Data/String/Basic,Data/List/Impl}.olean
  "$p"/Init/{GetElem,Data/Ord/Basic,Data/Ord/UInt}.olean
  --private-olean "$p"/Std/Data/HashMap/Basic.olean
  --private-olean "$p"/Std/Data/DHashMap/Basic.olean
  --private-olean "$p"/Std/Data/DHashMap/Raw.olean
  --private-olean "$p"/Std/Data/DHashMap/RawDef.olean
  --private-olean "$p"/Std/Data/DHashMap/Internal/Defs.olean
  --private-olean "$p"/Std/Data/DHashMap/Internal/Index.olean
  --private-olean "$p"/Std/Data/DHashMap/Internal/AssocList/Basic.olean
  --private-olean "$p"/Std/Data/Internal/List/Defs.olean
)
# Exercise Sinter's own ELF header builder on real inputs before attempting
# the complete compiler. This control must pass independently of Stage 1.
lake env lean -o "$out/compiler_header.olean" tests/compiler_header.lean
printf 'header=compilerHeader\nroundtrip=roundTripHeader\ncount=countConstants\naudit=checkImage\nmach_codebuf=editBuffer\nmultiplier=multiplier' >"$out/header.spec"
project_modules compiler_header > "$out/header.modules"
mapfile -t header_modules < "$out/header.modules"
compile header "${libraries[@]}" "${header_modules[@]}" "$out/compiler_header.olean"
python3 tests/packed_runtime.py "$out/libheader.so" codebuf
python3 - "$out" <<'PY'
import pathlib, subprocess, sys
out = pathlib.Path(sys.argv[1])
for d in [3, 7, 10, 65521]:
    x, z = out / 'divisor', out / 'multiplier'
    x.write_bytes(bytes(d))
    subprocess.run([out/'io', out/'libheader.so', 'multiplier', x, x, z], check=True)
    scale = 1 << (64 + d.bit_length())
    expected = (scale + d - 1) // d - (1 << 64)
    if z.read_bytes() != expected.to_bytes(8, 'little'):
        sys.exit(f'wrong native multiplier for {d}')
print('native word reciprocals passed')
PY
printf bad >"$out/invalid"
"$out/io" "$out/libheader.so" count "$out/invalid" "$out/invalid" "$out/fallback"
cmp "$out/invalid" "$out/fallback"
for input in "$out/libscalar.so" "$out/invalid"; do
  "$out/io" "$out/libheader.so" audit "$input" "$out/invalid" "$out/valid"
  if [[ $input == "$out/invalid" ]]; then printf '\000'; else printf '\001'; fi | cmp - "$out/valid"
done
for input in "$out/real_lean_prog.olean" "$out/rbmap_fbip.olean"; do
  "$out/io" "$out/libheader.so" header "$input" "$out/header.spec" "$out/header.bin"
  "$out/io" "$out/libheader.so" roundtrip "$input" "$out/invalid" "$out/recovered"
  head -c 104 "$input" | cmp - "$out/recovered"
  "$out/io" "$out/libheader.so" count "$input" "$out/invalid" "$out/count"
  reference=$("$cli" inspect-olean "$input" | sed -n 's/^CONSTANTS=\([0-9]*\).*/\1/p')
  [[ -n "$reference" && $(cat "$out/count") == "$reference" ]]
  python3 - "$input" "$out/header.bin" <<'PYEND'
import pathlib, struct, sys
offset = pathlib.Path(sys.argv[1]).stat().st_size
header = struct.pack('<16sHHIQQQIHHHHHH', b'\x7fELF\x02\x01\x01', 3, 62, 1, offset,
                     64, 0, 0, 64, 56, 5, 0, 0, 0)
if pathlib.Path(sys.argv[2]).read_bytes() != header:
    sys.exit('incorrect native ELF header')
PYEND
done

if $preflight; then
  echo 'Bootstrap preflight passed (Stage 0 fixtures and native ELF builder only).'
  exit 0
fi
project_modules Sinter.Bootstrap.SelfHostCompiler > "$out/compiler.modules"
mapfile -t compiler_modules < "$out/compiler.modules"
[[ ${compiler_modules[-1]} == "$r/Sinter/Bootstrap/SelfHostCompiler.olean" ]]
cone=(
  "${libraries[@]}"
  "$p"/Init/{SizeOf,Tactics}.olean
  --private-olean "$p"/Init/Data/Zero.olean
  "$p"/Init/Data/{Array,Nat}/Lemmas.olean
  --private-olean "$p"/Init/Data/List/Scan/Basic.olean
  --private-olean "$p"/Init/Data/List/FinRange.olean
  --private-olean "$p"/Init/Data/List/OfFn.olean
  --private-olean "$p"/Init/Data/Fin/Fold.olean
  # Use the public sort modules and the executable mergeSortTR₂
  # implementation directly. The private merge rewrite requires choice.
  "$p"/Init/Data/List/Sort/Basic.olean
  "$p"/Init/Data/List/Sort/Impl.olean
  --private-olean "$p"/Init/Data/Fin/Basic.olean
  --private-olean "$p"/Init/Data/Vector/Basic.olean
  --private-olean "$p"/Init/Data/Array/QSort/Basic.olean
  --private-olean "$p"/Std/Data/HashSet/Basic.olean
  --private-olean "$p"/Std/Data/TreeSet/Basic.olean
  --private-olean "$p"/Std/Data/TreeMap/Basic.olean
  --private-olean "$p"/Std/Data/TreeMap/AdditionalOperations.olean
  --private-olean "$p"/Std/Data/DTreeMap/Basic.olean
  --private-olean "$p"/Std/Data/DTreeMap/AdditionalOperations.olean
  --private-olean "$p"/Std/Data/DTreeMap/Internal/Def.olean
  --private-olean "$p"/Std/Data/DTreeMap/Internal/Balancing.olean
  --private-olean "$p"/Std/Data/DTreeMap/Internal/Operations.olean
  --private-olean "$p"/Std/Data/DTreeMap/Internal/Queries.olean
  --private-olean "$p"/Init/WF.olean
  --private-olean "$p"/Init/Data/OfScientific.olean
  --private-olean "$p"/Init/Data/Float/Float.olean
  --private-olean "$p"/Init/Data/Float/Model/Float.olean
  --private-olean "$p"/Init/Data/Float/Model/Unpacked/Pack/Basic.olean
  --private-olean "$p"/Init/Data/Float/Model/Unpacked/Basic.olean
  --private-olean "$p"/Init/Data/Float/Model/Format/Basic.olean
  --private-olean "$p"/Init/Data/Float/Model/Unpacked/Sign.olean
  --private-olean "$p"/Init/Data/Float/Model/Unpacked/Operations/OfScientific.olean
  --private-olean "$p"/Init/Data/Float/Model/Unpacked/Operations/Mul.olean
  --private-olean "$p"/Init/Data/Float/Model/Unpacked/Operations/Div.olean
  --private-olean "$p"/Init/Data/Float/Model/Unpacked/Round.olean
  "${compiler_modules[@]}"
)
printf 'compile_bundle=Sinter.Bootstrap.sinterCompileBundleToElf64\ncompile_olean=Sinter.Bootstrap.sinterCompileOleanToElf64\ncompile_kenv=Sinter.Bootstrap.sinterCompileKEnvBinToElf64' >"$out/sinterc_stage1.spec"
bundle "$out/compiler.bundle" "${cone[@]}"
sha256sum "$out/compiler.bundle"
# Match the pure compiler, which emits a fresh runtime with the user code.
compile sinterc_stage1 --fresh-runtime --no-catalog --profile "${cone[@]}"
stage1=$out/libsinterc_stage1.so
python3 tests/packed_runtime.py "$stage1"
for entry in compile_bundle compile_olean compile_kenv; do
  if "$out/io" "$stage1" "$entry" "$out/invalid" "$out/real.spec" "$out/rejected.so" \
      2>"$out/$entry-reject.log"; then
    echo "$entry accepted malformed input" >&2
    exit 1
  fi
  grep -Fxq 'failed out[1] != 0' "$out/$entry-reject.log"
done
rebuilt=$out/libsinterc_rebuilt.so
native() {
  local stage=$1 symbol=$2 input=$3 stem=$4
  local image=$out/lib$stem$stage.so compiler=$stage1
  if [[ $stage == 2 ]]; then compiler=$rebuilt; fi
  timed "compiler-$stage-$stem" "$out/io" "$compiler" "$symbol" \
    "$out/$input" "$out/$stem.spec" "$image"
  elf "$image"
  cmp "$out/lib$stem.so" "$image"
}

programs() {
  native "$1" compile_bundle real.bundle real
  native "$1" compile_olean rbmap_fbip.olean rb
  native "$1" compile_kenv scalar.sinterkv scalar
  targets "$1"
}

programs 1
timed sinterc_rebuilt "$out/io" "$stage1" compile_bundle "$out/compiler.bundle" \
  "$out/sinterc_stage1.spec" "$rebuilt"
elf "$rebuilt"
sha256sum "$stage1" "$rebuilt"
cmp "$stage1" "$rebuilt"
programs 2
for stem in real rb scalar; do
  cmp "$out/lib${stem}1.so" "$out/lib${stem}2.so"
  sha256sum "$out/lib${stem}"{1,2}.so
done
echo "Fixed point verified"
