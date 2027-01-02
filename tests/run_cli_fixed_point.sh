#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Rebuild the actual process entry twice, using the same input bytes.
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
ulimit -s 262144
ulimit -c 0
lake build sinterc
host=.lake/build/bin/sinterc
out=$(mktemp -d .lake/cli-bootstrap-XXXXXXXX)
echo "Artifacts in $out"
lib=$(lean --print-prefix)/lib/lean
find "$lib/Init" "$lib/Std" -name '*.olean' | LC_ALL=C sort >"$out/libs"
python3 tests/compiler_cone.py Sinter.CliMain >"$out/cone"
mapfile -t cone <"$out/cone"
opts=(--fresh-runtime --allow-partial --target x86_64 --fuel 4096 --profile --exe --verify)

# Exercise both filesystem arguments and the raw UInt32 PID result.
lean -o "$out/Publish.olean" tests/standalone/Publish.lean
"$host" compile-olean --lib-list "$out/libs" "$out/Publish.olean" "${opts[@]}" --entry main -o "$out/publish"
python3 - "$out" <<'PY'
from pathlib import Path
import stat
import subprocess
import sys

root = Path(sys.argv[1])
tmp, dst = root / "draft", root / "published"
dst.write_text("old")
child = subprocess.Popen([root / "publish", tmp, dst])
assert child.wait(timeout=10) == 0
assert int(dst.read_text()) == child.pid and not tmp.exists()
assert stat.S_IMODE(dst.stat().st_mode) == 0o740
PY

bench=tests/lean4_compile_bench
cat "$bench/rbmap_fbip.lean" "$bench/entries/rbmap_fbip.lean" >"$out/map.lean"
lean -o "$out/map.olean" "$out/map.lean"
lean -o "$out/real.olean" tests/real_lean_prog.lean
static_exe() {
  test -x "$1"
  readelf -lW "$1" >"$1.phdr"
  grep -q 'GNU_STACK.* RW ' "$1.phdr"
  if grep -Eq 'INTERP|DYNAMIC|RWE' "$1.phdr"; then exit 1; fi
  sha256sum "$1"
}
targets() {
  local compiler=$1 stem=$2
  "$compiler" compile-olean "$lib/Init/Prelude.olean" "$out/real.olean" "${opts[@]}" --entry real_tree_bench -o "$out/$stem-tree"
  "$compiler" compile-olean "$out/map.olean" "${opts[@]}" --entry bench -o "$out/$stem-map"
  static_exe "$out/$stem-tree"
  static_exe "$out/$stem-map"
  [[ $("$out/$stem-tree" 8) == 4608 ]]
  [[ $("$out/$stem-map" 2000) == 200 ]]
}
rebuild() {
  local compiler=$1 image=$2
  shift 2
  /usr/bin/time -f 'wall=%e rss_kib=%M' "$compiler" compile-olean --lib-list "$out/libs" \
    "${cone[@]}" "${opts[@]}" "$@" --entry main -o "$image" 2>&1 | tee "$image.log" || return $?
  static_exe "$image"
}

targets "$host" host
if [[ ${SINTER_COMPARE_JOBS:-0} == 1 ]]; then
  rebuild "$host" "$out/serial" --jobs 1 >"$out/serial.stdout" &
  serial=$!
  rebuild "$host" "$out/compiler" --jobs 16 &
  parallel=$!
  status=0
  wait "$parallel" || status=$?
  wait "$serial" || status=$?
  cat "$out/serial.stdout"
  if ((status)); then exit "$status"; fi
  cmp "$out/compiler" "$out/serial"
else
  rebuild "$host" "$out/compiler"
fi
targets "$out/compiler" first
rebuild "$out/compiler" "$out/rebuilt"
cmp "$out/compiler" "$out/rebuilt"
targets "$out/rebuilt" second
for target in tree map; do
  cmp "$out/host-$target" "$out/first-$target"
  cmp "$out/first-$target" "$out/second-$target"
done
echo "CLI fixed point verified"
