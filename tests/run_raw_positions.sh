#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64, via lake env after building sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
cli=${SINTERC:-.lake/build/bin/sinterc}
lean -DwarningAsError=true -o "$out/RawPositions.olean" -c "$out/RawPositions.c" tests/RawPositions.lean
leanc -O3 -DNDEBUG "$out/RawPositions.c" -o "$out/stock"
lean --run tests/real_apps_bench/Imports.lean >"$out/core"
for entry in both huge edge read skip; do
  "$cli" compile-olean --lib-list "$out/core" "$out/RawPositions.olean" --entry "RawPositions.$entry" \
    --allow-partial --no-catalog --jobs 2 --exe --verify -o "$out/$entry"
  nm "$out/$entry" > "$out/$entry.symbols"
  if grep -Eq ' String\.Pos\.Raw\.(get|next)( |$|_)' "$out/$entry.symbols"; then
    echo "generic position call remains in $entry" >&2
    exit 1
  fi
done
python3 - "$out" <<'PY'
from pathlib import Path
import subprocess, sys
root = Path(sys.argv[1])
def sample(n):
    return ["aβ界🙂z", "", "\0\x7f\u0080\u07ff\u0800\uffff\U00010000\U0010ffff",
            "Aβ"+chr(0x1f600+n%63)+"🦆"][n%4]
def read_at(s, i):
    pos = 0
    for c in s:
        width = len(c.encode('utf-8'))
        if pos == i:
            return ord(c), width
        pos += width
    return ord('A'), 1
invalid = ord('A')*1009 + 1
for n in (*range(96), 113, 719, 1529, 4097):
    i = n//4
    ch, w = read_at(sample(n), i)
    expected = [ch*1009+w,invalid,invalid,ch,i+w]
    stock = list(map(int,subprocess.check_output([root/'stock',str(n)],timeout=5).split()))
    if stock != expected:
        raise SystemExit(f"stock at {n} got {stock}, expected {expected}")
    for entry, want in zip(['both','huge','edge','read','skip'],expected):
        got = subprocess.check_output([root/entry,str(n)],timeout=5)
        if got != f"{want}\n".encode():
            raise SystemExit(f"{entry} at {n} got {got!r}, expected {want}")
print("PASS UTF-8 raw positions, continuation bytes, scalar boundaries and large offsets")
PY
