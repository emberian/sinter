#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run under lake env on Linux x86-64 after building sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cli=${SINTERC:-.lake/build/bin/sinterc}
export LEAN_NUM_THREADS=2
lean -DwarningAsError=true -o "$out/ByteFold.olean" tests/ByteFold.lean
lean --run tests/real_apps_bench/Imports.lean >"$out/core"
for mode in strict ordinary; do
  opts=()
  if [[ "$mode" == ordinary ]]; then opts+=(--allow-partial); fi
  for entry in fold wide pairs slice cap short past; do
    dst="$out/$mode-$entry"
    "$cli" compile-olean --lib-list "$out/core" "$out/ByteFold.olean" --entry "ByteFold.$entry" \
      --no-catalog --jobs 2 --exe --verify "${opts[@]}" -o "$dst"
    if [[ "$entry" == fold || "$entry" == pairs || "$entry" == wide ]]; then
      nm "$dst" > "$dst.symbols"
      if grep -Fq 'ByteArray.foldl' "$dst.symbols"; then
        echo "$entry still uses a generic callback loop" >&2
        exit 1
      fi
    fi
  done
done
python3 - "$out" <<'PY'
from pathlib import Path
import subprocess, sys
root = Path(sys.argv[1])
for n in (0,1,2,3,4,7,9,13,17,113,127,128,255,256,257,997,1333):
    bs = [(i+n+2) % 256 for i in reversed(range(n))]
    k = (1 << 63) + n + 1
    v = k
    s,t = n,17
    for x in bs:
        v = ((v ^ k) * 31 + x) % (1 << 64)
        s,t = s+x,t+s
    def checksum(seq):
        h = n+17
        for x in seq:
            h = (h * 131 + x + n) % 1000000007
        return h
    expected = dict(fold=checksum(bs), wide=v % 1000000007, pairs=s+t,
                    slice=checksum(bs[n%4:max(0,n-1)]), cap=checksum(bs),
                    short=checksum(bs[:n//2]), past=n+17)
    for mode in ('strict','ordinary'):
        for name,want in expected.items():
            got = subprocess.check_output([root / (mode+'-'+name), str(n)], timeout=10)
            if got != f'{want}\n'.encode():
                raise SystemExit(f'{mode} {name} {n} expected {want}, got {got!r}')
print('PASS full byte folds, wide captures, tuple state and slice controls')
PY
