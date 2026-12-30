#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
cli=.lake/build/bin/sinterc
out=$(mktemp -d .lake/lift-XXXXXXXX)
trap 'rm -rf "$out"' EXIT

lift() {
  local pattern=$1
  shift
  "$cli" lift "$@" --roundtrip >"$out/log"
  grep -Fq "$pattern" "$out/log"
  grep -Fq 'SRegion.' "$out/log"
  grep -Fq 'roundtrip OK' "$out/log"
}
reject() {
  if "$cli" lift "$@" >"$out/log" 2>&1; then
    echo "unexpected lift success for $*" >&2
    exit 1
  fi
  grep -Eqi 'unrecognized|invalid|cannot read' "$out/log"
}

# Real machine instructions, including the exact flag producer and consumer.
lift 'cmovb' '48 39 c8 48 0f 42 da'
lift 'cmove' 4839c8480f44da
lift 'cmovne' 4839c8480f45da
lift 'branch 4' 4839c87204 --arch x86_64
lift 'je +4' 4839c87404
lift 'jne +4' 4839c87504
lift 'jz +4' 4885c07404
lift 'and64' 0xa8017504
lift 'sliceLoad' 4d8b241b
lift 'sliceStore' 4d89241b
lift 'sliceLoad' 4d8b641b08
lift 'sliceStore' 4d89641b08
lift 'sliceLoad' 4c8b64f318
lift 'sliceStore' 4c8964f318
xdiv=48baabaaaaaaaaaaaaaa48f7e248c1ea01
lift 'udiv64' "$xdiv"
lift 'urem64' "4889c1${xdiv}488d14524829d1"
lift 'b.lo' 3f0003eb43000054 --arch arm64
lift 'b.eq' 3f0003eb40000054 --arch arm64
lift 'b.ne' 3f0003eb41000054 --arch arm64
lift 'csel' 3f0003eb4430849a --arch arm64
lift 'csel' 3f0003eb4400849a --arch arm64
lift 'csel' 3f0003eb4410849a --arch arm64
lift 'ldp' 228c40a9 --arch arm64
lift 'stp' 228c00a9 --arch arm64
lift 'cbz' 410000b4 --arch arm64
lift 'tst' 3f0040f241000054 --arch arm64
lift 'sliceLoad' 0d02018ba20140f9 --arch arm64
lift 'sliceStore' 0d02018ba20100f9 --arch arm64
lift 'sliceLoad' 0d02018ba20540f9 --arch arm64
lift 'sliceStore' 0d02018ba20500f9 --arch arm64
lift 'sliceLoad' 2d0c038ba20d40f9 --arch arm64
lift 'sliceStore' 2d0c038ba20d00f9 --arch arm64
adiv=625595d24255b5f2427c019be287428b
lift 'udiv64' "$adiv" --arch arm64
lift 'urem64' "${adiv}4d04028b22000dcb" --arch arm64

# Minimal section tables use nonzero text offsets and unrelated leading bytes.
python3 - "$out" <<'PY'
from pathlib import Path
from struct import pack_into
import sys

root = Path(sys.argv[1])
x = bytes.fromhex("904839c87204c3")
a = bytes.fromhex("1f2003d53f0040f241000054c0035fd6")
(root/"raw").write_bytes(x)
b = bytearray(320)
b[:7] = b"\x7fELF\x02\x01\x01"
pack_into("<HHI", b, 16, 1, 62, 1)
pack_into("<Q", b, 40, 128)
pack_into("<6H", b, 52, 64, 0, 0, 64, 3, 2)
b[64:64+len(x)] = x
names = b"\0.text\0.shstrtab\0"
b[80:80+len(names)] = names
pack_into("<IIQQQQ", b, 192, 1, 1, 6, 0, 64, len(x))
pack_into("<IIQQQQ", b, 256, 7, 3, 0, 0, 80, len(names))
(root/"elf").write_bytes(b)
(root/"short").write_bytes(b[:200])
b = bytearray(120)
pack_into("<7B", b, 0, 127, 69, 76, 70, 2, 1, 1)
pack_into("<HHI", b, 16, 3, 62, 1)
pack_into("<Q", b, 32, 64)
pack_into("<3H", b, 52, 64, 56, 1)
pack_into("<IIQQQQQ", b, 64, 1, 5, 120, 120, 120, len(x), len(x))
(root/"stripped").write_bytes(b+x)
b = bytearray(184)
pack_into("<8I", b, 0, 0xfeedfacf, 0x0100000c, 0, 1, 1, 152, 0, 0)
pack_into("<II16sQQQQIIII", b, 32, 25, 152, b"__TEXT", 0, len(a), 184, len(a), 5, 5, 1, 0)
pack_into("<16s16sQQI", b, 104, b"__text", b"__TEXT", 0, len(a), 184)
(root/"mach").write_bytes(b+a)
(root/"bad").write_bytes(b[:160])
PY
for file in raw elf stripped; do
  lift 'jb +4' "$out/$file" --offset 1 --len 5
done
lift 'b.ne' "$out/mach" --offset 4 --len 8
reject "$out/mach" --arch x86_64 --offset 4 --len 8
reject "$out/short" --offset 1 --len 5
reject "$out/bad" --offset 4 --len 8
reject "$out/raw" --offset 1 --len 12
reject 4839c831c07204
reject 4839c87204c3
reject 410000b4c0035fd6 --arch arm64
reject a801750
reject a8017504 --offset -1
reject a8017504 --arch x86_64 --arch arm64
echo 'PASS Isle lift, byte-exact roundtrip, container sections and refusals'
