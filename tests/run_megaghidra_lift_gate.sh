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

# Exercise the actual slab, structured interpreter, guest VM and oracle.
lake env lean --run tests/megaghidra.lean "$out" | tee "$out/oracle"
grep -Fq 'divergence = some 5' "$out/oracle"

whole() {
  local name=$1 arch=$2
  "$cli" decompile "$out/$name" --arch "$arch" > "$out/$name.lean"
  cmp "$out/$name.lean" "$out/$name.expected"
  "$cli" lift "$out/$name" --arch "$arch" > "$out/$name.ir"
  grep -Fq 'SRegion.' "$out/$name.ir"
}
for stem in fnv quarter search; do
  whole "x$stem" x86_64
  whole "a$stem" arm64
done
whole crossed x86_64
whole swap sbpf
whole round sbpf
grep -q 'loop ' "$out/xfnv.ir"
grep -q 'loop ' "$out/afnv.ir"
grep -q 'branch ' "$out/swap.ir"
grep -q 'let rec dispatch' "$out/crossed.lean"
for field in reserveX reserveY feeBps amountIn; do
  grep -Fq "pool.$field" "$out/swap.lean"
done

# A complete diamond, short/near Jcc, both test-bit senses and a stack
# spill. The offset of the test branch is relative to its own PC on ARM.
decompile() {
  "$cli" decompile "$3" --arch "$2" > "$out/$1.lean"
}
decompile diamond x86_64 4885ff7407b801000000eb05b802000000c3
decompile nearcc x86_64 4885ff0f840a000000b801000000e905000000b802000000c3
decompile bitzero arm64 4000f8b6200080d2c0035fd6
decompile bitone arm64 4000f8b7200080d2c0035fd6
decompile spill sbpf '7b2af8ff00000000 79a0f8ff00000000 9500000000000000'
decompile choose sbpf 'a501020005000000 b700000001000000 0500010000000000 b700000002000000 9500000000000000'

# Combine the unmodified bodies under distinct names to check every
# recovered definition and concrete calls with one Lean startup.
python3 - "$out" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
with (p / "Recovered.lean").open("w") as f:
    print("import Sinter.MegaGhidra.AlgebraicCleanAndRepIso", file=f)
    print("open Sinter.MegaGhidra Sinter.Ir\nnamespace Output", file=f)
    for path in sorted(p.glob("*.lean")):
        if path.name == "Recovered.lean":
            continue
        source = path.read_text()
        assert source.count("def recovered") == 1
        print("def " + path.stem + source.split("def recovered")[1], file=f)
PY
cat >> "$out/Recovered.lean" <<'LEAN'
private def helloView : ArenaView := ⟨0,7,5,"hello".toUTF8 ++ ⟨Array.replicate 24 0⟩⟩
private def sortedView := (PoolState.mk 2 5 5 9).view
#guard swap ⟨1000,2000,30,100⟩ == some 180
#guard swap ⟨1000,2000,30,0x100000000⟩ == some 0
#guard swap ⟨0,4,5,0⟩ == some 0
#guard xfnv 10 helloView 5 0 == some 0xa430d84680aabd0b
#guard afnv 10 helloView 0 5 == some 0xa430d84680aabd0b
#guard xfnv 2 helloView 5 0 == none
#guard xquarter 0x11111111 0x01020304 0x9b8d6f43 0x01234567 == some 0xcb1cf8ce
#guard aquarter 0x11111111 0x01020304 0x9b8d6f43 0x01234567 == some 0xcb1cf8ce
#guard xsearch 50 sortedView 5 4 0 == some 1
#guard asearch 50 sortedView 0 4 6 == some 3
#guard crossed 50 7 1 == some 0
#guard crossed 50 7 0 == some 0
#guard diamond 0 == some 2 && diamond 1 == some 1
#guard nearcc 0 == some 2 && nearcc 1 == some 1
#guard bitzero 2 == some 2 && bitzero 0x8000000000000000 == some 1
#guard bitone 2 == some 1 && bitone 0x8000000000000000 == some 0x8000000000000000
#guard choose 4 == some 2 && choose 5 == some 1
#guard ((spill sortedView 123 32).map Prod.fst) == some 123

-- The specifications quantify over words, memory and fuel. Reducing
-- the examples alone would miss a disagreement on a different path.
theorem swap_exact (p : PoolState) :
    swap p = some (
      let net := p.amountIn * (10000 - p.feeBps) / 10000
      if p.reserveX ≥ 2^32 ∨ p.reserveY ≥ 2^32 ∨ p.amountIn ≥ 2^32 ∨
          p.feeBps > 10000 ∨ p.reserveX + net = 0 then 0
      else net * p.reserveY / (p.reserveX + net)) := by
  have lim : (2^32 : UInt64) = 4294967296 := by decide
  simp only [swap,lim,beq_iff_eq]
  grind

theorem quarter_agrees (a b c d : UInt64) :
    xquarter a b c d = aquarter a b c d := by rfl

private theorem fnv_step (m : ArenaView) (k : Nat) (h n i prime : UInt64) :
    xfnv.block1 m some k h n i prime = afnv.block1 m some k h n prime i := by
  induction k generalizing h n i with
  | zero => rfl
  | succ k ih =>
    simp only [xfnv.block1,afnv.block1,ih]
    cases (n - 1 != 0) <;> rfl

theorem fnv_agrees (m : ArenaView) (k : Nat) (n i : UInt64) :
    xfnv k m n i = afnv k m i n := by
  simp only [xfnv,afnv,fnv_step,bne]
  cases (n == 0) <;> rfl

private theorem search_step (m : ArenaView) (k pc : Nat) (lo mid key hi base : UInt64) :
    xsearch.dispatch m k pc lo mid key hi base =
      asearch.dispatch m k pc base hi key lo mid := by
  induction k generalizing pc lo mid hi base key with
  | zero => rfl
  | succ k ih =>
    rw [xsearch.dispatch.eq_def,asearch.dispatch.eq_def]
    dsimp only
    split <;> simp only [ih]

theorem search_agrees (m : ArenaView) (k : Nat) (key hi base : UInt64) :
    xsearch k m key hi base = asearch k m base hi key := search_step m k 0 0 0 key hi base
end Output
LEAN
lake env lean "$out/Recovered.lean"

# A backward edge before PC zero, entry into an instruction, missing
# terminators, LDDW continuation targets and unsupported instructions.
refuse() {
  if "$cli" decompile "$1" --arch "$2" >"$out/reject" 2>&1; then
    echo "unexpected decompile success for $1 ($2)" >&2
    exit 1
  fi
  grep -Eqi 'unrecognized|invalid|cannot read' "$out/reject"
}
refuse ebfdc3 x86_64
refuse eb014889c8c3 x86_64
refuse 4889c8 x86_64
refuse 7400c3 x86_64
refuse 20000054c0035fd6 arm64
refuse 00000094 arm64
refuse 9500 sbpf
refuse '0500010000000000 1800000000000000 0000000000000000 9500000000000000' sbpf
refuse '8500000000000000 9500000000000000' sbpf
echo 'PASS multi-block lift and recovered Lean execution on all three targets'
