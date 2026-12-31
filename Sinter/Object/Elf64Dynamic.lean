/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.Elf64Exe

/-! Linux AMD64 ET_EXEC. The auxiliary RX mapping has a stable virtual
address so the process port can be replayed before the text size is known.
The file remains compact. Resolve all slots at startup, then seal the RW
mapping with GNU_RELRO. No text relocations or external link step. -/
set_option autoImplicit false
namespace Sinter.Object.Elf64Dynamic
open Sinter.Backend Elf64Host Elf64Exe

def pltBase : Nat := 0x40000000
def slotAddress (i : Nat) := pltBase + 16 * (i+1)
private def interp := "/lib64/ld-linux-x86-64.so.2"
private def entry : Nat := 544

def library (s : String) : String :=
  match s with
  | "m" => "libm.so.6"
  | "c" => "libc.so.6"
  | "dl" => "libdl.so.2"
  | "pthread" => "libpthread.so.0"
  | "crypto" => "libcrypto.so.3"
  | "ssl" => "libssl.so.3"
  | "sqlite3" => "libsqlite3.so.0"
  | _ => if s.contains "/" || s.endsWith ".so" || s.contains ".so." then s else "lib" ++ s ++ ".so"

structure Layout where
  plt : Nat
  hashOff : Nat
  sym : Nat
  str : Nat
  rela : Nat
  got : Nat
  dyn : Nat
  stop : Nat

def layout (size n libs strSize : Nat) : Layout :=
  let plt := alignUp 4096 (codeOff + size)
  let hashOff := plt + 16*(n+1)
  let sym := alignUp 8 (hashOff + 16 + 4*n)
  let str := sym + 24*(n+1)
  let rela := alignUp 8 (str + strSize)
  let got := alignUp 4096 (rela + 24*n)
  let dyn := alignUp 16 (got + 8*(3+n))
  ⟨plt,hashOff,sym,str,rela,got,dyn,dyn + 16*(libs+11)⟩

def Layout.va (l : Layout) (off : Nat) := pltBase + (off - l.plt)

private def segment (b : CodeBuf) (kind flags off addr len align : Nat) :=
  phdr b kind.toUInt32 flags.toUInt32 off.toUInt64 addr.toUInt64 len.toUInt64 len.toUInt64 align.toUInt64

private def headers (l : Layout) (sh : Nat) : CodeBuf :=
  let b := (CodeBuf.empty sh).put ⟨#[127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0]⟩
    |>.pushU16LE 2 |>.pushU16LE 62 |>.pushU32LE 1 |>.pushU64LE (base+entry).toUInt64
    |>.pushU64LE 64 |>.pushU64LE sh.toUInt64 |>.pushU32LE 0 |>.pushU16LE 64
    |>.pushU16LE 56 |>.pushU16LE 8 |>.pushU16LE 64 |>.pushU16LE 11 |>.pushU16LE 10
  let b := segment b 6 4 64 (base+64) 448 8
  let b := segment b 3 4 512 (base+512) (interp.utf8ByteSize+1) 1
  let b := segment b 1 5 0 base l.plt 4096
  let b := segment b 1 5 l.plt pltBase (l.got-l.plt) 4096
  let b := segment b 1 6 l.got (l.va l.got) (alignUp 4096 l.stop-l.got) 4096
  let b := segment b 2 6 l.dyn (l.va l.dyn) (l.stop-l.dyn) 8
  let b := segment b stackType 6 0 0 0 16
  let b := segment b 0x6474e552 4 l.got (l.va l.got) (alignUp 4096 l.stop-l.got) 1
  ((b.put interp.toUTF8).push8 0).padTo entry

private def pltTable (l : Layout) (n : Nat) : CodeBuf := Id.run do
  let mut b := (CodeBuf.empty (16*(n+1))).push2 0xff 0x35 |>.pushU32LE (l.got+8-(l.plt+6)).toUInt32
    |>.push2 0xff 0x25 |>.pushU32LE (l.got+16-(l.plt+12)).toUInt32 |>.pushU32LE 0x00401f0f
  for i in [:n] do
    let pc := 16*(i+1)
    b := b.push2 0xff 0x25 |>.pushU32LE (l.got+24+i*8-(l.plt+pc+6)).toUInt32
      |>.push8 0x68 |>.pushU32LE i.toUInt32 |>.push8 0xe9 |>.pushU32LE (0 - (pc+16).toUInt32)
  return b

private def strings (names : List String) : ByteArray × List Nat := Id.run do
  let mut b := (CodeBuf.empty 128).push8 0
  let mut offsets := []
  for name in names do
    offsets := b.size :: offsets
    b := (b.put name.toUTF8).push8 0
  return (b.bytes,offsets.reverse)

private def sections := [".interp",".text",".plt",".hash",".dynsym",".dynstr",
  ".rela.plt",".got.plt",".dynamic",".shstrtab"]

private def shdr (b : CodeBuf) (name kind flags addr off len link info align stride : Nat) :=
  b.pushU32LE name.toUInt32 |>.pushU32LE kind.toUInt32 |>.pushU64LE flags.toUInt64
    |>.pushU64LE addr.toUInt64 |>.pushU64LE off.toUInt64 |>.pushU64LE len.toUInt64
    |>.pushU32LE link.toUInt32 |>.pushU32LE info.toUInt32
    |>.pushU64LE align.toUInt64 |>.pushU64LE stride.toUInt64

private def pair (b : CodeBuf) (tag val : Nat) := b.pushU64LE tag.toUInt64 |>.pushU64LE val.toUInt64

private def assemble (l : Layout) (code start str : ByteArray) (names libs : List Nat) :
    Option ByteArray := do
  let n := names.length
  let (sn,[i,t,p,h,s,d,r,g,y,z]) := strings sections | none
  let sh := alignUp 8 (alignUp 4096 l.stop + sn.size)
  let b := ((headers l sh).put start).padTo codeOff |>.put code |>.padTo l.plt
  let mut b := (b.put (pltTable l n).bytes).pushU32LE 1 |>.pushU32LE (n+1).toUInt32
    |>.zeros (8+4*n) |>.padTo l.sym |>.zeros 24
  for name in names do
    b := b.pushU32LE name.toUInt32 |>.push8 0x12 |>.zeros 19
  b := (b.put str).padTo l.rela
  for j in [:n] do
    b := (pair b (l.va (l.got+24+8*j)) ((j+1)*2^32 + 7)).pushU64LE 0
  b := (b.padTo l.got).pushU64LE (l.va l.dyn).toUInt64 |>.zeros 16
  for j in [:n] do
    b := b.pushU64LE (slotAddress j + 6).toUInt64
  b := b.padTo l.dyn
  for lib in libs do b := pair b 1 lib
  for (tag,val) in [(4,l.va l.hashOff),(5,l.va l.str),(6,l.va l.sym),(10,str.size),(11,24),
      (3,l.va l.got),(2,24*n),(20,7),(23,l.va l.rela),(24,0),(0,0)] do
    b := pair b tag val
  b := ((b.padTo (alignUp 4096 l.stop)).put sn).padTo sh |>.zeros 64
  b := shdr b i 1 2 (base+512) 512 (interp.utf8ByteSize+1) 0 0 1 0
  b := shdr b t 1 6 (base+entry) entry (codeOff+code.size-entry) 0 0 16 0
  b := shdr b p 1 6 pltBase l.plt (16*(n+1)) 0 0 16 16
  b := shdr b h 5 2 (l.va l.hashOff) l.hashOff (16+4*n) 5 0 4 4
  b := shdr b s 11 2 (l.va l.sym) l.sym (24*(n+1)) 6 1 8 24
  b := shdr b d 3 2 (l.va l.str) l.str str.size 0 0 1 0
  b := shdr b r 4 0x42 (l.va l.rela) l.rela (24*n) 5 8 8 24
  b := shdr b g 1 3 (l.va l.got) l.got (8*(3+n)) 0 0 8 8
  b := shdr b y 6 3 (l.va l.dyn) l.dyn (l.stop-l.dyn) 6 0 8 16
  b := shdr b z 3 0 0 (alignUp 4096 l.stop) sn.size 0 0 1 0
  return b.bytes

/-- Read back the actual program headers, including the RW segment and
the PT_DYNAMIC subrange, and the dynamic tags used by the loader. -/
def headersOK (b : ByteArray) (l : Layout) (n k : Nat) : Bool :=
  let f := field (rdByteDirect b)
  let j := l.dyn+16*k
  hasMagic (rdByteDirect b) && f 16 2 == 2 && f 18 2 == 62 && f 24 8 == base+entry &&
  f 32 8 == 64 && f 54 2 == 56 && f 56 2 == 8 &&
  f 120 4 == 3 && f 128 8 == 512 && f 152 8 == interp.utf8ByteSize+1 &&
  f 176 4 == 1 && f 180 4 == 5 && f 184 8 == 0 && f 192 8 == base &&
  f 208 8 == l.plt && f 216 8 == l.plt && f 224 8 == 4096 &&
  f 232 4 == 1 && f 236 4 == 5 && f 240 8 == l.plt && f 248 8 == pltBase &&
  f 264 8 == l.got-l.plt && f 272 8 == l.got-l.plt && f 280 8 == 4096 &&
  f 288 4 == 1 && f 292 4 == 6 &&
  f 296 8 == l.got && f 304 8 == l.va l.got && f 320 8 == alignUp 4096 l.stop-l.got && decide (alignUp 4096 l.stop ≤ b.size) &&
  f 328 8 == f 320 8 && f 336 8 == 4096 && f 400 4 == stackType && f 404 4 == 6 &&
  f 456 4 == 0x6474e552 && f 472 8 == l.va l.got && f 496 8 == f 320 8 &&
  f 344 4 == 2 && f 348 4 == 6 && f 352 8 == l.dyn && f 360 8 == l.va l.dyn &&
  f 376 8 == l.stop-l.dyn && f 384 8 == l.stop-l.dyn &&
  f 392 8 == 8 && f (j+16) 8 == 5 && f (j+24) 8 == l.va l.str &&
  f (j+32) 8 == 6 && f (j+40) 8 == l.va l.sym && f (j+72) 8 == 24 &&
  f (j+80) 8 == 3 && f (j+88) 8 == l.va l.got && f (j+104) 8 == 24*n &&
  f (j+96) 8 == 2 && f (j+112) 8 == 20 && f (j+120) 8 == 7 &&
  f (j+128) 8 == 23 && f (j+136) 8 == l.va l.rela &&
  f (j+144) 8 == 24 && f (j+160) 8 == 0

def slotOK (b : ByteArray) (l : Layout) (i : Nat) : Bool :=
  let f := field (rdByteDirect b)
  let pc := l.plt+16*(i+1)
  let cell := l.got+8*(i+3)
  let rel := l.rela+24*i
  f pc 2 == 0x25ff && pc+6+f (pc+2) 4 == cell && f (pc+6) 1 == 0x68 &&
  f (pc+7) 4 == i && f (pc+11) 1 == 0xe9 && f (pc+12) 4 + 16*(i+2) == 2^32 &&
  f cell 8 == slotAddress i+6 && f rel 8 == l.va cell &&
  f (rel+8) 8 == (i+1)*2^32+7 && f (rel+16) 8 == 0

def Bounds (l : Layout) (size n k file : Nat) : Prop :=
  codeOff+size ≤ l.plt ∧ base+l.plt ≤ pltBase ∧ l.plt % 4096 = 0 ∧
  l.plt+16*(n+1) ≤ l.sym ∧ l.sym+24*(n+1) ≤ l.rela ∧ l.rela % 8 = 0 ∧
  l.rela+24*n ≤ l.got ∧ l.got % 4096 = 0 ∧ l.got+8*(n+3) ≤ l.dyn ∧
  l.dyn % 16 = 0 ∧ l.dyn+16*(k+11) = l.stop ∧ l.stop ≤ file ∧ file < 2^31

instance (l : Layout) (a b c d : Nat) : Decidable (Bounds l a b c d) := by
  unfold Bounds
  infer_instance

def check (b : ByteArray) (l : Layout) (size n k : Nat) : Bool :=
  decide (Bounds l size n k b.size) && headersOK b l n k && (List.range n).all (slotOK b l)

private def validName (s : String) := !s.isEmpty && !s.contains '\x00'

def writeDynamicElf64Exe (cfg : Launch) (code : ByteArray) (imports libraries : List String) :
    Option ByteArray := do
  guard (!imports.isEmpty && (imports ++ libraries).all validName &&
    cfg.targets.all (· < code.size) && code.size < pltBase-base-codeOff)
  let start ← startBytes cfg
  guard (entry + start.length ≤ codeOff)
  let libs := (libraries.map library ++ ["libc.so.6"]).eraseDups
  let (str,offsets) := strings (imports ++ libs)
  let l := layout code.size imports.length libs.length str.size
  let img ← assemble l code ⟨start.toArray⟩ str (offsets.take imports.length) (offsets.drop imports.length)
  if check img l code.size imports.length libs.length then some img else none

/-- Every successful emission has nonoverlapping, aligned tables. For
each import, the encoded RIP-relative jump and the loader's JUMP_SLOT
name the same in-bounds GOT cell. -/
theorem writeDynamicElf64Exe_certified {cfg : Launch} {code img : ByteArray}
    {imports libraries : List String}
    (h : writeDynamicElf64Exe cfg code imports libraries = some img) :
    ∃ l k, Bounds l code.size imports.length k img.size ∧
      headersOK img l imports.length k = true ∧
      ∀ i < imports.length, slotOK img l i = true ∧
        (l.plt+16*(i+1)) % 16 = 0 ∧ l.plt+16*(i+1)+16 ≤ l.rela ∧
        l.rela+24*i+24 ≤ l.got ∧ (l.got+8*(i+3)) % 8 = 0 ∧
        l.got+8*(i+3)+8 ≤ l.dyn ∧ slotAddress i < 2^32 := by
  simp only [writeDynamicElf64Exe, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,out,_,h⟩ := h
  split at h
  · rename_i ok
    injection h with eq
    subst out
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at ok
    refine ⟨_,_,ok.1.1,ok.1.2,fun i hi => ⟨ok.2 i hi,?_⟩⟩
    have bounds := ok.1.1
    unfold Bounds at bounds
    unfold slotAddress pltBase
    omega
  · contradiction

/-- The serialized PT_DYNAMIC header, independent of the layout model.
Its file extent lies inside the writable PT_LOAD, ends inside the image,
and contains only complete, aligned Elf64_Dyn entries. -/
theorem dynamic_segment_bounds {cfg : Launch} {code img : ByteArray}
    {imports libraries : List String}
    (h : writeDynamicElf64Exe cfg code imports libraries = some img) :
    let f := field (rdByteDirect img)
    f 344 4 = 2 ∧ f 352 8 % 16 = 0 ∧ f 376 8 % 16 = 0 ∧
    f 296 8 ≤ f 352 8 ∧ f 352 8 + f 376 8 ≤ f 296 8 + f 320 8 ∧
    f 352 8 + f 376 8 ≤ img.size ∧ f 376 8 = f 384 8 := by
  obtain ⟨l,k,ranges,headers,_⟩ := writeDynamicElf64Exe_certified h
  simp only [headersOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at headers
  unfold Bounds at ranges
  have pad : l.stop ≤ alignUp 4096 l.stop := by
    simp only [alignUp]
    split <;> omega
  dsimp only
  omega

end Sinter.Object.Elf64Dynamic
