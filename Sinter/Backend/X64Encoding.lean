/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.CodeBuf

/-! Shared instruction encoders for the native backend and the in-process IR compiler. -/
set_option autoImplicit false
namespace Sinter.Backend.X64
open Sinter.Ir Sinter.Backend

/-! ## 1. Architectural x86-64 Register Encoding (`0..15`) -/

abbrev PReg := UInt8

def rax : PReg := 0
def rcx : PReg := 1
def rdx : PReg := 2
def rbx : PReg := 3
def rsp : PReg := 4
def rbp : PReg := 5
def rsi : PReg := 6
def rdi : PReg := 7
def r8  : PReg := 8
def r9  : PReg := 9
def r10 : PReg := 10
def r11 : PReg := 11
def r12 : PReg := 12
def r13 : PReg := 13
def r14 : PReg := 14
def r15 : PReg := 15 -- Pinned `arenas` table base pointer

/-- Map allocatable register index `0..9` to physical x86-64 GPR (disjoint from `rax, rcx, rdx, rsp, rbp, r15`). -/
def physGprOf : UInt8 → PReg
  | 0 => rbx
  | 1 => r12
  | 2 => r13
  | 3 => r14
  | 4 => rsi
  | 5 => rdi
  | 6 => r8
  | 7 => r9
  | 8 => r10
  | _ => r11

/-- SysV AMD64 incoming scalar argument registers `a0..a4` (`rdi` is `arenas`). -/
def abiArgReg : Nat → PReg
  | 0 => rsi
  | 1 => rdx
  | 2 => rcx
  | 3 => r8
  | _ => r9

/-- Map allocatable XMM index `0..11` to physical `xmm0..xmm11` (`xmm12..xmm15` reserved as scratch!). -/
@[inline] def physSimdOf (idx : UInt8) : PReg := idx &&& 15

def xmm12 : PReg := 12
def xmm13 : PReg := 13
def xmm14 : PReg := 14
def xmm15 : PReg := 15

/-! ## 2. Compact Intel SDM x86-64 Byte Encoders -/

@[inline] def u16LE (v : UInt16) := Encoding.two v.toUInt8 (v >>> 8).toUInt8
@[inline] def u32LE := Encoding.word
@[inline] def u64LE (v : UInt64) := u32LE v.toUInt32 ++ u32LE (v >>> 32).toUInt32

@[inline] def rex (w r x b : Bool) : UInt8 :=
  0x40 + (if w then 8 else 0) + (if r then 4 else 0) + (if x then 2 else 0) + (if b then 1 else 0)

@[inline] def rexOpt32 (r x b : Bool) : Encoding :=
  if r || x || b then (Encoding.one (rex false r x b)) else Encoding.nil

@[inline] def modrm (mod reg rm : UInt8) : UInt8 :=
  ((mod &&& 3) <<< 6) ||| ((reg &&& 7) <<< 3) ||| (rm &&& 7)

@[inline] def sib (scale idx base : UInt8) : UInt8 :=
  ((scale &&& 3) <<< 6) ||| ((idx &&& 7) <<< 3) ||| (base &&& 7)

@[inline] def fitsDisp8 (d : Int) : Bool :=
  decide (-128 ≤ d ∧ d ≤ 127)

@[inline] def disp8Byte (d : Int) : UInt8 :=
  (Int8.ofInt d).toUInt8

@[inline] def disp32Bytes (d : Int) : Encoding :=
  u32LE (Int32.ofInt d).toUInt32

/-- Encode `[base + disp]` ModRM + optional SIB + displacement bytes. -/
def memBaseDisp (regField base : PReg) (disp : Int) : Encoding :=
  let bLo := base &&& 7
  let needSib := bLo == 4 -- rsp / r12
  if disp == 0 && bLo != 5 then
    if needSib then (Encoding.two (modrm 0 regField 4) (sib 0 4 bLo))
    else (Encoding.one (modrm 0 regField bLo))
  else if fitsDisp8 disp then
    if needSib then (Encoding.three (modrm 1 regField 4) (sib 0 4 bLo) (disp8Byte disp))
    else (Encoding.two (modrm 1 regField bLo) (disp8Byte disp))
  else
    if needSib then (Encoding.two (modrm 2 regField 4) (sib 0 4 bLo)) ++ disp32Bytes disp
    else (Encoding.one (modrm 2 regField bLo)) ++ disp32Bytes disp

/-- Encode `[base + idx]` (`idx ≠ rsp`) ModRM + SIB (`disp = 0`, or `disp8 = 0` when `base ∈ {rbp, r13}`). -/
def memBaseIdx (regField base idx : PReg) : Encoding :=
  let bLo := base &&& 7
  let iLo := idx &&& 7
  if bLo == 5 then
    (Encoding.three (modrm 1 regField 4) (sib 0 iLo bLo) 0)
  else
    (Encoding.two (modrm 0 regField 4) (sib 0 iLo bLo))

/-- `PUSH r64` / `POP r64`. -/
def encPush (r : PReg) : Encoding :=
  (if r ≥ 8 then (Encoding.one (rex false false false true)) else Encoding.nil) ++ (Encoding.one (0x50 + (r &&& 7)))

def encPop (r : PReg) : Encoding :=
  (if r ≥ 8 then (Encoding.one (rex false false false true)) else Encoding.nil) ++ (Encoding.one (0x58 + (r &&& 7)))

/-- `MOV dst64, src64` (`REX.W 89 /r`). -/
def encMov64rr (dst src : PReg) : Encoding :=
  if dst == src then Encoding.nil
  else (Encoding.three (rex true (src ≥ 8) false (dst ≥ 8)) 0x89 (modrm 3 src dst))

/-- `MOV dst32, src32` (`[REX] 89 /r`, zero-extends to 64-bit). -/
def encMov32rr (dst src : PReg) : Encoding :=
  rexOpt32 (src ≥ 8) false (dst ≥ 8) ++ (Encoding.two 0x89 (modrm 3 src dst))

/-- `MOV dst64, imm64` (compact `xor r32, r32` for `0`, `mov r32, imm32` for `< 2^32`, `movabs` otherwise). -/
def encMov64ri (dst : PReg) (imm : UInt64) : Encoding :=
  if imm == 0 then
    rexOpt32 (dst ≥ 8) false (dst ≥ 8) ++ (Encoding.two 0x31 (modrm 3 dst dst))
  else if imm < 0x100000000 then
    (if dst ≥ 8 then (Encoding.one (rex false false false true)) else Encoding.nil) ++ (Encoding.one (0xB8 + (dst &&& 7))) ++ u32LE imm.toUInt32
  else
    (Encoding.two (rex true false false (dst ≥ 8)) (0xB8 + (dst &&& 7))) ++ u64LE imm

/-- `MOV dst64, [base + disp]` (`REX.W 8B /r`). -/
def encLoad64Disp (dst base : PReg) (disp : Int) : Encoding :=
  (Encoding.two (rex true (dst ≥ 8) false (base ≥ 8)) 0x8B) ++ memBaseDisp dst base disp

/-- `MOV [base + disp], src64` (`REX.W 89 /r`). -/
def encStore64Disp (base src : PReg) (disp : Int) : Encoding :=
  (Encoding.two (rex true (src ≥ 8) false (base ≥ 8)) 0x89) ++ memBaseDisp src base disp

/-- Indexed load `dst := [base + idx]` for `MemWidth` (`w8..w64`) with zero/sign extension. -/
def encLoadIndexed (w : MemWidth) (zext : Bool) (dst base idx : PReg) : Encoding :=
  let r := dst ≥ 8
  let x := idx ≥ 8
  let b := base ≥ 8
  match w, zext with
  | .w8, true   => rexOpt32 r x b ++ (Encoding.two 0x0F 0xB6) ++ memBaseIdx dst base idx
  | .w8, false  => (Encoding.three (rex true r x b) 0x0F 0xBE) ++ memBaseIdx dst base idx
  | .w16, true  => rexOpt32 r x b ++ (Encoding.two 0x0F 0xB7) ++ memBaseIdx dst base idx
  | .w16, false => (Encoding.three (rex true r x b) 0x0F 0xBF) ++ memBaseIdx dst base idx
  | .w32, true  => rexOpt32 r x b ++ (Encoding.one 0x8B) ++ memBaseIdx dst base idx
  | .w32, false => (Encoding.two (rex true r x b) 0x63) ++ memBaseIdx dst base idx
  | _, _        => (Encoding.two (rex true r x b) 0x8B) ++ memBaseIdx dst base idx

/-- Indexed store `[base + idx] := src` for `MemWidth` (`w8..w64`). -/
def encStoreIndexed (w : MemWidth) (base idx src : PReg) : Encoding :=
  let r := src ≥ 8
  let x := idx ≥ 8
  let b := base ≥ 8
  match w with
  | .w8  => (Encoding.two (rex false r x b) 0x88) ++ memBaseIdx src base idx
  | .w16 => (Encoding.one 0x66) ++ rexOpt32 r x b ++ (Encoding.one 0x89) ++ memBaseIdx src base idx
  | .w32 => rexOpt32 r x b ++ (Encoding.one 0x89) ++ memBaseIdx src base idx
  | _    => (Encoding.two (rex true r x b) 0x89) ++ memBaseIdx src base idx

/-- `ADD/OR/AND/SUB/XOR/CMP dst, src` (64-bit or 32-bit). -/
def encBinRr (is64 : Bool) (opc : UInt8) (dst src : PReg) : Encoding :=
  let pref := if is64 then (Encoding.one (rex true (src ≥ 8) false (dst ≥ 8))) else rexOpt32 (src ≥ 8) false (dst ≥ 8)
  pref ++ (Encoding.two opc (modrm 3 src dst))

/-- Group-1 immediate `op dst, sign-ext imm32` (`83 /ext ib` when `fitsDisp8`, `81 /ext id` otherwise). -/
def encGrp1Imm (is64 : Bool) (ext : UInt8) (dst : PReg) (imm : Int) : Encoding :=
  let pref := if is64 then (Encoding.one (rex true false false (dst ≥ 8))) else rexOpt32 false false (dst ≥ 8)
  if fitsDisp8 imm then
    pref ++ (Encoding.three 0x83 (modrm 3 ext dst) (disp8Byte imm))
  else
    pref ++ (Encoding.two 0x81 (modrm 3 ext dst)) ++ disp32Bytes imm

/-- Distances from the unmodified stack pointer. Include the final
partial page without reading below the frame. Exactly one page also
needs a touch before the next CALL. -/
def probeOffsets (bytes : Nat) : List Nat :=
  if bytes < 4096 then [] else
    (List.range ((bytes + 4095) / 4096)).map fun i => min bytes (4096 * (i+1))

/-- RAX is scratch at procedure entry. Keep the stack pointer unchanged
until all the reads have completed, including on a guard-page fault. -/
def encStackAlloc (bytes : Nat) : Encoding :=
  if bytes == 0 then Encoding.nil else
    (probeOffsets bytes).encode (fun n => encLoad64Disp rax rsp (-(n : Int))) ++
    encGrp1Imm true 5 rsp bytes

/-- No gap larger than a page. The final read reaches the new RSP. -/
theorem probeOffsets_cover {bytes : Nat} (h : 4096 ≤ bytes) :
    bytes ∈ probeOffsets bytes ∧
    ∀ d < bytes, ∃ n ∈ probeOffsets bytes, d < n ∧ n ≤ d + 4096 ∧ n ≤ bytes := by
  have cover : ∀ d < bytes, ∃ n ∈ probeOffsets bytes, d < n ∧ n ≤ d + 4096 ∧ n ≤ bytes := by
    intro d hd
    refine ⟨min bytes (4096 * (d / 4096 + 1)), ?_, by omega⟩
    simp only [probeOffsets, Nat.not_lt.mpr h, ↓reduceIte]
    exact List.mem_map.mpr ⟨d / 4096, List.mem_range.mpr (by omega), rfl⟩
  obtain ⟨n,hn,_,_,_⟩ := cover (bytes-1) (by omega)
  have eq : n = bytes := by omega
  exact ⟨eq ▸ hn, cover⟩

theorem encStackAlloc_view {bytes : Nat} (h : 4096 ≤ bytes) :
    (encStackAlloc bytes).view =
      (probeOffsets bytes).flatMap (fun (n : Nat) => (encLoad64Disp rax rsp (-(n : Int))).view) ++
      (encGrp1Imm true 5 rsp bytes).view := by
  simp [encStackAlloc, show bytes ≠ 0 by omega]

/-- `SHL/SHR/SAR dst, CL` (`D3 /ext`). -/
def encShiftCl (is64 : Bool) (ext : UInt8) (dst : PReg) : Encoding :=
  let pref := if is64 then (Encoding.one (rex true false false (dst ≥ 8))) else rexOpt32 false false (dst ≥ 8)
  pref ++ (Encoding.two 0xD3 (modrm 3 ext dst))

/-- `SHL/SHR/SAR dst, imm8` (`C1 /ext ib`). -/
def encShiftImm (is64 : Bool) (ext : UInt8) (dst : PReg) (imm8 : UInt8) : Encoding :=
  let pref := if is64 then (Encoding.one (rex true false false (dst ≥ 8))) else rexOpt32 false false (dst ≥ 8)
  pref ++ (Encoding.three 0xC1 (modrm 3 ext dst) imm8)

/-- `IMUL dst, src` (`0F AF /r`). -/
def encImulRr (is64 : Bool) (dst src : PReg) : Encoding :=
  let pref := if is64 then (Encoding.one (rex true (dst ≥ 8) false (src ≥ 8))) else rexOpt32 (dst ≥ 8) false (src ≥ 8)
  pref ++ (Encoding.three 0x0F 0xAF (modrm 3 dst src))

/-- SETcc writes AL, then MOVZX writes the entire result register. -/
def encSetccInto (dst : PReg) (ccCode : UInt8) : Encoding :=
  (Encoding.four 0x0F (0x90 + (ccCode &&& 15)) 0xC0 (rex true (dst ≥ 8) false false) ++ Encoding.three 0x0F 0xB6 (modrm 3 dst rax))

def encSetccRax (ccCode : UInt8) : Encoding := encSetccInto rax ccCode

end Sinter.Backend.X64
