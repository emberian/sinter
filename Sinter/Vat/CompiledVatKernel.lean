/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.EvalFast
import Lean.Elab.Tactic.Basic
import Sinter.Bootstrap.SbpfBootstrap
import Sinter.Ui.ComputeRaster

/-!
# Native vat kernel

Each argument list follows the implicit Sinter arena-table argument. Views have
power-of-two backing with a guard tail, but *logical* byte lengths. View 0
starts with a naturally aligned revoked word and the scene id at byte 8.
Views 1–4 are the generation, flags, membrane and ancestor columns. Views 5–11
hold the draw tape, parent, cached sibling ordinal, style, box, per-pass change
bit and vat state respectively. Node indices and pixel coordinates are u32.
The host owns view lifetimes. Only revocation may race an active frame.

View 0 also holds a cooperative work quota (u32 at 12, zero for the whole
frame), a cursor (u64 at 16, vats first then rows) and the append position
(u64 at 24). Start with both positions zero. After a yield, transfer the
views without their host pointers and re-enter with the same arguments.
The last slice clears all three fields. This is a continuation at a loop
header, not a dump of native registers or an asynchronous interrupt.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

set_option Elab.async false
namespace Sinter.Vat.Compiled

open Sinter.Ir Sinter.Bootstrap Sinter.Bootstrap.BuildM Sinter.Ui

def refused : UInt64 := 0xffffffffffffffff
def suspended : UInt64 := 0xfffffffffffffffe

private def lengthIn (vid : UInt16) (shift : UInt32) : BuildM VReg := do
  let d ← freshReg .i64
  emit (.viewLen d vid (← get).liveTok)
  if shift == 0 then return d
  aluI .lshr64 d shift

/-- Masked loads are spatially confined even on refusal. Compare the *unmasked*
row with each logical column length before granting any access. -/
def validateFunc : SinterFunc := buildFunc "sinter_vat_validate_cap" 2 do
  let (_, p) ← beginBlock [.i64, .i64]
  let cap := p[0]!
  let req := p[1]!
  let zero ← constI64 0
  let row ← alu .add32 cap zero  -- zero-extend the low 32 bits
  let gen ← aluI .and64 (← aluI .lshr64 cap 32) 0xffff
  let rights ← aluI .and64 (← aluI .lshr64 cap 48) 0xff
  let arena ← aluI .and64 (← aluI .lshr64 cap 56) 0xff
  let idOk ← cmp .eq arena (← load .w8 true 0 zero 8)
  let auth ← cmp .eq (← alu .and64 rights req) req
  let gOk ← cmp .ult row (← lengthIn 1 1)
  let fOk ← cmp .ult row (← lengthIn 2 2)
  let mOk ← cmp .ult row (← lengthIn 3 0)
  let current ← load .w16 true 1 (← aluI .shl64 row 1)
  let flags ← load .w32 true 2 (← aluI .shl64 row 2)
  let mid ← load .w8 true 3 row
  let inBank ← cmp .ult mid (← lengthIn 4 3)
  let ancestors ← load .w64 true 4 (← aluI .shl64 mid 3)
  let revoked ← load .w64 true 0 zero
  let clear ← cmp .eq (← alu .and64 ancestors revoked) zero
  let live ← cmp .ne (← aluI .lshr64 flags 31) zero
  let fresh ← cmp .eq current gen
  let bounds ← alu .and64 gOk (← alu .and64 fOk mOk)
  let own ← alu .and64 idOk auth
  let valid ← alu .and64 (← alu .and64 own bounds)
    (← alu .and64 (← alu .and64 fresh live) (← alu .and64 inBank clear))
  endRet (← sel valid row (← aluI .sub64 zero 1)) -- all ones on refusal

/-- Out-of-range ids must not wrap the hardware shift count and revoke the root. -/
def revokeFunc : SinterFunc := buildFunc "sinter_vat_revoke_membrane" 1 do
  let (_, p) ← beginBlock [.i64]
  let id := p[0]!
  let ok ← cmp .ult id (← constI64 64)
  let mask ← sel ok (← alu .shl64 (← constI64 1) id) (← constI64 0)
  let out ← freshReg .tok
  emit (.atomicOr64 out 0 mask (← get).liveTok)
  modify fun s => { s with liveTok := out }
  endRet ok

/-- This is the sole writer of the y0 word in a DrawCmd32. -/
def chromeFunc : SinterFunc := buildFunc "store_chrome_y0" 3 do
  let (_, p) ← beginBlock [.i64, .i64, .i64]
  let y ← sel (← cmp .ult p[1]! p[2]!) p[2]! p[1]!
  store .w32 5 p[0]! y 8
  endRet y

/-- The capability and tape proofs quantify over any frame procedure in slot 3. -/
def moduleWith (tick : SinterFunc) (entry : UInt16) : SinterModule :=
  { funcs := #[validateFunc, revokeFunc, chromeFunc, tick], entryFunc := entry }

structure Views where
  ctl : ArenaView
  gen : ArenaView
  flags : ArenaView
  mem : ArenaView
  anc : ArenaView
  tape : ArenaView := default
  parent : ArenaView := default
  ordinal : ArenaView := default
  style : ArenaView := default
  boxes : ArenaView := default
  changed : ArenaView := default
  vats : ArenaView := default

def Views.table (v : Views) : Array ArenaView :=
  #[v.ctl, v.gen, v.flags, v.mem, v.anc, v.tape, v.parent, v.ordinal,
    v.style, v.boxes, v.changed, v.vats]

/-- Representation invariant for the five input views. No assumptions on the
contents of padding, dead rows, other arenas or the candidate capability. -/
structure Encodes (v : Views) (a : SoaSceneArena) (b : MembraneBank) : Prop where
  id : v.ctl.readMasked .w8 true 0 8 = a.arenaId.toUInt64
  revoked : v.ctl.readMasked .w64 true 0 0 = b.revokedMask
  gens : (v.gen.byteLen >>> 1).toNat = a.gen_u16.size
  rows : (v.flags.byteLen >>> 2).toNat = a.flags_dirty_u32.size
  mids : v.mem.byteLen.toNat = a.membrane_u8.size
  masks : (v.anc.byteLen >>> 3).toNat = b.ancMask.size
  generation : ∀ (r : UInt32) (h : r.toNat < a.gen_u16.size),
    v.gen.readMasked .w16 true (r.toUInt64 <<< 1) 0 = a.gen_u16[r.toNat].toUInt64
  flag : ∀ (r : UInt32) (h : r.toNat < a.flags_dirty_u32.size),
    v.flags.readMasked .w32 true (r.toUInt64 <<< 2) 0 = a.flags_dirty_u32[r.toNat].toUInt64
  membrane : ∀ (r : UInt32) (h : r.toNat < a.membrane_u8.size),
    v.mem.readMasked .w8 true r.toUInt64 0 = a.membrane_u8[r.toNat].toUInt64
  ancestor : ∀ (i : UInt8) (h : i.toNat < b.ancMask.size),
    v.anc.readMasked .w64 true (i.toUInt64 <<< 3) 0 = b.ancMask[i.toNat]

private def bit (x : Bool) : UInt64 := if x then 1 else 0

private theorem bit_and (x y : Bool) : bit x &&& bit y = bit (x && y) := by
  cases x <;> cases y <;> rfl

private theorem bit_ne (x : Bool) : (bit x != 0) = x := by cases x <;> rfl

private def checkWords (v : Views) (arena rights gen row req : UInt64) : UInt64 :=
  let mid := v.mem.readMasked .w8 true row 0
  let fl := v.flags.readMasked .w32 true (row <<< 2) 0
  let anc := v.anc.readMasked .w64 true (mid <<< 3) 0
  let own := bit (arena == v.ctl.readMasked .w8 true 0 8) &&& bit ((rights &&& req) == req)
  let bounds := bit (row < (v.gen.byteLen >>> 1)) &&&
    (bit (row < (v.flags.byteLen >>> 2)) &&& bit (row < v.mem.byteLen))
  let alive := bit (v.gen.readMasked .w16 true (row <<< 1) 0 == gen) &&&
    bit ((fl >>> 31) != 0)
  let clear := bit (mid < (v.anc.byteLen >>> 3)) &&&
    bit ((anc &&& v.ctl.readMasked .w64 true 0 0) == 0)
  if (((own &&& bounds) &&& (alive &&& clear)) != 0) then row else refused

-- Have the kernel check Eq.refl directly. Elaborator reduction on the slab
-- decoder expands the builder repeatedly before reaching a concrete opcode.
open Lean Meta Elab Tactic in
local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let some (_, _, rhs) := (← getMainTarget).eq? | throwError "expected equality"
  goal.assign (← mkEqRefl rhs)
  replaceMainGoal []

private theorem eval_validate (tick : SinterFunc) (v : Views) (raw req : UInt64) :
    evalModule 64 (moduleWith tick 0) [raw, req] v.table =
      some (.returned (checkWords v ((raw >>> 56) &&& 255) ((raw >>> 48) &&& 255)
        ((raw >>> 32) &&& 65535) (raw.toUInt32 + 0).toUInt64 req) v.table []) := by
  rw [evalModule_eq_indexed]
  kernel_rfl

private theorem unpack_fields (raw : UInt64) :
    let c := CapHandle.unpack raw
    ((raw >>> 56) &&& 255) = c.arena.toUInt64 ∧
    ((raw >>> 48) &&& 255) = c.rights.toUInt64 ∧
    ((raw >>> 32) &&& 65535) = c.gen.toUInt64 ∧
    (raw.toUInt32 + 0).toUInt64 = c.row.toUInt64 := by
  have h8 (x : UInt64) : (x &&& 255) = (x &&& 255).toUInt8.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_and]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))).symm
  refine ⟨h8 _, h8 _, ?_, ?_⟩
  · apply UInt64.toNat_inj.mp
    simp only [CapHandle.unpack, UInt16.toNat_toUInt64, UInt64.toNat_toUInt16, UInt64.toNat_and]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))).symm
  · rw [UInt32.add_zero, UInt32.toUInt64_inj, ← UInt32.toNat_inj]
    simp only [CapHandle.unpack, UInt64.toNat_toUInt32, UInt64.toNat_and]
    change raw.toNat % 2^32 = (raw.toNat &&& (2^32 - 1)) % 2^32
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem live_test (x : UInt32) :
    (x.toUInt64 >>> 31) = 0 ↔ (x &&& liveRowBit) = 0 := by
  rw [← UInt64.toNat_inj, ← UInt32.toNat_inj, UInt64.toNat_shiftRight,
    UInt32.toNat_toUInt64, UInt32.toNat_and, Nat.shiftRight_eq_div_pow]
  change x.toNat / 2^31 = 0 ↔ (x.toNat &&& 2^31) = 0
  have hx := x.toNat_lt
  have low : (x.toNat &&& 2^31) % 2^31 = 0 := by
    rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
  have high : (x.toNat &&& 2^31) / 2^31 = x.toNat / 2^31 := by
    rw [Nat.and_div_two_pow, Nat.div_self (by decide : 0 < 2^31)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 1) (by omega)
  omega

def accessResult : Except CapError UInt32 → UInt64
  | .ok r => r.toUInt64
  | .error _ => refused

private theorem words_eq_spec (v : Views) (b : MembraneBank) (a : SoaSceneArena)
    (enc : Encodes v a b) (req : UInt8) (raw : UInt64) :
    let c := CapHandle.unpack raw
    checkWords v c.arena.toUInt64 c.rights.toUInt64 c.gen.toUInt64 c.row.toUInt64 req.toUInt64 =
      accessResult (validateCapAccess b a req raw) := by
  intro c
  simp only [checkWords, validateCapAccess, ← show c = CapHandle.unpack raw from rfl, bit_and, bit_ne,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    enc.id, enc.revoked, ← UInt8.toUInt64_and, UInt8.toUInt64_inj, UInt64.lt_iff_toNat_lt,
    UInt32.toNat_toUInt64, enc.gens, enc.rows, enc.mids, enc.masks]
  by_cases hr : c.row.toNat < a.gen_u16.size ∧ c.row.toNat < a.flags_dirty_u32.size ∧
      c.row.toNat < a.membrane_u8.size
  · simp only [hr, enc.generation _ hr.1, enc.flag _ hr.2.1, enc.membrane _ hr.2.2,
      UInt8.toNat_toUInt64, UInt16.toUInt64_inj, ne_eq, live_test]
    by_cases hm : a.membrane_u8[c.row.toNat].toNat < b.ancMask.size
    · rw [enc.ancestor _ hm]
      simp only [hm, ↓reduceDIte, and_true, true_and]
      grind only [accessResult]
    · simp only [hm, ↓reduceDIte, and_false, false_and, ↓reduceIte]
      grind only [accessResult]
  · simp only [hr, ↓reduceDIte, and_false, false_and, ↓reduceIte]
    grind only [accessResult]

/-- Includes raw unpack, bounds, rights, liveness, generation and transitive
revocation. The whole evaluation returns with memory unchanged. -/
theorem compiled_validateCap_eq_spec (tick : SinterFunc) (v : Views) (b : MembraneBank)
    (a : SoaSceneArena) (enc : Encodes v a b) (req : UInt8) (raw : UInt64) :
    evalModule 64 (moduleWith tick 0) [raw, req.toUInt64] v.table =
      some (.returned (accessResult (validateCapAccess b a req raw)) v.table []) := by
  obtain ⟨ha, hr, hg, hi⟩ := unpack_fields raw
  rw [eval_validate, ha, hr, hg, hi, words_eq_spec v b a enc]

theorem compiled_revokeMembrane_eq_spec (tick : SinterFunc) (v : Views) (b : MembraneBank)
    (h : v.ctl.readMasked .w64 true 0 0 = b.revokedMask) (m : UInt8) :
    evalModule 12 (moduleWith tick 1) [m.toUInt64] v.table =
      some (.returned (bit (m.toNat < 64))
        { v with ctl := v.ctl.writeMasked .w64 0 0 (b.revoke m).revokedMask }.table []) := by
  let ok := bit (m.toUInt64 < 64)
  let bits := if ok != 0 then (1 : UInt64) <<< (m.toUInt64 &&& 63) else 0
  have run : evalModule 12 (moduleWith tick 1) [m.toUInt64] v.table =
      some (.returned ok { v with ctl := v.ctl.atomicOr64 bits }.table []) := by rw [evalModule_eq_indexed]; kernel_rfl
  have he : (m.toUInt64 < 64) ↔ m.toNat < 64 := by
    rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; rfl
  rw [run]
  by_cases hm : m.toNat < 64
  · have mask : m.toUInt64 &&& 63 = m.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
      exact (Nat.and_two_pow_sub_one_eq_mod m.toNat 6).trans (Nat.mod_eq_of_lt hm)
    simp [bits, ok, bit, he, hm, mask, ArenaView.atomicOr64, h, MembraneBank.revoke]
  · simp [bits, ok, bit, he, hm, ArenaView.atomicOr64, h, MembraneBank.revoke]

/-- The actual store in the tape-writing subroutine, including its byte offset,
is the unsigned maximum. No other word of a command writes y0. -/
theorem compiled_chrome_clamp_non_occludable (tick : SinterFunc) (v : Views)
    (off : UInt64) (y chrome : UInt32) :
    let clamped := (max y chrome).toUInt64
    evalModule 4 (moduleWith tick 2) [off, y.toUInt64, chrome.toUInt64] v.table =
      some (.returned clamped { v with tape := v.tape.writeMasked .w32 off 8 clamped }.table []) ∧
    chrome ≤ max y chrome := by
  let result := if bit (y.toUInt64 < chrome.toUInt64) != 0 then chrome.toUInt64 else y.toUInt64
  have run : evalModule 4 (moduleWith tick 2) [off, y.toUInt64, chrome.toUInt64] v.table =
      some (.returned result { v with tape := v.tape.writeMasked .w32 off 8 result }.table []) := by rw [evalModule_eq_indexed]; kernel_rfl
  have eq : result = (max y chrome).toUInt64 := by
    simp only [result, bit_ne, decide_eq_true_eq, UInt32.toUInt64_lt]
    rw [UInt32.max_def]
    simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le]
    split <;> split <;> first | rfl | (apply congrArg UInt32.toUInt64; apply UInt32.toNat_inj.mp; omega)
  refine ⟨by rw [run, eq], ?_⟩
  rw [UInt32.max_def]
  simp only [UInt32.le_iff_toNat_le]
  split <;> omega

private def invoke (fid : UInt16) (xs : List VReg) : BuildM VReg := do
  let (off, n) ← pushArgs xs
  let dst ← freshReg .i64
  let out ← freshReg .tok
  emit (.call .i64 dst out fid off n (← get).liveTok)
  modify fun s => { s with liveTok := out }
  return dst

/-- As in computeFlexBoxForRow, with the linked-list traversal hoisted out
of the frame loop. A topology edit must also refresh the sibling ordinal. -/
private def layout (idx parent hasParent chrome zero : VReg) : BuildM Unit := do
  let style ← load .w32 true 8 idx
  let w ← aluI .and64 (← aluI .lshr64 style 16) 255
  let h ← aluI .lshr64 style 24
  let pStyle ← load .w32 true 8 (← aluI .shl64 parent 2)
  let basis ← sel hasParent pStyle style
  let pad ← aluI .and64 (← aluI .lshr64 basis 1) 127
  let gap ← aluI .and64 (← aluI .lshr64 pStyle 8) 255
  let col ← aluI .and64 pStyle 1
  let ord ← sel hasParent (← load .w32 true 7 idx) zero
  let step ← alu .mul32 ord (← alu .add32 gap (← sel col h w))
  let pbox ← aluI .shl64 parent 4
  let x ← sel hasParent (← load .w32 true 9 pbox) zero
  let y ← sel hasParent (← load .w32 true 9 pbox 4) chrome
  let box ← aluI .shl64 idx 2
  store .w32 9 box (← alu .add32 (← alu .add32 x pad) (← sel col zero step))
  store .w32 9 box (← alu .add32 (← alu .add32 y pad) (← sel col step zero)) 4
  store .w32 9 box w 8
  store .w32 9 box h 12

private def draw (idx count chrome : VReg) : BuildM Unit := do
  let off ← aluI .shl64 count 5
  let box ← aluI .shl64 idx 2
  let x ← load .w32 true 9 box
  let y ← load .w32 true 9 box 4
  let w ← load .w32 true 9 box 8
  let h ← load .w32 true 9 box 12
  store .w32 5 off (← constI64 DrawCmdKind.roundedRect.toCode.toUInt64)
  store .w32 5 off x 4
  store .w32 5 off (← alu .add32 x w) 12
  store .w32 5 off (← alu .add32 y h) 16
  store .w32 5 off (← alu .or64 (← constI64 0xff300000) (← aluI .and64 idx 0xffff)) 20
  store .w64 5 off (← constI64 2) 24 -- radius = 2, glyphBits = 0
  let _ ← invoke 2 [off, y, chrome]

/-- A vat is a phase, delta and a ring of 25 delegated layout handles in
a 256-byte record. Each phase advances even if its selected write is denied.
The compositor emits a compact damage tape, consuming paint bits. A layout
change propagates through earlier live parents only. Returns command count,
`suspended` after a partial slice, or `refused` for invalid dimensions. -/
def tickFunc : SinterFunc := buildFunc "sinter_vat_tick_and_emit_chrome_cmd" 3 do
  let (_, args) ← beginBlock [.i64, .i64, .i64]
  let vatCount := args[0]!
  let nodes := args[1]!
  let chrome ← aluI .and32 args[2]! 0xffffffff
  let zero ← constI64 0
  let mut fits ← cmp .ule vatCount (← lengthIn 11 8)
  for (view, shift) in [(2,2), (5,5), (6,2), (7,2), (8,2), (9,4), (10,0)] do
    fits ← alu .and64 fits (← cmp .ule nodes (← lengthIn view shift))
  fits ← alu .and64 fits (← cmp .uge (← lengthIn 0 0) (← constI64 32))
  let quota ← load .w32 true 0 zero 12
  let cursor ← load .w64 true 0 zero 16
  let saved ← load .w64 true 0 zero 24
  let total ← alu .add64 vatCount nodes
  let stop ← sel quota (← alu .add64 cursor quota) total
  let vatPart (x : VReg) : BuildM VReg := do sel (← cmp .ult x vatCount) x vatCount
  let firstV ← vatPart cursor
  let lastV ← vatPart stop
  let firstRow ← alu .sub64 cursor firstV
  let rowLimit ← alu .sub64 stop lastV
  let lastRow ← sel (← cmp .ult rowLimit nodes) rowLimit nodes
  let valid ← alu .and64 (← cmp .ule cursor total) (← cmp .ule saved firstRow)
  endBrCond (← alu .and64 valid fits) 1 [firstV] 11 []

  let (_, vs) ← beginBlock [.i64]  -- 1: vat loop
  obs 100
  let v := vs[0]!
  endBrCond (← cmp .ult v lastV) 2 [] 4 [firstRow, saved]

  let _ ← beginBlock []            -- 2: phase and capability
  let base ← aluI .shl64 v 8
  let phase ← alu .add32 (← load .w32 true 11 base) (← load .w32 true 11 base 4)
  store .w32 11 base phase
  let slot ← alu .urem64 phase (← constI64 25)
  let cap ← load .w64 true 11 (← alu .add64 base (← aluI .shl64 slot 3)) 8
  let nextV ← aluI .add64 v 1
  let target ← invoke 0 [cap, ← constI64 rightWriteLayout.toUInt64]
  endBrCond (← cmp .ult target nodes) 3 [] 1 [nextV]

  let _ ← beginBlock []            -- 3: authorized style mutation
  let addr ← aluI .shl64 target 2
  let st ← aluI .and32 (← load .w32 true 8 addr) 0xffffff01
  store .w32 8 addr (← alu .or32 st (← aluI .shl32 (← aluI .and64 phase 7) 1))
  store .w32 2 addr (← aluI .or32 (← load .w32 true 2 addr) dirtyLayoutBit)
  endBr 1 [nextV]

  let (_, rs) ← beginBlock [.i64, .i64] -- 4: topological loop
  obs 101
  let row := rs[0]!
  let count := rs[1]!
  endBrCond (← cmp .ult row lastRow) 5 [] 10 []

  let _ ← beginBlock []            -- 5: propagate this pass's change bit
  let idx ← aluI .shl64 row 2
  let next ← aluI .add64 row 1
  let flags ← load .w32 true 2 idx
  let live ← aluI .lshr64 flags 31
  let rawParent ← load .w32 true 6 idx
  let earlier ← cmp .ult rawParent row
  let parent ← sel earlier rawParent zero
  let inherited ← alu .and64 earlier (← load .w8 true 10 parent)
  let dirty ← alu .and64 live (← alu .or64 flags inherited)
  store .w8 10 row dirty
  endBrCond dirty 6 [] 7 []

  let _ ← beginBlock []            -- 6: recompute only the dirty cone
  obs 102
  layout idx parent earlier chrome zero
  endBr 8 []

  let _ ← beginBlock []            -- 7: paint-only or clean
  let paint ← alu .and64 live (← aluI .lshr64 flags 1)
  endBrCond paint 8 [] 9 [count]

  let _ ← beginBlock []            -- 8: consume damage and append one DrawCmd32
  obs 103
  store .w32 2 idx (← aluI .and32 flags 0xfffffffc)
  draw idx count chrome
  endBr 9 [← aluI .add64 count 1]

  let (_, out) ← beginBlock [.i64] -- 9: next row
  endBr 4 [next, out[0]!]

  let _ ← beginBlock []            -- 10: finish or checkpoint at the loop header
  let more ← cmp .ult stop total
  store .w32 0 zero (← sel more quota zero) 12
  store .w64 0 zero (← sel more stop zero) 16
  store .w64 0 zero (← sel more count zero) 24
  endRet (← sel more (← constI64 suspended) count)
  let _ ← beginBlock []            -- 11: insufficient capacity
  endRet (← constI64 refused)

def vatModule : SinterModule := moduleWith tickFunc 0

set_option maxRecDepth 131072 in
theorem vatModule_wf :
    (checkModuleWf vatModule && checkObserveBounded tickFunc 64) = true := by
  rw [checkModuleWf, ← WfFast.check_eq]
  -- The frame procedure has large blocks but a small graph. Reduce the
  -- equivalent list solver in the kernel and keep sparse native replay.
  delta WfFast.check WfFast.checkSlices Liveness.valid Liveness.inputs
  rw [show Liveness.solveLive = Liveness.solveList from
    funext fun blocks => funext fun fuel => funext fun ins => Liveness.solveLive_eq blocks fuel ins]
  decide +kernel

open Sinter.Ir.Slab in
private def probe (gen : UInt16) (revoked : UInt64) : Views :=
  let blank := ByteArray.mk (Array.replicate 48 0)
  let view (n : UInt64) (bytes : ByteArray) : ArenaView := ⟨0, 31, n, bytes⟩
  { ctl := view 9 ((baWriteU64LE blank 0 revoked).set! 8 3)
    gen := view 4 (baWriteU16LE blank 2 gen)
    flags := view 8 (baWriteU32LE blank 4 liveRowBit)
    mem := view 2 (blank.set! 1 2)
    anc := view 24 (baWriteU64LE blank 16 7) }

/-- #tooth: same live row, same rights, generation 5 is stale against 6. -/
theorem tooth_stale_gen_refused :
    evalModule 64 vatModule [sampleCapLive, 1] (probe 5 0).table =
      some (.returned 1 (probe 5 0).table []) ∧
    evalModule 64 vatModule [sampleCapLive, 1] (probe 6 0).table =
      some (.returned 0xffffffffffffffff (probe 6 0).table []) := by
  unfold vatModule
  constructor <;> rw [eval_validate] <;> kernel_rfl

/-- #tooth: bit 1 is an ancestor of membrane 2, whose own bit is still clear. -/
theorem tooth_revoked_ancestor_refused :
    evalModule 64 vatModule [sampleCapLive, 1] (probe 5 2).table =
      some (.returned 0xffffffffffffffff (probe 5 2).table []) := by
  unfold vatModule
  rw [eval_validate]
  kernel_rfl

end Sinter.Vat.Compiled
