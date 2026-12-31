/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative
import Sinter.Perceus.TaggedWord

/-! Byte and SSA witnesses for register entry, branch fusion and scalar lowering. -/
set_option autoImplicit false
namespace Sinter.Cert.CodegenChecks
open Sinter.Ir Sinter.Backend Sinter.Perceus Sinter.Perceus.LowerM

private def bank (n : UInt8) (rs : Array RegLoc) : AllocPlan :=
  { numPhysUsed := n, numSpills := 0, locs := rs, liveAtObs := [] }

/-- #tooth. High water marks alone do not justify saving unused registers.
    A register already in place needs neither a frame nor a move. -/
theorem tooth_identity :
    let x := bank 9 #[.physGpr 4, .erased, .physGpr 5]
    let a := bank 16 #[.physGpr 0, .erased, .physGpr 1]
    (X64.emitPrologue sampleFinalizeFunc x).view = [] ∧
    (Arm64.emitPrologue sampleFinalizeFunc a).view = [] ∧
    Arm64.entryValid a [0] = true ∧
    Arm64.entryValid a [0,0] = false ∧
    savedGprs (bank 4 #[.physGpr 2]) [0,1,2,3] = [2] := by decide +kernel

private def rotate : SinterFunc :=
  SinterFunc.ofSlots "rotate" 4 .i64 #[.i64,.i64,.i64,.i64,.tok]
    #[{ startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 4, tokParam := 4 }]
    #[.ret .i64 0 4] #[0,1,2,3]

/-- The short IMUL sign-extends its last byte. Check both boundaries,
    high registers in both REX fields, and a high product whose destination
    reuses a dying input. -/
theorem product_templates :
    let x := bank 8 #[.physGpr 6,.physGpr 7,.erased,.physGpr 6]
    let a := bank 2 #[.physGpr 0,.physGpr 1,.erased,.physGpr 0]
    let mul := fun n => (X64.bodyTemplate true #[] rotate x #[] {} 0
      (.aluImm .mul64 1 0 n)).map Encoding.view
    let hi := SinterSlot.wide .umulWide64 2 3 0 1 noReg
    mul 127 = some [0x4d,0x6b,0xc8,127] ∧
    mul 128 = some [0x4d,0x69,0xc8,128,0,0,0] ∧
    mul 0xffffff80 = some [0x4d,0x6b,0xc8,128] ∧
    mul 0xffffff7f = some [0x4d,0x69,0xc8,127,255,255,255] ∧
    (X64.bodyTemplate true #[] rotate x #[] {} 0 hi).map Encoding.view =
      some ((X64.encMov64rr X64.rax X64.r8).view ++ [0x49,0xf7,0xe1] ++
        (X64.encMov64rr X64.r8 X64.rdx).view) ∧
    (Arm64.bodyTemplate true #[] rotate a #[] {} 0 hi).map Encoding.view =
      some [0x21,0x7c,0xc2,0x9b] := by decide +kernel

/-- The RSI/R8 and X1/X2 cycles require one register temporary each. -/
theorem register_cycles :
    let x := bank 7 #[.physGpr 6,.erased,.erased,.physGpr 4,.erased]
    let a := bank 2 #[.physGpr 1,.physGpr 0,.erased,.erased,.erased]
    (X64.incoming rotate x).view =
      (X64.encMov64rr X64.rax X64.rsi ++ X64.encMov64rr X64.rsi X64.r8 ++
        X64.encMov64rr X64.r8 X64.rax).view ∧
    (Arm64.incoming rotate a).view =
      (Arm64.encMov64 13 1 ++ Arm64.encMov64 1 2 ++ Arm64.encMov64 2 13).view ∧
    Arm64.entryValid a [0,1,2,3] = true := by decide +kernel

private def branch (second : Bool) : SinterFunc :=
  SinterFunc.ofSlots "guard" 1 .i64 #[.i64,.tok,.i64,.i64,.tok,.tok]
    #[{ startOp := 0, endOp := 3, paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 3, endOp := 4, paramsOff := 1, paramsCnt := 0, tokParam := 4 },
      { startOp := 4, endOp := 5, paramsOff := 1, paramsCnt := 0, tokParam := 5 }]
    #[.const64 .i64 2 1, .cmp .eq false 3 0 2, .brCond 3 1 1 0 2 1 0 1,
      .ret .i64 0 4, .ret .i64 (if second then 3 else 0) 5] #[0]

set_option maxRecDepth 32768 in
/-- #tooth. Keep the Boolean if it escapes to a successor. With one use
    check both complete images and the inverted fallthrough condition. -/
theorem tooth_branch :
    let f := branch false
    let m : SinterModule := { funcs := #[f], entryFunc := 0 }
    let info := branchInfo f false
    let t := SinterSlot.brCond 3 1 1 0 2 1 0 1
    info.atReg 3 = .flags .eq (some 1) ∧ info.atReg 2 = .omit ∧
    (branchInfo (branch true) false).atReg 3 = .immediate 1 ∧
    (X64.branchBytes f default info 0 #[0,2,8] 0 true false t).1.view = [0x75,6] ∧
    (Arm64.emitTermSlot? f default #[] #[0,4,8] 0 t 0 info).map Encoding.view = some [0x41,0,0,0x54] ∧
    (match X64.emitModuleX64 m, Arm64.emitModuleArm64 m with
     | some (x,wx), some (a,wa) => checkNativeModuleX64 m x wx && checkNativeModuleArm64 m a wa
     | _,_ => false) = true := by decide +kernel

private def resetReads (body : AnfExp) :=
  let init : LowerSt := {
    regs := #[.i64,.tok], blocks := #[default],
    bindings := {regs := {cells := #[0]}}, liveTok := 1, layout := (FieldLayout.reads [2,3]).index }
  let e := AnfExp.reset 4 0 3 [1,2,3] body
  ((lowerExpInBlock false e).run init).2.slots.toList.filterMap fun
    | .sliceLoad _ _ _ _ _ _ off => some off
    | _ => none

/-- #tooth. A dropped reference stays live. The unused middle scalar
    must not be loaded or shift the address of the last field. -/
theorem tooth_field_reads :
    resetReads (.drop 1 (.ret (.var 3))) = [8,24] ∧
    resetReads (.ret (.var 3)) = [24] ∧
    resetReads (.ret (.scalar 0)) = [] := by decide +kernel

private def reduce (op : AnfPrimOp) (d : UInt64) :=
  let init : LowerSt := { regs := #[.i64], bindings := {regs := {cells := #[0]}}, layout := (FieldLayout.words [0,1]).index }
  ((lowerRhs false (.prim op (.var 0) (.scalar d)) 1).run init).2.slots.toList

/-- #tooth. Sign extension prevents encoding a 32-bit low mask as -1.
    Three takes the reciprocal path. A variable divisor still needs
    both the safe operand and the result selection for zero. -/
theorem tooth_power_two :
    reduce .div 2 = [.aluImm .lshr64 1 0 1] ∧
    reduce .mod 2 = [.aluImm .and64 1 0 1] ∧
    reduce .mod 4294967296 = [.const64 .i64 1 4294967295, .alu .and64 2 0 1] ∧
    ((reduce .div 3).any fun | .wide .umulWide64 .. => true | _ => false) = true ∧
    ((reduce .div 3).any fun | .alu .udiv64 .. | .select .. => true | _ => false) = false ∧
    (let init : LowerSt := {regs := #[.i64,.i64], bindings := {regs := {cells := #[0,1]}}, layout := (FieldLayout.words [0,1,2]).index}
     let ops := ((lowerRhs false (.prim .div (.var 0) (.var 1)) 2).run init).2.slots.toList
     ops.countP (fun | .select .. => true | _ => false) = 2 ∧
     ops.any (fun | .alu .udiv64 .. => true | _ => false) = true) := by decide +kernel

private def guardFunc (backEdge : Bool) :=
  SinterFunc.ofSlots "guard_return" 1 .i64
    #[.i64,.tok,.i64,.tok,.i64,.tok,.i64]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 2, endOp := 4, paramsOff := 1, paramsCnt := 0, tokParam := 3 },
      { startOp := 4, endOp := 6, paramsOff := 1, paramsCnt := 0, tokParam := 5 }]
    #[.aluImm .and64 2 0 1, .brCond 2 1 1 0 2 1 0 1, .const64 .i64 4 1, .ret .i64 4 3,
      .aluImm .add64 6 0 3, if backEdge then .br 1 1 0 5 else .ret .i64 6 5] #[0]

/-- #tooth. A framed predecessor must never enter the unframed return.
    The ordinary slow successor saves only the one nonvolatile register. -/
theorem tooth_delayed_frame :
    let f := guardFunc false
    let x := bank 5 #[.physGpr 4,.erased,.physGpr 0,.erased,.physGpr 0,.erased,.physGpr 0]
    let a := bank 13 #[.physGpr 0,.erased,.physGpr 12,.erased,.physGpr 12,.erased,.physGpr 12]
    checkModuleWf {funcs := #[f], entryFunc := 0} = true ∧
    (X64.flow f x true).delayed = some 6 ∧ (Arm64.flow f a true).delayed = some 6 ∧
    (X64.heapPrologue f x).view = (X64.heapEntry 1).view ∧ (Arm64.heapPrologue f a).view = Arm64.heapEntry.view ∧
    (X64.emitPrologue f x).view = [0x53] ∧ Arm64.frameRegs f a true = [20] ∧
    (branchInfo (guardFunc true) true).delayed = none := by decide +kernel

/-- #tooth. A seventh argument is still above the return address and saved
    RBX, even though this non-spilling leaf has no RBP frame. -/
theorem tooth_stack_argument :
    let f := SinterFunc.ofSlots "last_arg" 7 .i64
      #[.i64,.i64,.i64,.i64,.i64,.i64,.i64,.tok]
      #[{startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 7, tokParam := 7}]
      #[.ret .i64 6 7] #[0,1,2,3,4,5,6]
    let x := bank 1 #[.erased,.erased,.erased,.erased,.erased,.erased,.physGpr 0,.erased]
    (X64.emitPrologue f x).view = (X64.encPush X64.rbx ++ X64.encLoad64Disp X64.rbx X64.rsp 24).view ∧
    (X64.emitTermSlot? f x #[] #[] 0 false false (.ret .i64 6 7)).map Encoding.view =
      some ((X64.encMov64rr X64.rax X64.rbx).view ++ [0x5B,0xC3]) := by decide +kernel

private def relocated (r : Reloc) (dest : Nat) :=
  let b := (Encoding.fix (.func 0) r).write (CodeBuf.empty 4)
  (b.resolve #[dest] #[]).map (·.bytes.data.toList)

/-- rel32 is relative to the end of the field. A64 immediates are in
words relative to the instruction and must preserve the other bits. -/
theorem fixup_fields :
    relocated .rel32 0 = some [0xfc, 0xff, 0xff, 0xff] ∧
    relocated .rel32 2147483651 = some [0xff, 0xff, 0xff, 0x7f] ∧
    relocated (.imm26 0x94000000) 134217724 = some [0xff, 0xff, 0xff, 0x95] ∧
    relocated (.imm19 0xb5000003) 8 = some [0x43, 0, 0, 0xb5] ∧
    relocated (.imm19 0x54000001) 1048572 = some [0xe1, 0xff, 0x7f, 0x54] := by
  decide +kernel

/-- Refuse an absent block, a truncated word, unaligned targets, and the
first positive displacement beyond each architectural limit. -/
theorem tooth_fixup_bounds :
    let b := (Encoding.fix (.block 0 1) .rel32).write (CodeBuf.empty 4)
    (b.resolve #[] #[#[0]]).isNone &&
    (({b with bytes := ByteArray.empty} : CodeBuf).resolve #[] #[#[0,0]]).isNone &&
    (relocated .rel32 2147483652).isNone &&
    (relocated (.imm26 0x14000000) 134217728).isNone &&
    (relocated (.imm19 0x54000000) 1048576).isNone &&
    (relocated (.imm19 0xb4000000) 6).isNone &&
    (relocated (.imm26 0x94000000) 2).isNone := by decide +kernel

/-- The shortest backward jump includes its own two bytes. A forward
edge in the same tiny function still reserves the full near field. -/
theorem branch_widths :
    let m : SinterModule := { funcs := #[branch false], entryFunc := 0 }
    let b := SinterSlot.br 0 0 0 0
    let short := fun pc => (X64.branchBytes (branch false) default {} 2 #[0] pc true false b).2.1
    short 126 && !short 127 &&
      (X64.emitModuleX64 m).any fun (_,w) => w.funcs[0]!.shortFlags[0]? == some (false,false) := by
  decide +kernel

/-- Subtraction wraps for a key below the first constructor. The same unsigned
    comparison rejects it and keys above the end of the table. -/
theorem biased_table_select (x : UInt64) (lo width : Nat) (arms : List (Nat × UInt16))
    (d : UInt16) (hl : lo < 131072) (hw : width < 65536) :
    tableTarget (tableWords lo width arms d) d (x - lo.toUInt64) =
      if lo ≤ x.toNat ∧ x.toNat < lo + width then (arms.lookup x.toNat).getD d else d := by
  rw [tableWords_select, UInt64.toNat_sub,
    show lo.toUInt64.toNat = lo from UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  have hx := x.toNat_lt
  split
  · split
    · congr 2
      omega
    · omega
  · split <;> first | rfl | omega

private theorem delta_at {ts : List UInt16} {ds : List Int} {f : UInt16 → Option Int}
    (h : ts.mapM f = some ds) {i : Nat} {t : UInt16} (hit : ts[i]? = some t) :
    ∃ d, ds[i]? = some d ∧ f t = some d := by
  induction ts generalizing ds i with
  | nil => simp at hit
  | cons a ts ih =>
    cases ha : f a <;> cases ht : ts.mapM f <;> simp [List.mapM_cons, ha, ht] at h
    subst ds
    cases i with
    | zero => simp at hit; subst t; exact ⟨_, rfl, ha⟩
    | succ i => exact ih ht hit

/-- Every in-range lookup in the two emitters recovers the exact certified
    block offset after adding the signed displacement to the table PC. -/
theorem tableDeltas_sound {fn : SinterFunc} {offs : Array Nat} {pc : Nat} {off n : UInt16}
    {ts : List UInt16} {ds : List Int} {i : Nat} {t : UInt16}
    (hw : fn.getTable off n = some ts) (he : tableDeltas fn offs pc off n = some ds)
    (hit : ts[i]? = some t) :
    ∃ d dest, ds[i]? = some d ∧ offs[t.toNat]? = some dest ∧
      -2147483648 ≤ d ∧ d < 2147483648 ∧ (pc : Int) + d = dest := by
  simp only [tableDeltas, hw, Option.bind_eq_bind, Option.bind_some] at he
  obtain ⟨d,hd,ok⟩ := delta_at he hit
  cases hx : offs[t.toNat]? with
  | none => simp [hx] at ok
  | some dest =>
    exact ⟨d,dest,hd,rfl,relative32_sound (by simpa [hx] using ok)⟩

/-- #tooth. Negative offsets fit, but neither signed overflow nor a missing
    block offset may be truncated into an entry. -/
theorem tooth_table_displacement :
    tableDeltas (tableExample 1 2 1) #[0,16,24] 48 1 1 = some [-32] ∧
    tableDeltas (tableExample 1 2 1) #[0] 48 1 1 = none ∧
    relative32 0 2147483648 = none ∧ relative32 2147483649 0 = none ∧
    tableTarget (tableWords 3 4 [(3,7),(6,8)] 9) 9 (2 - 3) = 9 := by decide +kernel

end Sinter.Cert.CodegenChecks
