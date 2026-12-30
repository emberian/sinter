/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.RegAlloc

/-! The address pass determines sizes and branch widths. Only the layout
pass constructs the image. Its cursor, instruction alignment and observation
table invariants hold for every successful fold, independently of the choice
of offsets made by the address pass. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Sinter.Cert.NativeLayout
open Sinter.Ir Sinter.Backend

structure Valid (a : Nat) (l : NativeLayout) : Prop where
  size : l.cursor = l.bytes.length
  align : l.cursor % a = 0
  obs : ∀ e ∈ l.obsRev, e.nativeOff.toNat ≤ l.cursor ∧ e.nativeOff.toNat % a = 0

private theorem extend {a : Nat} {l : NativeLayout} (h : Valid a l)
    (b : Encoding) (aligned : b.length % a = 0) : Valid a (l.push b) := by
  refine ⟨?_,?_,?_⟩
  · have eq : (l.push b).bytes = l.bytes ++ b.view := b.writes {bytes := l.text}
    rw [eq,List.length_append,Encoding.view_length]
    exact congrArg (· + b.length) h.size
  · simp only [push,Nat.add_mod l.cursor b.length,h.align,aligned,Nat.zero_add,Nat.zero_mod]
  · intro e he
    obtain ⟨lt,eq⟩ := h.obs e he
    exact ⟨Nat.le_add_right_of_le lt,eq⟩

private theorem fold {α β : Type} {xs : List α} {f : β → α → Option β} {i o : β}
    (P : β → Prop) (ok : xs.foldlM f i = some o) (start : P i)
    (step : ∀ u x v, P u → f u x = some v → P v) : P o := by
  induction xs generalizing i with
  | nil => cases ok; exact start
  | cons x xs ih =>
    obtain ⟨u,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact ih rest (step _ _ _ start h)

private theorem guarded {p : Bool} {u : Unit}
    (ok : (guard (p = true) : Option Unit) = some u) : p = true := by
  cases p <;> simp_all [guard]

private theorem func {fn : SinterFunc} {t : Templates} {l out : NativeLayout}
    {windows : Option (Array (List SinterSlot))}
    (ok : layoutFunc fn t l windows = some out) (h : Valid t.alignment l) :
    Valid t.alignment out := by
  unfold layoutFunc at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,guardedStart,_,_,⟨mid,stop⟩,blocks,_,_,rfl⟩ := ok
  have h0 := guarded guardedStart
  simp only [Bool.and_eq_true,beq_iff_eq] at h0
  refine fold (fun z => Valid t.alignment z.1) blocks (extend h _ h0.1.2) ?_
  rintro ⟨cur,first⟩ bi ⟨last,stop'⟩ hc ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨body,pc⟩,slots,_,_,term,_,_,ht,rfl,_⟩ := ok
  refine extend ?_ term (beq_iff_eq.mp (guarded ht))
  refine fold (fun z => Valid t.alignment z.1) slots hc ?_
  rintro ⟨prev,pos⟩ sl ⟨next,pc'⟩ hv ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,bs,_,_,hb,last⟩ := ok
  have valid := extend hv bs (beq_iff_eq.mp (guarded hb))
  cases sl with
  | observePt id tok =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at last
    obtain ⟨_,range,_,_,rfl,_⟩ := last
    have bound := guarded range
    simp only [Bool.and_eq_true,decide_eq_true_eq] at bound
    refine ⟨valid.size,valid.align,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | later
    · have off : prev.cursor.toUInt32.toNat = prev.cursor := Nat.mod_eq_of_lt bound.2
      simp only [off,push]
      exact ⟨Nat.le_add_right ..,hv.align⟩
    · exact valid.obs _ later
  | _ =>
    simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at last
    rcases last with ⟨rfl,_⟩
    exact valid

theorem x64 {m : SinterModule} {w : X64.X64ModWitness} {l : NativeLayout}
    (h : layoutX64 m w = some l) : Valid 1 l := by
  refine fold (Valid 1) h ⟨rfl,rfl,by simp⟩ ?_
  intro u i v hu ok
  unfold layoutX64Step stepX64With stepX64Cached withReplay at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,run⟩ := ok
  exact func run hu

theorem arm64 {m : SinterModule} {w : Arm64.Arm64ModWitness} {l : NativeLayout}
    (h : layoutArm64 m w = some l) : Valid 4 l := by
  refine fold (Valid 4) h ⟨rfl,rfl,by simp⟩ ?_
  intro u i v hu ok
  unfold layoutArm64Step stepArm64With stepArm64Cached withReplay at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,run⟩ := ok
  exact func run hu

theorem check {a : Nat} {l : NativeLayout} {layout : Option NativeLayout}
    (h : Valid a l) (out : layout = some l) :
    checkLayout layout l.text l.obsRev.reverse.toArray = true := by
  rw [out]
  simp only [checkLayout, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.toList_toArray]
  exact ⟨⟨h.size,trivial⟩,trivial⟩

/-- A repeated private entry consumes no extra image bytes. Reconstructing
    the alias at the final PC must yield the complete earlier body. -/
theorem replay_alias {fn : SinterFunc} {t : Templates} {before after : NativeLayout}
    {windows : Option (Array (List SinterSlot))}
    (alias : t.entry ≠ before.cursor)
    (ok : layoutPrivate fn t before windows = some after) :
    after.bytes = before.bytes ∧ after.cursor = before.cursor ∧ t.entry < before.cursor ∧
      ∃ (body : NativeLayout) (chunks : ByteArray),
        layoutFunc fn t { cursor := t.entry } windows = some body ∧
        after.obsRev = body.obsRev ++ before.obsRev ∧ body.text = chunks ∧
        before.bodies.find? (·.entry == t.entry) = some ⟨t.entry,fn.arity,t.offsets,body.obsRev,chunks⟩ := by
  unfold layoutPrivate at ok
  obtain ⟨part,replayed,h⟩ := Option.bind_eq_some_iff.mp ok
  simp only [beq_eq_false_iff_ne.mpr alias, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,earlier,⟨pc,arity,labels,points,chunks⟩,found,_,sameBody,rfl⟩ := h
  have hit := List.find?_some found
  have range := guarded earlier
  have same := guarded sameBody
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit range same
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,eq⟩ := same
  exact ⟨rfl,rfl,range,part,chunks,replayed,rfl,eq.symm,by rw [hit] at found; exact found⟩

end Sinter.Cert.NativeLayout

namespace Sinter.Backend.X64
open Sinter.Ir Sinter.Cert

theorem emitModuleX64_certified (m : SinterModule) (wf : checkModuleWf m = true)
    {code : ByteArray} {w : X64ModWitness}
    (ok : emitModuleX64OfWf m wf = some (code,w)) :
    checkNativeModuleX64 m code w = true := by
  unfold emitModuleX64OfWf emitOrdinary at ok
  obtain ⟨rows,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨l,hl,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  let fs := witnesses m (plans m) rows
  have size : fs.size = m.funcs.size := by simp [fs,witnesses]
  have alloc : ((List.range m.funcs.size).all fun i =>
      checkAllocNonAliasing m.funcs[i]! fs[i]!.alloc 10 12) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have lt := List.mem_range.mp hi
    have atFn : checkFuncWf m.funcs m.funcs[i] = true :=
      List.all_eq_true.mp (Bool.and_eq_true_iff.mp wf).2 _
        (Array.mem_toList_iff.mpr (Array.getElem_mem lt))
    have eq : fs[i]!.alloc = linearScanAlloc m.funcs[i] 10 12 := by
      rw [getElem!_pos fs i (by omega)]
      simp [fs,witnesses,plans,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,lt]
    rw [eq,getElem!_pos m.funcs i lt]
    exact RegAlloc.linearScanAlloc_nonAliasing _ atFn _ _ _
  have valid := NativeLayout.x64 hl
  have lay : layoutX64 m ⟨fs,l.obsRev.reverse.toArray⟩ = some l := hl
  unfold checkNativeModuleX64
  simp only [wf,Bool.and_eq_true,List.toList_toArray]
  refine ⟨⟨⟨trivial,beq_iff_eq.mpr size⟩,?_⟩,Bool.and_eq_true_iff.mpr ⟨alloc,NativeLayout.check valid lay⟩⟩
  apply List.all_eq_true.mpr
  intro e he
  exact decide_eq_true (Nat.le_trans (valid.obs e (List.mem_reverse.mp he)).1
    (Nat.le_of_eq valid.size))

theorem emitModuleX64_sound {m : SinterModule} {code : ByteArray} {w : X64ModWitness}
    (ok : emitModuleX64 m = some (code,w)) :
    checkNativeModuleX64 m code w = true := by
  unfold emitModuleX64 at ok
  split at ok
  next wf => exact emitModuleX64_certified m ((congrFun checkModuleWf_eq_fast m).trans wf) ok
  · cases ok

end Sinter.Backend.X64

namespace Sinter.Backend.Arm64
open Sinter.Ir Sinter.Cert

theorem emitModuleArm64_certified (m : SinterModule) (wf : checkModuleWf m = true)
    {code : ByteArray} {w : Arm64ModWitness}
    (ok : emitModuleArm64OfWf m wf = some (code,w)) :
    checkNativeModuleArm64 m code w = true := by
  unfold emitModuleArm64OfWf emitOrdinary at ok
  obtain ⟨rows,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨l,hl,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  let fs := witnesses m (plans m) rows
  have size : fs.size = m.funcs.size := by simp [fs,witnesses]
  have alloc : ((List.range m.funcs.size).all fun i =>
      checkAllocNonAliasing m.funcs[i]! fs[i]!.alloc 16 16) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have lt := List.mem_range.mp hi
    have atFn : checkFuncWf m.funcs m.funcs[i] = true :=
      List.all_eq_true.mp (Bool.and_eq_true_iff.mp wf).2 _
        (Array.mem_toList_iff.mpr (Array.getElem_mem lt))
    have eq : fs[i]!.alloc = linearScanAlloc m.funcs[i] 16 16 := by
      rw [getElem!_pos fs i (by omega)]
      simp [fs,witnesses,plans,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,lt]
    rw [eq,getElem!_pos m.funcs i lt]
    exact RegAlloc.linearScanAlloc_nonAliasing _ atFn _ _ _
  have valid := NativeLayout.arm64 hl
  have lay : layoutArm64 m ⟨fs,l.obsRev.reverse.toArray⟩ = some l := hl
  unfold checkNativeModuleArm64
  simp only [wf,Bool.and_eq_true,List.toList_toArray]
  refine ⟨⟨⟨⟨trivial,beq_iff_eq.mpr size⟩,?_⟩,?_⟩,Bool.and_eq_true_iff.mpr ⟨alloc,NativeLayout.check valid lay⟩⟩
  · apply beq_iff_eq.mpr
    change l.bytes.length % 4 = 0
    rw [← valid.size]; exact valid.align
  · apply List.all_eq_true.mpr
    intro e he
    obtain ⟨bound,aligned⟩ := valid.obs e (List.mem_reverse.mp he)
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_trans bound (Nat.le_of_eq valid.size)),
      beq_iff_eq.mpr aligned⟩

theorem emitModuleArm64_sound {m : SinterModule} {code : ByteArray} {w : Arm64ModWitness}
    (ok : emitModuleArm64 m = some (code,w)) :
    checkNativeModuleArm64 m code w = true := by
  unfold emitModuleArm64 at ok
  split at ok
  next wf => exact emitModuleArm64_certified m ((congrFun checkModuleWf_eq_fast m).trans wf) ok
  · cases ok

end Sinter.Backend.Arm64
