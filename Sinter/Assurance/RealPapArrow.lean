/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.RealPap
import Sinter.Assurance.RealPapInstall
import Sinter.Perceus.TaggedWord

/-! Open-world meaning of two distinct targets of the generated dispatcher.
The saved scalar is returned by the first worker. The second transports the
new argument unchanged, including an owned callback. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
namespace Sinter.Assurance.RealPap
open Sinter.Perceus hiding ValRel
open Sinter.Ir Sinter.Cert.LogicalRelation Sinter.Cert.CompositionalLink

def lang : Language :=
  {ctors := fun _ _ => none, captures := fun _ => [.tagged63],
   pureCode := source.funcs, machine := closedEnv code, applySlot := 107}

/-- A client may add arbitrary further declarations and handlers.
Only the selected worker and its capture type are looked up in the
pure tables. The generated code keeps its slot numbers. -/
structure InstalledAt (C : Language) (second : Bool) : Prop where
  machine : OpenArrow.Extends code C.machine
  slot : C.applySlot = 107
  worker : C.pureCode[index second]? = some source.funcs[index second]!
  captures : C.captures (index second) = [.tagged63]

theorem installed (second : Bool) : InstalledAt lang second :=
  ⟨.refl _,rfl,by cases second <;> rfl,rfl⟩

def pap (second : Bool) (cap : UInt64) := PureVal.pap (index second) 2 [.scalar cap]

variable {C : Language} {second : Bool} {cap w x : UInt64} {slot k : Nat} {W : World} {F : Frame}
  {t : Ty} {q : PureVal}

theorem tagged (small : cap.toNat < 2^63) :
    ValRel C k .tagged63 (.scalar cap) (tagScalar cap) W := by
  rw [ValRel]
  exact fun _ _ => ⟨⟨_,rfl,small,rfl⟩,fun _ _ => ⟨⟨_,rfl,small,rfl⟩,trivial⟩⟩

theorem freeTagged (ok : HeapOK W) (x : UInt64) : ticket .tagged63 (tagScalar x) W = empty := by
  have outside : ¬ W.Local (tagScalar x) := by
    rintro ⟨b,atB,_⟩
    have align := (ok.bounds _ _ atB).2.1
    rw [tagged_nat] at align
    omega
  simp [ticket,outside]

theorem free (ok : HeapOK W) (loc : W.At w (block second cap slot)) (a : Ty) :
    ticket a w W = empty := by
  have outside : ¬ W.Local w := by
    rintro ⟨b,atB,sl⟩
    have := ok.unique _ _ _ loc atB
    subst b
    contradiction
  simp [ticket,outside]

private theorem layer {R : Rel} (ins : InstalledAt C second) (loc : W.At w (block second cap slot))
    (cell : R .tagged63 (.scalar cap) (tagScalar cap) W) (t : Ty) :
    Layer C R (.arrow t t) (pap second cap) w W := by
  refine ⟨index second,2,[.scalar cap],block second cap slot,[tagScalar cap],
    code.funcs[107]!,source.funcs[index second]!,rfl,by simp,by decide,?_,loc,rfl,rfl,rfl,
    by rw [ins.captures]; exact .cons cell .nil, by rw [ins.captures]; rfl,?_,?_,ins.worker,?_⟩
  · cases second <;> decide
  · rw [ins.slot]
    apply ins.machine.lookup
    witness_refl
  · witness_refl
  · cases second <;> rfl

private theorem balance (loc : W.At w (block second cap slot))
    (small : cap.toNat < 2^63) (scalar : second = false → t = .tagged63)
    (args : Enter (ValRel C k) [(.arrow t t,.owned),(t,.owned)]
      [pap second cap,q] [w,x] F W) :
    plus F.kept (ticket t (if second then x else tagScalar cap) W) = W.owners ∧
    ValRel C k t (if second then q else .scalar cap)
      (if second then x else tagScalar cap) W := by
  have actual : ValRel C k t q x W := by
    cases args.argsRel with
    | cons _ tail => cases tail with | cons h _ => exact h
  have paid : plus F.kept (ticket t x W) = W.owners := by
    have h := args.transfer
    simp only [charge,List.zip_cons_cons,List.zip_nil_left,List.foldr_cons,List.foldr_nil,
      free args.heap loc,↓reduceIte] at h
    funext z
    simpa [plus,empty] using congrFun h z
  cases second with
  | true => exact ⟨paid,actual⟩
  | false =>
    obtain rfl := scalar rfl
    rw [ValRel] at actual
    obtain ⟨v,_,_,rfl⟩ := (actual W (future_refl _)).1
    refine ⟨?_,tagged small⟩
    simpa only [Bool.false_eq_true,↓reduceIte,freeTagged args.heap] using paid

private theorem behavior (ins : InstalledAt C second) (loc : W.At w (block second cap slot))
    (small : cap.toNat < 2^63) (scalar : second = false → t = .tagged63) (j : Nat) :
    Apply C j (ValRel C j) (.arrow t t) (pap second cap) w W := by
  intro arg y F args
  obtain ⟨snaps,original⟩ := trace args.heap args.frame loc y
  have full := ins.machine.trace original
  obtain ⟨paid,val⟩ := balance loc small scalar args
  let st := entry W w y
  have views : st.arenas = W.views := by witness_refl
  have startAt : start C.machine C.applySlot [w,y] #[] W.views = some st := by
    rw [ins.slot]
    exact ins.machine.start (init ..)
  have done (n m : Nat)
      (run : Trace C.machine F m st W W
        (some (.returned (if second then y else tagScalar cap) W.views snaps))) :
      ExpRel C j t F W m (evalPureApply (n+2) C.pureCode (pap second cap) [arg])
        (start C.machine C.applySlot [w,y] #[] W.views) := by
    have pureCall : evalPureApply (n+2) C.pureCode (pap second cap) [arg] =
        some (if second then arg else .scalar cap) := by
      rw [pap,evalPureApply,ins.worker]
      cases second <;> rfl
    rw [pureCall]
    exact ⟨st,W,_,startAt,run,rfl,paid,return_tt val run.path⟩
  have timeout {V m} (run : Trace C.machine F m st W V none) (n : Nat) (lt : n < 2) :
      ExpRel C j t F W m (evalPureApply n C.pureCode (pap second cap) [arg])
        (start C.machine C.applySlot [w,y] #[] W.views) := by
    refine ⟨st,V,none,startAt,run,?_⟩
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · trivial
    · rw [pap,evalPureApply,ins.worker]
      cases second <;> trivial
  constructor
  · intro fuel _
    rcases PapTrace.resize full fuel with ⟨_,short⟩ | complete
    · exact ⟨0,timeout short 0 (by decide)⟩
    · exact ⟨2,done 0 _ complete⟩
  · intro n _
    match n with
    | 0 => exact ⟨0,timeout (.timeout views args.heap args.frame) 0 (by decide)⟩
    | 1 => exact ⟨0,timeout (.timeout views args.heap args.frame) 1 (by decide)⟩
    | n+2 => exact ⟨44,done n 44 full⟩

/-- The second projection transfers the same word and its ticket at any
semantic type. The first projection drops only an immediate argument. -/
theorem installedArrow (ins : InstalledAt C second) (loc : W.At w (block second cap slot))
    (small : cap.toNat < 2^63) (scalar : second = false → t = .tagged63) (k : Nat) :
    ValRel C k (.arrow t t) (pap second cap) w W := by
  rw [ValRel]
  intro U future
  have atU := future.grows _ _ loc
  exact ⟨layer ins atU trivial _,fun j _ => ⟨layer ins atU (tagged small) _,behavior ins atU small scalar j⟩⟩

theorem arrow (loc : W.At w (block second cap slot))
    (small : cap.toNat < 2^63) (scalar : second = false → t = .tagged63) (k : Nat) :
    ValRel lang k (.arrow t t) (pap second cap) w W :=
  installedArrow (installed second) loc small scalar k

theorem related (loc : W.At w (block second cap slot))
    (small : cap.toNat < 2^63) (k : Nat) :
    ValRel lang k (.arrow .tagged63 .tagged63) (pap second cap) w W :=
  arrow loc small (fun _ => rfl) k

end Sinter.Assurance.RealPap
