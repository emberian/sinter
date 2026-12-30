/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Opt.IfConvert

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Sinter.Opt.AeGraph.IfConvert
open Sinter.Ir Strict

private theorem available {ρ : Base} {t : Table} {r u : Words} {s : SinterSlot}
    {d : VReg} {x y : Expr} (h : Holds ρ t r u) (safe : (Dce.removable s).isSome = true)
    (desc : describe t s = some (.set d x y)) :
    ∃ a b, eval ρ x = .ok a ∧ eval ρ y = .ok b := by
  have lo := fun i => (h i).1
  have hi := fun i => (h i).2
  cases s <;> simp only [Dce.removable, Option.isSome_none, Bool.false_eq_true] at safe <;>
    try contradiction
  all_goals simp only [describe,Option.some.injEq,Action.set.injEq] at desc
  all_goals obtain ⟨rfl,rfl,rfl⟩ := desc
  case const64 => exact ⟨_,_,rfl,rfl⟩
  case mov => exact ⟨_,_,lo _,hi _⟩
  case cmp => exact ⟨_,_,rfl,hi _⟩
  case select =>
    simp only [eval]
    split <;> exact ⟨_,_,lo _,hi _⟩
  case alu op dst i j =>
    have ht : Dce.totalAlu op = true := by split at safe <;> simp_all
    obtain ⟨v,hv⟩ := Dce.alu_total ht (rd r i) (rd r j)
    exact ⟨v,_,by rw [norm_sound _ _ _ _ _ _ (lo i) (lo j), alu,hv],hi _⟩
  case aluImm op dst i k =>
    have ht : Dce.totalAlu op = true := by split at safe <;> simp_all
    obtain ⟨v,hv⟩ := Dce.alu_total ht (rd r i) (signImm k)
    exact ⟨v,_,by rw [norm_sound _ _ _ _ _ (signImm k) (lo i) rfl, alu,hv],hi _⟩

def fetched (f : SinterFunc) : UInt32 → List SinterSlot → Prop
  | _, [] => True
  | pc,s::ss => f.getSlot? pc.toNat = some s ∧ fetched f (pc+1) ss

inductive Steps (m : SinterModule) : ExecState → ExecState → Prop
  | done (s) : Steps m s s
  | step {s t z} : stepState m s = some (.next t) → Steps m t z → Steps m s z

/-- A successful replay, including the speculatively executed arm,
    takes only real, nontrapping steps, leaving memory and frames intact. -/
theorem replayPure_sound {m : SinterModule} {id b : UInt16} {f : SinterFunc}
    {ρ : Base} {t t' : Table} {r u : Words} {pc : UInt32} {ss : List SinterSlot}
    (hm : FuncAt m id f) (hb : b.toNat < f.blocks.size)
    (code : fetched f pc ss) (ok : replayPure r.size ss t = some t')
    (h : Holds ρ t r u) (frames : List CallFrame) (snaps : List ObserveSnap) :
    ∃ r' u', Holds ρ t' r' u' ∧
      Steps m (state id b pc r u frames ρ.mem snaps)
        (state id b (pc + ss.length.toUInt32) r' u' frames ρ.mem snaps) := by
  induction ss generalizing pc r u t with
  | nil =>
    simp only [replayPure,Option.some.injEq] at ok
    subst t'
    exact ⟨r,u,h,by simp [Steps.done]⟩
  | cons s ss ih =>
    rw [replayPure] at ok
    split at ok <;> try contradiction
    rename_i safe
    split at ok <;> try contradiction
    rename_i d x y desc
    split at ok <;> try contradiction
    rename_i bound
    obtain ⟨a,z,hx,hy⟩ := available h safe desc
    have ht := holds_put _ _ _ _ _ _ _ _ _ (touchHi s) h bound hx hy (keep_hi desc)
    obtain ⟨fetch,rest⟩ := code
    obtain ⟨p,q,done,run⟩ := ih rest (by rw [wr_size]; exact ok) ht
    refine ⟨p,q,done,?_⟩
    have step := step_sound (frs := frames) (b := b) hm snaps h hb fetch desc
    simp only [perform,hx,hy] at step
    rw [List.length_cons,Nat.add_comm ss.length,Nat.toUInt32,UInt32.ofNat_add,← UInt32.add_assoc]
    exact .step step run

private theorem agrees_sound {ρ : Base} {c : VReg} {takeTrue : Bool} {x y : Expr}
    (cond : (rd ρ.lo c != 0) = takeTrue) (ok : agrees c takeTrue x y = true) :
    eval ρ x = eval ρ y := by
  unfold agrees at ok
  rcases Bool.or_eq_true_iff.mp ok with eq|sel
  · exact congrArg _ (of_decide_eq_true eq)
  split at sel <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at sel
  obtain ⟨rfl,rfl⟩ := sel
  simp only [eval,val,Bool.false_eq_true,↓reduceIte,cond]
  split <;> rfl

def values (ρ : Base) (t : Table) (xs : List VReg) :=
  xs.map fun x => (eval ρ (t.lo x),eval ρ (t.hi x))

private theorem sameValues {ρ : Base} {c : VReg} {takeTrue : Bool} {s t : Table}
    (cond : (rd ρ.lo c != 0) = takeTrue) (xs ys : List VReg)
    (len : xs.length = ys.length)
    (ok : ∀ p ∈ xs.zip ys, agrees c takeTrue (s.lo p.1) (t.lo p.2) = true ∧
      agrees c takeTrue (s.hi p.1) (t.hi p.2) = true) :
    values ρ s xs = values ρ t ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [values]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.zip_cons_cons,List.mem_cons,forall_eq_or_imp] at ok
      have rest := ih ys (by simpa using len) ok.2
      unfold values at rest ⊢
      simp only [List.map_cons,agrees_sound cond ok.1.1,agrees_sound cond ok.1.2,rest]

/-- The same successor receives the same vector of arguments on both
    paths. No scalar-high, in-bounds-index or no-overflow hypothesis. -/
theorem checkMerge_sound {n : Nat} {c : VReg} {yes no : Arm} {code : List SinterSlot}
    {args : List VReg} (ok : checkMerge n c yes no code args = true) (ρ : Base) :
    let a := if rd ρ.lo c != 0 then yes else no
    yes.target = no.target ∧ ∃ s t,
      replayPure n a.body a.start = some s ∧ replayPure n code (empty false) = some t ∧
      values ρ s a.results = values ρ t args := by
  simp only [checkMerge,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1,?_⟩
  have h := ok.2
  split at h <;> try contradiction
  rename_i t ht
  have arm (takeTrue : Bool) (a : Arm) (cond : (rd ρ.lo c != 0) = takeTrue)
      (h : checkArm n c takeTrue a t args = true) :
      ∃ s u, replayPure n a.body a.start = some s ∧ replayPure n code (empty false) = some u ∧
        values ρ s a.results = values ρ u args := by
    unfold checkArm at h
    split at h <;> try contradiction
    rename_i s hs
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
    exact ⟨s,t,hs,ht,sameValues cond _ _ h.1 h.2⟩
  cases hc : (rd ρ.lo c != 0)
  · exact arm false no hc (Bool.and_eq_true_iff.mp h).2
  · exact arm true yes hc (Bool.and_eq_true_iff.mp h).1

/-- Read both words of the actual values transferred to a successor. -/
def transfer (r u : Words) (args : List VReg) :=
  args.map fun i => (rd r i,rd u i)

private theorem read_values {ρ : Base} {t : Table} {r u : Words}
    (h : Holds ρ t r u) (args : List VReg) :
    transfer r u args = (values ρ t args).map fun xy => (val xy.1,val xy.2) := by
  simp only [transfer,values,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,(h i).1,(h i).2,val]

/-- Local forward simulation from the arm entry, after parallel binding,
    to the inputs of the common successor. Use the final register-space
    bound for both snippets (unused registers can contain arbitrary data).
    The condition is read from the pre-branch environment. -/
theorem checkMerge_steps {ρ : Base} {c : VReg} {yes no : Arm} {code : List SinterSlot}
    {args : List VReg} {src dst : SinterModule} {id b b' : UInt16} {f g : SinterFunc}
    {p p' : UInt32} {r u : Words} {a : Arm}
    (ok : checkMerge ρ.lo.size c yes no code args = true)
    (branch : a = if rd ρ.lo c != 0 then yes else no)
    (hs : FuncAt src id f) (hd : FuncAt dst id g)
    (bs : b.toNat < f.blocks.size) (bd : b'.toNat < g.blocks.size)
    (cs : fetched f p a.body) (cd : fetched g p' code)
    (size : r.size = ρ.lo.size) (entry : Holds ρ a.start r u)
    (fr : List CallFrame) (sn : List ObserveSnap) :
    yes.target = no.target ∧ ∃ v w x y,
      Steps src (state id b p r u fr ρ.mem sn)
        (state id b (p+a.body.length.toUInt32) v w fr ρ.mem sn) ∧
      Steps dst (state id b' p' ρ.lo ρ.hi fr ρ.mem sn)
        (state id b' (p'+code.length.toUInt32) x y fr ρ.mem sn) ∧
      transfer v w a.results = transfer x y args := by
  have hm := checkMerge_sound ok ρ
  dsimp only at hm
  rw [← branch] at hm
  obtain ⟨j,s,t,ss,tt,eq⟩ := hm
  obtain ⟨v,w,hv,vs⟩ := replayPure_sound hs bs cs (by rw [size]; exact ss) entry fr sn (t' := s)
  have start : Holds ρ (empty false) ρ.lo ρ.hi := fun _ => ⟨rfl,rfl⟩
  obtain ⟨x,y,hx,xs⟩ := replayPure_sound hd bd cd tt start fr sn
  exact ⟨j,v,w,x,y,vs,xs,by rw [read_values hv, read_values hx,eq]⟩

private def arithmetic (op : AluOp) : SinterFunc :=
  SinterFunc.ofSlots "arithmetic" 2 .i64
    #[.i64,.i64,.tok,.i64,.tok,.i64,.tok,.i64,.tok,.i64]
    #[⟨0,2,0,2,2⟩,⟨2,4,0,0,4⟩,⟨4,6,0,0,6⟩,⟨6,7,4,1,8⟩]
    #[.cmp .ult false 3 0 1,.brCond 3 1 0 0 2 0 0 2,
      .aluImm .add64 5 0 1,.br 3 2 1 4,
      .alu op 7 1 0,.br 3 3 1 6,.ret .i64 9 8] #[0,1,5,7,9]

/-- Two join arguments, one parameter renamed on entry to the true arm. -/
private def triangle : SinterFunc :=
  SinterFunc.ofSlots "triangle" 2 .i64
    #[.i64,.i64,.tok,.tok,.i64,.i64,.tok,.i64,.i64,.i64]
    #[⟨0,1,0,2,2⟩,⟨1,3,2,1,3⟩,⟨3,5,5,2,6⟩]
    #[.brCond 0 1 1 1 2 0 2 2,.aluImm .shl64 5 4 3,.br 2 3 2 3,
      .alu .add64 9 7 8,.ret .i64 9 6] #[0,1,4,5,0,7,8]

private def run (f : SinterFunc) (x y : UInt64) : Option UInt64 :=
  match evalModule 16 { funcs := #[f], entryFunc := 0 } [x,y] #[] with
  | some (.returned v _ []) => some v
  | _ => none

private def runPair (f : SinterFunc) (x y expected : UInt64) : Prop :=
  run f x y = some expected ∧ run (convert #[f] f) x y = some expected

set_option maxRecDepth 65536 in
example :
    (convert #[] (arithmetic .sub64)).getSlot? 3 = some (.select .i64 10 3 5 7) ∧
    (convert #[] triangle).getSlot? 2 = some (.select .i64 11 0 0 1) ∧
    (convert #[] (arithmetic .udiv64)).blocks.size = 4 ∧
    (convert #[] (arithmetic .srem64)).blocks.size = 4 := by decide +kernel

set_option maxRecDepth 65536 in
example :
    runPair (arithmetic .sub64) 3 9 4 ∧ runPair (arithmetic .sub64) 9 9 0 ∧
    runPair (arithmetic .udiv64) 0 8 1 ∧
    runPair triangle 0 2 2 ∧ runPair triangle 4 2 20 := by
  unfold runPair
  decide +kernel

end Sinter.Opt.AeGraph.IfConvert

namespace Sinter.Opt.AeGraph
open Sinter.Ir

/-- Both the offset and the shift count live in an earlier block. -/
private def inherited : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "inherited" 1 .i64
    #[.i64,.tok,.i64,.i64,.tok,.i64,.i64]
    #[⟨0,3,0,1,1⟩,⟨3,6,0,0,4⟩]
    #[.const64 .i64 2 17, .alu .add64 3 0 2, .br 1 0 0 1,
      .sliceLoad .w8 true 5 0 3 4 3, .alu .ashr64 6 5 2, .ret .i64 6 4] #[0]] }

set_option maxRecDepth 65536 in
example :
    let (m,t) := optimizeAeGraph inherited
    m.funcs[0]!.getSlot? 3 = some (.sliceLoad .w8 true 5 0 0 4 20) ∧
    m.funcs[0]!.getSlot? 4 = some (.aluImm .ashr64 6 5 17) ∧
    checkAeRewriteStrict inherited m t = true := by decide +kernel

end Sinter.Opt.AeGraph
