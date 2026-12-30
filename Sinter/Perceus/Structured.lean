-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.RepIso

set_option autoImplicit false
namespace Sinter.Perceus.Structured
open Sinter.Core CallArity
variable {Γ : FactCtx}

/-! Case of join. Use the arm binders themselves as the unpacked formals. -/
def productJoin (Γ : FactCtx) (j x : Nat) (t : UInt16) (ps : Vars) (b e : AnfExp)
    (as : List AnfAlt) (fb : Option AnfExp) :
    Option (Pass.Edit Γ (.jp j [x] (.cases x (.mk t false ps b :: as) fb) e)) := do
  let arm ← RepIso.isolate [x] b
  let r := RepIso.ctor t ps.length
  r.specialize j x ps _ arm.body e rfl (by
    intro ds ρ ls rs a n
    obtain ⟨vs,hl⟩ := a
    have ht : (ρ.bind x (.ctor t vs)).lookup? x = some (.ctor t vs) := by simp [lookup]
    simp only [r,RepIso.ctor,eCases,ht,Option.elim,branches,findMatchingPureAlt,hl,
      beq_self_eq_true,Bool.and_self,ite_true]
    exact (arm.ok _ _ _ _ _ (RepIso.agreeFields hl.symm ρ _) n).left)
    (RepIso.fields t ps.length) none Γ

def optionJoin (Γ : FactCtx) (j x y : Nat) (l r e : AnfExp) (fb : Option AnfExp) :
    Option (Pass.Edit Γ (.jp j [x]
      (.cases x [.mk 0 true [] l,.mk 1 false [y] r] fb) e)) := do
  let left ← RepIso.isolate [x,y] l
  let right ← RepIso.isolate [x] r
  if ne : x ≠ y then
    RepIso.maybe.specialize j x [x,y] _ (.ifScalar (.var x) right.body left.body) e rfl (by
      intro ds ρ ls rs a n
      cases a with
      | none =>
        change Rel n (E ds (ρ.bind x (.scalar 0)) ls _)
          (E ds ((ρ.bind x (.scalar 0)).bind y (.scalar 0)) rs _)
        rw [RepIso.dispatch ne,eCases]
        simp only [lookup,ite_true]
        apply Rel.both
        apply left.ok
        intro i hi
        rw [lookup _ y i,ite_eq_right (by grind)]; rfl
      | some v =>
        change Rel n (E ds (ρ.bind x (.ctor 1 [v])) ls _)
          (E ds ((ρ.bind x (.scalar 1)).bind y v) rs _)
        rw [RepIso.dispatch ne,eCases]
        simp only [lookup,ite_true]
        apply Rel.both
        apply right.ok
        intro i hi
        change ((ρ.bind x _).bind y v).lookup? i = _
        simp [lookup,show x ≠ i by grind])
      RepIso.optionPack (some ⟨none,rfl,rfl⟩) Γ
  else none

def sumJoin (Γ : FactCtx) (j x y z : Nat) (l r e : AnfExp) (fb : Option AnfExp) :
    Option (Pass.Edit Γ (.jp j [x]
      (.cases x [.mk 0 false [y] l,.mk 1 false [z] r] fb) e)) := do
  let left ← RepIso.isolate [x] l
  let right ← RepIso.isolate [x,y] r
  -- Both arms use y as the payload parameter. A wide word must never
  -- travel through the tagged ABI, even briefly, on its way to z.
  if ne : x ≠ y ∧ y ≠ z ∧ Γ.layout.wide.contains y = Γ.layout.wide.contains z ∧
      Γ.layout.rawReads.contains y = Γ.layout.rawReads.contains z then
    RepIso.either.specialize j x [x,y] _
      (.ifScalar (.var x) (.letVal z (.atom (.var y)) right.body) left.body) e rfl (by
      intro ds ρ ls rs a n
      cases a with
      | error v =>
        change Rel n (E ds (ρ.bind x (.ctor 0 [v])) ls _)
          (E ds ((ρ.bind x (.scalar 0)).bind y v) rs _)
        rw [RepIso.dispatch ne.1,eCases]
        simp only [lookup,ite_true]
        apply Rel.both
        apply left.ok
        intro i hi
        change ((ρ.bind x _).bind y v).lookup? i = _
        simp [lookup,show x ≠ i by grind]
      | ok v =>
        let σ := (ρ.bind x (.scalar 1)).bind y v
        have hv (k) : evalPureRhs (k+1) ds σ (.atom (.var y)) = some v := by
          simp [σ,evalPureRhs,evalPureAtom,lookup]
        change Rel n (E ds (ρ.bind x (.ctor 1 [v])) ls _) (E ds σ rs _)
        rw [RepIso.dispatch ne.1,eCases]
        simp only [lookup,ite_true,show ((1 : UInt64) != 0) = true by decide]
        rw [constantLet hv]
        apply Rel.both
        apply Rel.right
        apply right.ok
        intro i hi
        change ((ρ.bind x _).bind z v).lookup? i = _
        simp [σ,lookup,show x ≠ i by grind,show y ≠ i by grind])
      RepIso.sumPack none Γ
  else none

def joinRule : Pass.Rule
  | Γ, .jp j [x] (.cases u [.mk 0 true [] a,.mk 1 false [y] b] fb) e =>
    if h : u = x then h.symm ▸ optionJoin Γ j x y a b e fb else none
  | Γ, .jp j [x] (.cases u [.mk 0 false [y] a,.mk 1 false [z] b] fb) e =>
    if h : u = x then h.symm ▸ sumJoin Γ j x y z a b e fb else none
  | Γ, .jp j [x] (.cases y (.mk t false ps b :: as) fb) e =>
    if h : y = x then h.symm ▸ productJoin Γ j x t ps b e as fb else none
  | _, _ => none

/-! Scalar identities and unsigned strength reduction. A rewrite that
    removes the scalar type test requires a scalar fact about its operand. -/
theorem powers (x d : UInt64) (k : Nat) (hk : k < 64) (hd : d.toNat = 2^k) :
    evalAnfPrim .mul x d = evalAnfPrim .shl x k.toUInt64 ∧
    evalAnfPrim .div x d = evalAnfPrim .lshr x k.toUInt64 ∧
    evalAnfPrim .mod x d = evalAnfPrim .bitAnd x (d-1) := by
  have pos := Nat.two_pow_pos k
  have nz : d ≠ 0 := by rintro rfl; change 0 = _ at hd; omega
  have shift : (k.toUInt64 &&& 63).toNat % 64 = k := by
    rw [UInt64.toNat_and,show (63 : UInt64).toNat = 2^6-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.toUInt64_eq,UInt64.toNat_ofNat']; omega
  simp only [evalAnfPrim,beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,ite_false]
  refine ⟨UInt64.toNat_inj.mp ?_,UInt64.toNat_inj.mp ?_,UInt64.toNat_inj.mp ?_⟩
  · rw [UInt64.toNat_mul,UInt64.toNat_shiftLeft,shift,Nat.shiftLeft_eq,hd]
  · rw [UInt64.toNat_div,UInt64.toNat_shiftRight,shift,Nat.shiftRight_eq_div_pow,hd]
  · rw [UInt64.toNat_mod,UInt64.toNat_and,UInt64.toNat_sub_of_le _ _
      (by change 1 ≤ d.toNat; omega),hd,show (1 : UInt64).toNat = 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]

def reduce (a : AnfAtom) (op : AnfPrimOp) (d : UInt64) (op' : AnfPrimOp) (c : UInt64)
    (eq : ∀ u, evalAnfPrim op u d = evalAnfPrim op' u c) :
    Pass.RhsEdit Γ (.prim op a (.scalar d)) :=
  ⟨.prim op' a (.scalar c),by
    intro ds ρ _
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [R,evalPureRhs,evalPureAtom.eq_2]
      cases evalPureAtom ρ a with
      | none => rfl
      | some w => cases w <;> first | rfl | simp [eq]⟩

def identity (a : AnfAtom) (op : AnfPrimOp) (d : UInt64) (ha : Γ.scalar a)
    (eq : ∀ u, evalAnfPrim op u d = u) : Pass.RhsEdit Γ (.prim op a (.scalar d)) :=
  ⟨.atom a,by
    intro ds ρ h
    obtain ⟨u,hu⟩ := h.scalar ha
    funext i; cases i <;> simp [R,evalPureRhs,hu,evalPureAtom.eq_2,eq]⟩

def arithmetic (Γ : FactCtx) (a : AnfAtom) (op : AnfPrimOp) (d : UInt64) :
    Option (Pass.RhsEdit Γ (.prim op a (.scalar d))) :=
  if h : Γ.scalar a ∧ ((op = .add ∨ op = .bitOr) ∧ d = 0 ∨ op = .mul ∧ d = 1) then
    some (identity a op d h.1 (by
      intro u; rcases h.2 with ⟨(rfl|rfl),rfl⟩|⟨rfl,rfl⟩ <;> simp [evalAnfPrim]))
  else if h : Γ.scalar a ∧ op = .bitAnd ∧ d = 0 then
    some ⟨.atom (.scalar 0),by
      intro ds ρ hg
      obtain ⟨ha,rfl,rfl⟩ := h
      obtain ⟨_,hu⟩ := hg.scalar ha
      funext i; cases i <;> simp [R,evalPureRhs,hu,evalPureAtom.eq_2,evalAnfPrim]⟩
  else if h : (op = .mask8 ∨ op = .mask16 ∨ op = .mask32) ∧ Γ.scalar a ∧
      GaloisFixpoint.Forward.width (Γ.shape a) ≤ FactCtx.bits op then
    some ⟨.atom a,by
      intro ds ρ hg
      obtain ⟨hop,ha,le⟩ := h
      obtain ⟨v,hv⟩ := hg.scalar ha
      have hv' := hg.abstractAtom a
      rw [hv] at hv'
      unfold FactCtx.shape at le
      rw [GaloisFixpoint.Forward.flow_ok] at le
      have bound : v.toNat < 2^(FactCtx.bits op).toNat :=
        Nat.lt_of_lt_of_le (GaloisFixpoint.Forward.width_ok hv')
          (Nat.pow_le_pow_right (by decide) le)
      have eq : evalAnfPrim op v d = v := by
        apply UInt64.toNat_inj.mp
        rcases hop with rfl|rfl|rfl <;> rw [evalAnfPrim,UInt64.toNat_and] <;>
          exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt bound)
      funext i; cases i <;> simp [R,evalPureRhs,hv,evalPureAtom.eq_2,eq]⟩
  else if op == .mul || op == .div || op == .mod then
    let k := d.toNat.log2
    if h : k < 64 ∧ d.toNat = 2^k then
      let eq := fun u => powers u d k h.1 h.2
      match op with
      | .mul => some (reduce a .mul d .shl k.toUInt64 (fun u => (eq u).1))
      | .div => some (reduce a .div d .lshr k.toUInt64 (fun u => (eq u).2.1))
      | .mod => some (reduce a .mod d .bitAnd (d-1) (fun u => (eq u).2.2))
      | _ => none
    else none
  else none

def simplify : Pass.Rule
  | Γ, .letVal y (.prim op a (.scalar d)) b rep =>
    (arithmetic Γ a op d).map (fun p => Pass.replace p y b)
  | Γ, .letVal y (.projField x i) b rep =>
    match he : Γ.lookup x with
    | some (.knownCtor t fs) =>
      match hi : fs.toList[i]? with
      | some a => some (Pass.replace (r := .projField x i) ⟨.atom a,by
          intro ds ρ h
          obtain ⟨_,hx,vs,hv,rfl⟩ := (h _ _ he).1
          funext n; cases n <;> simp [R,evalPureRhs,hx,Pass.project hv hi]⟩ y b)
      | none => none
    | _ => none
  | Γ, .ifScalar (.var x) t f =>
    match he : Γ.lookup x with
    | some (.knownScalar v) => some ⟨if v != 0 then t else f,by
        intro ds ρ js h n
        obtain ⟨_,hx,rfl⟩ := (h _ _ he).1
        rw [eIf,evalPureAtom,hx]; exact (Pass.refl _ _ _ _ n).left⟩
    | some .nonZero => some ⟨t,by
        intro ds ρ js h n
        obtain ⟨_,hx,u,rfl,hu⟩ := (h _ _ he).1
        simp only [eIf,evalPureAtom,hx,bne_iff_ne.mpr hu,ite_true]
        exact (Pass.refl _ _ _ _ n).left⟩
    | _ => none
  | Γ, .ifScalar (.scalar v) t f =>
    some ⟨if v != 0 then t else f,by
      intro ds ρ js _ n; rw [eIf,evalPureAtom]; exact (Pass.refl _ _ _ _ n).left⟩
  | Γ, .cases x as fb =>
    match he : Γ.lookup x with
    | some (.knownCtor t fs) =>
      match ha : UnboxContify.selectArm t fs.toList.length as with
      | some (ps,b) =>
        if hp : ps.length = fs.toList.length ∧ ∀ y ∈ ps, y ∉ fv fs.toList then
          some ⟨Pass.copies ps fs.toList b,by
            intro ds ρ js h n
            obtain ⟨_,hx,vs,hv,rfl⟩ := (h _ _ he).1
            rw [evalLength hv] at ha
            rw [Pass.selected hx ha]; exact (Pass.copies_ok hp.1 hp.2 hv n).left⟩
        else none
      | none => (match fb with
        | none => none
        | some b => some ⟨b,by
          intro ds ρ js h n
          obtain ⟨_,hx,vs,hv,rfl⟩ := (h _ _ he).1
          rw [evalLength hv] at ha
          simp only [eCases,hx,Option.elim,branches,UnboxContify.select_ok,ha,Option.map_none]
          exact (Pass.refl _ _ _ _ n).left⟩)
    | some (.knownScalar u) =>
      match ha : SpecConstr.scalarArm u as with
      | some b => some ⟨b,by
          intro ds ρ js h n
          obtain ⟨_,hx,rfl⟩ := (h _ _ he).1
          simp only [eCases,hx,Option.elim,branches,SpecConstr.scalar_ok,ha,Option.map_some]
          exact (Pass.refl _ _ _ _ n).left⟩
      | none => (match fb with
        | none => none
        | some b => some ⟨b,by
          intro ds ρ js h n
          obtain ⟨_,hx,rfl⟩ := (h _ _ he).1
          simp only [eCases,hx,Option.elim,branches,SpecConstr.scalar_ok,ha,Option.map_none]
          exact (Pass.refl _ _ _ _ n).left⟩)
    | _ => none
  | _, _ => none

/-! Dead pure bindings. The support is collected on the way back up so a
    chain of unused producers disappears in the same pass. -/
def discard (Γ : FactCtx) : ∀ r, Option (PLift (Pass.Total Γ r))
  | .atom a =>
    if h : (av a).all (fun x => (Γ.lookup x).isSome) then
      some ⟨by
        intro ds ρ hg
        cases a with
        | scalar u => exact ⟨.scalar u,fun _ => rfl⟩
        | var y =>
          obtain ⟨v,hv⟩ := Pass.bound hg h y (by simp [av])
          exact ⟨v,fun _ => hv⟩⟩
    else none
  | .ctorBox t as =>
    if h : (fv as).all (fun x => (Γ.lookup x).isSome) then
      some ⟨by
        intro ds ρ hg
        obtain ⟨vs,hv,_⟩ := available (as := as) (Pass.bound hg h) (fun _ hx => hx)
        exact ⟨.ctor t vs,by intro; simp [evalPureRhs,hv]⟩⟩
    else none
  | .mkPap f ar as =>
    if h : (fv as).all (fun x => (Γ.lookup x).isSome) then
      some ⟨by
        intro ds ρ hg
        obtain ⟨vs,hv,_⟩ := available (as := as) (Pass.bound hg h) (fun _ hx => hx)
        exact ⟨.pap f ar vs,by intro; simp [evalPureRhs,hv]⟩⟩
    else none
  | .prim op a b =>
    if h : Γ.scalar a ∧ Γ.scalar b then some ⟨by
      intro ds ρ hg
      obtain ⟨x,hx⟩ := hg.scalar h.1
      obtain ⟨y,hy⟩ := hg.scalar h.2
      exact ⟨.scalar (evalAnfPrim op x y),by intro; simp [evalPureRhs,hx,hy]⟩⟩
    else none
  | .projField y i =>
    match h : Γ.lookup y with
    | some (.knownCtor _ fs) =>
      if hi : i < fs.toList.length then some ⟨by
        intro ds ρ hg
        obtain ⟨_,hy,vs,hv,rfl⟩ := (hg _ _ h).1
        rw [evalLength hv] at hi
        exact ⟨vs[i],by intro; simp [evalPureRhs,hy,hi]⟩⟩
      else none
    | _ => none
  | _ => none

/-! Fuse a strict constructor producer with its immediate eliminator.
    This includes the success continuation of an inlined Option.bind. -/
def deforest : Pass.Rule
  | Γ, .letVal x (.ctorBox t fs) (.cases y as fb) rep =>
    match ha : UnboxContify.selectArm t fs.length as with
    | some (ps,b) => do
      if h : x = y ∧ ps.length = fs.length ∧ (∀ z ∈ ps, z ∉ fv fs) ∧
          (fv fs).all (fun z => (Γ.lookup z).isSome) = true then
        let arm ← RepIso.isolate [x] b
        return ⟨Pass.copies ps fs arm.body,by
          intro ds ρ js hg n
          obtain ⟨rfl,len,fresh,total⟩ := h
          obtain ⟨vs,hv,hl⟩ := available (as := fs) (Pass.bound hg total) (fun _ hx => hx)
          have hr (i) : evalPureRhs (i+1) ds ρ (.ctorBox t fs) = some (.ctor t vs) := by
            simp [evalPureRhs,hv]
          have hh : (ρ.bind x (.ctor t vs)).lookup? x = some (.ctor t vs) := by simp [lookup]
          rw [hl] at ha
          rw [constantLet hr,Pass.selected hh ha]
          exact ((arm.ok _ _ _ js js (RepIso.agreeFields (len.trans hl) ρ _)).trans
            (Pass.copies_ok len fresh hv) n).left.left⟩
      else none
    | none => none
  | _, _ => none

def rule (Γ : FactCtx) (e : AnfExp) : Option (Pass.Edit Γ e) :=
  joinRule Γ e <|> deforest Γ e <|> simplify Γ e

def pipeline : VerifiedAnfPass := Pass.build {pre := Pass.repeatRule rule 8, demand := true, discard}

def run := pipeline.run

theorem sound (m : AnfModule) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
    (∃ i, evalPureModule i (run m) args = some v) := pipeline.sound m args v

end Sinter.Perceus.Structured
