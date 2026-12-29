/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.UpliftEval

set_option autoImplicit false
namespace Sinter.Perceus.Uplift
open TailModMonoid

def nilV : PureVal := .scalar 0
def consV (x xs : PureVal) : PureVal := .ctor 1 [x,xs]

def listCases (x h t : Nat) (a b : AnfExp) : AnfExp :=
  .cases x [.mk 0 true [] a, .mk 1 false [h,t] b] none

def appendBody (f : Nat) : AnfExp :=
  listCases 0 2 3 (.ret (.var 1)) (
    .letVal 4 (.directCall f [.var 3,.var 1]) (
    .letVal 5 (.ctorBox 1 [.var 2,.var 4]) (.ret (.var 5))))

def assocBody (a : Nat) (right : Bool) : AnfExp :=
  if right then
    .letVal 3 (.directCall a [.var 1,.var 2]) (.tailCall a [.var 0,.var 3])
  else
    .letVal 3 (.directCall a [.var 0,.var 1]) (.tailCall a [.var 3,.var 2])

def buildBody (f a : Nat) : AnfExp :=
  .ifScalar (.var 0)
    (.letVal 2 (.prim .sub (.var 0) (.scalar 1)) (
     .letVal 3 (.ctorBox 1 [.var 2,.scalar 0]) (
     .letVal 4 (.directCall a [.var 1,.var 3]) (
     .tailCall f [.var 2,.var 4]))))
    (.ret (.var 1))

/-- Fill the suffix from its last element toward its first, and copy
    the original prefix once. The zero case never inspects the prefix. -/
def suffixBody (a : Nat) : AnfExp :=
  .ifScalar (.var 2)
    (.letVal 4 (.prim .sub (.var 0) (.var 2)) (
     .letVal 5 (.ctorBox 1 [.var 4,.var 3]) (
     .letVal 6 (.prim .sub (.var 2) (.scalar 1)) (
     .jmp 0 [.var 6,.var 5]))))
    (.tailCall a [.var 1,.var 3])

def buildLoop (a : Nat) : AnfExp :=
  .ifScalar (.var 0)
    (.jp 0 [2,3] (suffixBody a) (.jmp 0 [.var 0,.scalar 0]))
    (.ret (.var 1))

def cat : PureVal → PureVal → Option PureVal
  | .scalar n, y => if n == 0 then some y else none
  | .ctor t [x,xs], y => if t == 1 then (cat xs y).map (consV x) else none
  | _, _ => none

variable {ds : Table} {a f : Nat}

theorem assoc (x y z : PureVal) :
    (cat x y).bind (cat · z) = (cat y z).bind (cat x) := by
  cases x with
  | scalar u =>
    by_cases h : u = 0 <;> cases hy : cat y z <;> simp [cat,h,hy]
  | ctor t vs =>
    match vs with
    | [x,xs] =>
      by_cases h : t = 1
      · subst t
        have ih := assoc xs y z
        cases hx : cat xs y <;> cases hy : cat y z <;>
          simp [cat,consV,hx,hy] at ih ⊢ <;> first | simp [← ih] | simp [ih]
      · cases cat y z <;> simp [cat,h]
    | [] | [_] | _::_::_::_ => cases cat y z <;> rfl
  | array | pap => cases cat y z <;> rfl
termination_by sizeOf x
decreasing_by simp; omega

theorem append_eq (ha : Has ds a [0,1] (appendBody a)) (x y : PureVal) :
    call ds a [x,y] = cat x y := by
  rw [ha.eqn]
  cases x with
  | scalar n =>
    by_cases h : n = 0 <;>
      simp [cat,appendBody,listCases,case_of,findMatchingPureAlt,ret,evalPureAtom,
        PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,h]
  | ctor t vs =>
    match vs with
    | [x,xs] =>
      have ih := append_eq ha xs y
      by_cases h : t = 1 <;>
        simp [cat,appendBody,listCases,case_of,findMatchingPureAlt,ret,let_call,let_box,
          evalPureAtom,evalPureAtoms,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,h,ih]
      cases cat xs y <;> rfl
    | [] | [_] | _::_::_::_ =>
      simp [cat,appendBody,listCases,case_of,findMatchingPureAlt,PureEnv.bindMany,
        PureEnv.bind,PureEnv.lookup?]
  | array | pap =>
    simp [cat,appendBody,listCases,case_of,findMatchingPureAlt,PureEnv.bindMany,
      PureEnv.bind,PureEnv.lookup?]
termination_by sizeOf x
decreasing_by simp; omega

theorem assoc_eq (ha : Has ds a [0,1] (appendBody a))
    (hf : Has ds f [0,1,2] (assocBody a false))
    {os : Table} (oa : Has os a [0,1] (appendBody a))
    (ofn : Has os f [0,1,2] (assocBody a true)) (vs : List PureVal) :
    call ds f vs = call os f vs := by
  rw [hf.eqn,ofn.eqn]
  split
  · rename_i h
    match vs with
    | [x,y,z] =>
      simp [assocBody,let_call,tail_call,evalPureAtoms,evalPureAtom,PureEnv.bindMany,
        PureEnv.bind,PureEnv.lookup?,append_eq ha,append_eq oa]
      exact assoc x y z
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at h
  · rfl

theorem jp_entry (ds : Table) (ρ : PureEnv) (e b : AnfExp) :
    run ds ρ [] (.jp 0 [2,3] e b) = run ds ρ [⟨0,[2,3],ρ,e⟩] b := by
  apply step
  exact run_spec ..

theorem jump (ds : Table) (ρ σ : PureEnv) (e : AnfExp) (as : List AnfAtom)
    {v w : PureVal} (h : evalPureAtoms σ as = some [v,w]) :
    run ds σ [⟨0,[2,3],ρ,e⟩] (.jmp 0 as) =
    run ds (ρ.bindMany [2,3] [v,w]) [⟨0,[2,3],ρ,e⟩] e := by
  apply step
  simp only [evalPureExp.eq_def (_+1),h]
  exact run_spec ..

def desc : Nat → PureVal
  | 0 => nilV
  | n+1 => consV (.scalar n.toUInt64) (desc n)

theorem pred_eq {u : UInt64} {n : Nat} (h : u.toNat = n+1) :
    (evalAnfPrim .sub u 1).toNat = n := by
  have nz : u ≠ 0 := by intro he; subst u; simp at h
  have le : (1 : UInt64) ≤ u := by rw [UInt64.le_iff_toNat_le]; simp [h]
  simp [evalAnfPrim, nz,UInt64.toNat_sub_of_le _ _ le,h]

theorem source_build (ha : Has ds a [0,1] (appendBody a)) (hf : Has ds f [0,1] (buildBody f a))
    (n : Nat) (u : UInt64) (hu : u.toNat = n) (xs : PureVal) :
    call ds f [.scalar u,xs] = if n = 0 then some xs else cat xs (desc n) := by
  induction n generalizing u xs with
  | zero =>
    have : u = 0 := UInt64.toNat_inj.mp hu
    subst u
    rw [hf.eqn]
    simp [buildBody,branch,ret,evalPureAtom,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?]
  | succ n ih =>
    have nz : u ≠ 0 := by intro he; subst u; simp at hu
    have pre := pred_eq hu
    have p : evalAnfPrim .sub u 1 = n.toUInt64 := by rw [← pre]; simp
    rw [hf.eqn]
    simp [buildBody,branch,let_prim,let_box,let_call,tail_call,ret,evalPureAtom,evalPureAtoms,
      PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,nz,append_eq ha,ih _ pre]
    rw [p,desc]
    cases n with
    | zero => simp [desc,nilV,consV]
    | succ n =>
      simpa [cat,consV,nilV] using assoc xs (consV (.scalar (n+1).toUInt64) nilV) (desc (n+1))

def loopEnv (u : UInt64) (xs : PureVal) : PureEnv := [(1,xs),(0,.scalar u)]

theorem suffix_eq (ha : Has ds a [0,1] (appendBody a)) (u : UInt64) (xs : PureVal)
    (i : UInt64) (n : Nat) (hn : i.toNat = n) (le : n ≤ u.toNat) :
    run ds ((loopEnv u xs).bindMany [2,3] [.scalar i,desc (u.toNat - n)])
      [⟨0,[2,3],loopEnv u xs,suffixBody a⟩] (suffixBody a) = cat xs (desc u.toNat) := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := UInt64.toNat_inj.mp hn
    subst i
    simp [suffixBody,loopEnv,branch,tail_call,evalPureAtoms,evalPureAtom,PureEnv.bindMany,
      PureEnv.bind,PureEnv.lookup?,append_eq ha]
  | succ n ih =>
    have nz : i ≠ 0 := by intro he; subst i; simp at hn
    have sub : evalAnfPrim .sub u i = (u.toNat - (n+1)).toUInt64 := by
      have hi : i ≤ u := by rw [UInt64.le_iff_toNat_le,hn]; exact le
      rw [evalAnfPrim,ite_eq_right (by rw [UInt64.lt_iff_toNat_lt,hn]; omega),
        ← hn,← UInt64.toNat_sub_of_le _ _ hi]
      simp
    specialize ih _ (pred_eq hn) (by omega)
    rw [show u.toNat - n = u.toNat - (n+1) + 1 by omega,desc] at ih
    unfold suffixBody at *
    simp [loopEnv,branch,let_prim,let_box,evalPureAtoms,evalPureAtom,PureEnv.bindMany,
      PureEnv.bind,PureEnv.lookup?,nz,sub]
    rw [jump _ _ _ _ _ (v := .scalar (evalAnfPrim .sub i 1))
      (w := consV (.scalar (u.toNat - (n+1)).toUInt64) (desc (u.toNat - (n+1)))) rfl]
    exact ih

theorem build_eq (ha : Has ds a [0,1] (appendBody a)) (hf : Has ds f [0,1] (buildBody f a))
    {os : Table} (oa : Has os a [0,1] (appendBody a))
    (ofn : Has os f [0,1] (buildLoop a)) (vs : List PureVal) :
    call ds f vs = call os f vs := by
  match vs with
  | [x,xs] =>
    cases x with
    | scalar u =>
      rw [source_build ha hf u.toNat u rfl xs, ofn.eqn]
      by_cases h : u = 0
      · subst u
        simp [buildLoop,branch,ret,evalPureAtom,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?]
      have hu : u.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp hz)
      simp [buildLoop,branch,evalPureAtom,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,h,hu,jp_entry]
      rw [jump _ _ _ _ _ (v := .scalar u) (w := nilV) rfl]
      have eq := suffix_eq oa u xs u u.toNat rfl (Nat.le_refl _)
      rw [Nat.sub_self] at eq
      exact eq.symm
    | ctor | array | pap =>
      simp [hf.eqn,ofn.eqn,buildBody,buildLoop,branch,evalPureAtom,PureEnv.bindMany,
        PureEnv.bind,PureEnv.lookup?]
  | [] | [_] | _::_::_::_ => simp [hf.eqn,ofn.eqn]

#trjitt_verify_axioms assoc
#trjitt_verify_axioms append_eq
#trjitt_verify_axioms assoc_eq
#trjitt_verify_axioms jp_entry
#trjitt_verify_axioms jump
#trjitt_verify_axioms pred_eq
#trjitt_verify_axioms source_build
#trjitt_verify_axioms suffix_eq
#trjitt_verify_axioms build_eq

end Sinter.Perceus.Uplift
