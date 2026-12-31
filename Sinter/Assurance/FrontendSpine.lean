/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.StageObligations

/-! Application of CIC values, as opposed to a list of closed expressions.
Actuals can contain closures and constructors with functional fields. The
relation is indexed by the very table that will execute the application. -/
set_option autoImplicit false
namespace Sinter.Assurance.Erasure
open Frontend Perceus Frontend.CicErasureSim

variable {ds : Table} {ms : Mask} {xs : List CicVal} {vs : List PureVal}

/-- A skipped actual occupies a de Bruijn index but no argument register. -/
def actuals : Mask → List CicVal → List CicVal
  | z :: zs, x :: rest => (if z then .erasedTypeOrProp else x) :: actuals zs rest
  | _, _ => []

private theorem frame_aux {Γ ρ ps}
    (base : Frame ds Γ ρ ps) (len : ms.length = xs.length)
    (args : Arguments ds (runtimeArgs ms xs) vs) :
    Frame ds (ms.reverse ++ Γ) ((actuals ms xs).reverse ++ ρ) (ps ++ vs) := by
  induction ms generalizing xs vs Γ ρ ps with
  | nil =>
    cases xs <;> simp at len
    change Arguments ds [] vs at args
    cases args
    simpa [actuals] using base
  | cons z zs ih =>
    cases xs with
    | nil => simp at len
    | cons x rest =>
      have eq := Nat.succ.inj len
      cases z with
      | true =>
        change Arguments ds (runtimeArgs zs rest) vs at args
        simpa [actuals] using ih (.skip base) eq args
      | false =>
        change Arguments ds (.core x :: runtimeArgs zs rest) vs at args
        cases args with
        | cons head tail =>
          cases head with
          | core rel => simpa [actuals] using ih (.push base rel) eq tail

theorem runtime_frame (len : ms.length = xs.length)
    (args : Arguments ds (runtimeArgs ms xs) vs) :
    Frame ds ms.reverse (actuals ms xs).reverse vs := by
  simpa using frame_aux .nil len args

/-- applyArgs uses each *returned closure's* binder. The wrapper uses the
decoded mask. State exactly their required agreement along this spine. -/
def Aligned (fuel : Nat) : CicVal → Mask → List CicVal → Prop
  | _, [], [] => True
  | .closure z b σ, m :: tail, x :: rest =>
    z = m ∧ ∀ r, reduce fuel ((if z then .erasedTypeOrProp else x) :: σ) b = some r →
      Aligned fuel r tail rest
  | _, _, _ => False

private def feed (f : CicErasureSim.Source) (i : Nat) : Nat → CicErasureSim.Source
  | 0 => f
  | n+1 => (feed f (i+1) n).call ⟨.var i,[]⟩

private theorem feed_step (f : CicErasureSim.Source) (i n : Nat) :
    feed f i (n+1) = feed (f.call ⟨.var (i+n),[]⟩) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [feed,ih,show i+1+n = i+(n+1) by omega]
    rfl

private theorem wrapper_eq (f : CicErasureSim.Source) (i n : Nat) :
    wrapper f i n = feed ⟨.delta f.term,f.mask⟩ i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [wrapper,feed,ih]

private theorem actuals_length (len : ms.length = xs.length) :
    (actuals ms xs).reverse.length = xs.length := by
  rw [List.length_reverse]
  induction ms generalizing xs with
  | nil => cases xs <;> simp_all [actuals]
  | cons m ms ih =>
    cases xs with
    | nil => simp at len
    | cons x xs => simp [actuals,ih (Nat.succ.inj len)]

private theorem feed_sound {fuel : Nat} {f : CicErasureSim.Source} {ρ : List CicVal}
    {fn v : CicVal} (head : reduce (fuel+1) ρ f.term = some fn)
    (len : f.mask.length = xs.length) (align : Aligned fuel fn f.mask xs) (run : applyArgs fuel fn xs = some v)
    (reads : ∀ (i : Nat) a, (actuals f.mask xs).reverse[i]? = some a → ρ[i]? = some a) :
    ∃ k, reduce k ρ (feed f 0 xs.length).term = some v := by
  -- Increase only the fuel of the accumulated application, keeping
  -- the budget of each argument reduction fixed.
  suffices ∀ (n : Nat) (g : CicErasureSim.Source) (ys : List CicVal) (w : CicVal),
      fuel + 1 ≤ n → reduce n ρ g.term = some w → g.mask.length = ys.length → Aligned fuel w g.mask ys →
      applyArgs fuel w ys = some v →
      (∀ (i : Nat) a, (actuals g.mask ys).reverse[i]? = some a → ρ[i]? = some a) →
      ∃ k, reduce k ρ (feed g 0 ys.length).term = some v from
    this _ f xs fn (Nat.le_refl _) head len align run reads
  intro n g ys
  induction ys generalizing n g with
  | nil =>
    intro w _ h _ _ r _
    change some w = some v at r
    cases r
    exact ⟨n,h⟩
  | cons x ys ih =>
    intro w le h length ok app get
    obtain ⟨t,mask⟩ := g
    cases w <;> try contradiction
    rename_i z b σ
    cases mask with
    | nil => contradiction
    | cons m tail =>
      obtain ⟨rfl,next⟩ := ok
      rw [applyArgs] at app
      obtain ⟨r,step,more⟩ := Option.bind_eq_some_iff.mp app
      let a : CicVal := if z then .erasedTypeOrProp else x
      let g : CicErasureSim.Source := ⟨t,z::tail⟩
      let u := g.call ⟨.var ys.length,[]⟩
      have ar : tail.length = ys.length := Nat.succ.inj length
      have size := actuals_length ar
      change ∀ (i : Nat) a', (actuals (z::tail) (x::ys)).reverse[i]? = some a' → ρ[i]? = some a' at get
      rw [actuals,List.reverse_cons] at get
      have read : ρ[ys.length]? = some a := by
        apply get
        rw [List.getElem?_append_right (by omega),size,Nat.sub_self]
        rfl
      have ev : reduce (n+1) ρ u.term = some r := by
        have arg : reduce n ρ (.var ys.length) = some a := by
          cases n with
          | zero => omega
          | succ n => exact read
        change reduce n ρ t = some (.closure z b σ) at h
        change reduce (n+1) ρ (.app z t (.var ys.length)) = some r
        have hb := reduce_mono step (show fuel ≤ n by omega)
        rw [reduce]
        cases z <;> simp [h,arg,a] at hb ⊢ <;> exact hb
      rw [List.length_cons,feed_step,Nat.zero_add]
      refine ih (n+1) u r (by omega) ev ar (next r step) more ?_
      intro i y atI
      change (actuals tail ys).reverse[i]? = some y at atI
      apply get
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atI).choose]

/-- The kernel event with its actual argument vector, for the table
produced by the verified eraser. This includes recursors, casesOn,
constructor projection, higher-order fields and arbitrary exact naturals. -/
theorem kernel_spine {env : KEnv} {entry : KName} {us : List KLevel}
    {m : AnfModule} {fuel : Nat} {fn : CicErasureSim.Source} {v : CicVal}
    (decoded : CicErasureSim.decode env (.const entry us) = .ok fn)
    (len : fn.mask.length = xs.length)
    (compiled : eraseAtLevels env fn.mask entry us = .ok m)
    (align : ∀ f, reduce fuel [] fn.term = some f → Aligned fuel f fn.mask xs)
    (ev : evalCicApp fuel env entry xs us = some v)
    (args : Arguments m.funcs (runtimeArgs fn.mask xs) vs) :
    CicSemantics env entry ⟨runtimeArgs fn.mask xs,.core v⟩ ∧
    ∃ p, Represents m.funcs (.core v) p ∧ ∃ n, evalPureModule n m vs = some p := by
  refine ⟨.kernel decoded len ev,?_⟩
  obtain ⟨_,g,rest,hg,_,rfl⟩ := erase_spec compiled
  rw [decoded] at hg
  cases hg
  unfold evalCicApp evalCic at ev
  rw [decoded] at ev
  obtain ⟨f,head,run⟩ := Option.bind_eq_some_iff.mp ev
  change reduce fuel [] fn.term = some f at head
  have start : reduce (fuel+1) (actuals fn.mask xs).reverse (.delta fn.term) = some f := head
  obtain ⟨k,hk⟩ := feed_sound (f := ⟨.delta fn.term,fn.mask⟩) start len (align f head) run
    (fun _ _ h => h)
  have wrap : reduce k (actuals fn.mask xs).reverse (wrapper fn 0 fn.mask.length).term = some v := by
    rw [wrapper_eq,len]
    exact hk
  let ds := emit fn.mask.reverse 0 (wrapper fn 0 fn.mask.length).term
  have loc : Located ds 0 ds := ⟨[],by simp⟩
  obtain ⟨p,hp,h⟩ := simulate wrap (runtime_frame len args) loc (Nat.le_refl _)
  exact ⟨p,.core hp,_,h⟩

end Sinter.Assurance.Erasure
