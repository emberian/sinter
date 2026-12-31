/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.PrivateSlots

/-! Moving live PAPs and their captures with the workers that implement
them. Successful evaluations survive installation in a larger table.
The converse fails when a previously invalid slot acquires a worker. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.ClosureLink
open Perceus Perceus.Relocate
open Perceus.CallArity (Table)

/-- Every PAP carries its own worker number, including inside aggregates. -/
def move (σ : Nat → Nat) : PureVal → PureVal
  | .scalar a => .scalar a
  | .ctor t xs => .ctor t (xs.map (move σ))
  | .array xs => .array (xs.map (move σ))
  | .pap k n xs => .pap (σ k) n (xs.map (move σ))

/-- Production relocation rewrites direct edges and `mkPap`. A static
`papData` label already names a final slot and must remain valid. -/
def pinned : AnfRhs → List Nat
  | .papData l ts _ _ => (ts[l.toNat]?.map Prod.fst).toList
  | _ => []

mutual
def pins : AnfExp → List Nat
  | .letVal _ r e _ => pinned r ++ pins e
  | .jp _ _ a b | .ifScalar _ a b => pins a ++ pins b
  | .cases _ as d => armPins as ++ (match d with | some e => pins e | none => [])
  | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => pins b
  | _ => []
def armPins : List AnfAlt → List Nat
  | [] => []
  | .mk _ _ _ e :: as => pins e ++ armPins as
end

def Fixed (σ : Nat → Nat) (xs : List Nat) := ∀ i ∈ xs, σ i = i

/-- An injection protects equality comparisons on arrays of closures.
Names in the larger table outside the image need no code proof. -/
structure Placement (σ : Nat → Nat) (ds os : Table) : Prop where
  inj : Function.Injective σ
  linked : PrivateSlots.Linked σ ds os
  fixed : ∀ d ∈ ds, Fixed σ (pins d.body)

namespace Placement
variable {σ : Nat → Nat} {ds os : Table} {v : PureVal} {xs : List PureVal}

private theorem pin_append {as bs : List Nat} :
    Fixed σ (as ++ bs) ↔ Fixed σ as ∧ Fixed σ bs := by
  simp [Fixed,List.mem_append,or_imp,forall_and]

mutual
private theorem beq (h : Function.Injective σ) (a b : PureVal) :
    PureVal.beq (move σ a) (move σ b) = PureVal.beq a b := by
  cases a <;> cases b <;> simp only [move,PureVal.beq]
  all_goals
    first
    | rfl
    | rw [beqList h]
  have test (i j : Nat) : (σ i == σ j) = (i == j) := by
    rw [Bool.eq_iff_iff]; simp [h.eq_iff]
  rw [test]
private theorem beqList (h : Function.Injective σ) (as bs : List PureVal) :
    PureVal.beqList (as.map (move σ)) (bs.map (move σ)) = PureVal.beqList as bs := by
  cases as <;> cases bs <;> simp only [List.map,PureVal.beqList]
  rw [beq h,beqList h]
end

private theorem payload (σ : Nat → Nat) (v : PureVal) :
    (move σ v).payload? = v.payload? := by
  have limbs (xs : List PureVal) : PureVal.limbs? (xs.map (move σ)) = PureVal.limbs? xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [move,PureVal.limbs?,ih]
  cases v <;> simp [move,PureVal.payload?,limbs]

private theorem ofPayload (σ : Nat → Nat) (v : NatPayload) :
    move σ (.ofPayload v) = .ofPayload v := by
  cases v <;> simp [PureVal.ofPayload,move,List.map_map,Function.comp_def]

private theorem mapM {α : Type} (σ : Nat → Nat) (f : PureVal → Option α)
    (ok : ∀ x, f (move σ x) = f x) (xs : List PureVal) :
    (xs.map (move σ)).mapM f = xs.mapM f := by
  induction xs <;> simp only [List.map, List.mapM_cons, *]

private theorem rows (σ : Nat → Nat) (k n : Nat) (xs : List PureVal) :
    flatRows k n (xs.map (move σ)) = (flatRows k n xs).map (move σ) := by
  induction n generalizing xs <;>
    simp only [flatRows,move,List.map, ← List.map_take, ← List.map_drop, *]

private theorem flat (σ : Nat → Nat) (k : Nat) (op : FlatOp)
    (run : FlatOp.eval k op xs = some v) :
    FlatOp.eval k op (xs.map (move σ)) = some (move σ v) := by
  unfold FlatOp.eval at run
  split at run <;> try contradiction
  · cases run; simp [FlatOp.eval,move]
  · split at run <;> try contradiction
    next h =>
      cases run
      simp [FlatOp.eval,h,rows,move]
  · split at run <;> try contradiction
    next h =>
      cases run
      simp [FlatOp.eval,h,move]
  · split at run <;> try contradiction
    next h =>
      cases run
      simp [FlatOp.eval,h,move]
  · split at run <;> try contradiction
    next h =>
      cases run
      simp [FlatOp.eval,h,move]
      split <;> simp [List.map_set,move]
  · simp only [List.map,move,FlatOp.eval,List.getElem?_map]
    split at run
    · next a b => cases run; simp [a,b,move,List.map_set]
    · next h =>
      cases run
      split <;> try simp only [move]
      next a b =>
        obtain ⟨_,ha,_⟩ := Option.map_eq_some_iff.mp a
        obtain ⟨_,hb,_⟩ := Option.map_eq_some_iff.mp b
        exact (h _ _ ha hb).elim
  · simp only [List.map,move,FlatOp.eval,List.getElem?_map]
    split at run
    · next h => simp [h,move,run]
    · next h => obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp run; simp_all [move]
    · contradiction

private theorem runtime (h : Function.Injective σ) (op : RuntimeOp)
    (run : op.evalPure (some xs) = some v) :
    op.evalPure (some (xs.map (move σ))) = some (move σ v) := by
  simp only [RuntimeOp.evalPure,Bind.bind,Option.bind_some] at run ⊢
  split at run <;> try contradiction
  · cases run; simp [PureVal.nat,ofPayload]
  · simp only [mapM σ _ (payload σ)]
    obtain ⟨_,a,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,b,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    simp [a,b,ofPayload]
  · rw [mapM σ _]
    case ok => intro x; cases x <;> simp [move]
    obtain ⟨_,a,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,b,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    simp [a,b,move]
  · cases run; simp [move,List.map_map,Function.comp_def]
  · cases run; simp [move,beqList h]
  · cases run; simp [move,List.dropLast_eq_take]
  · split at run <;> try contradiction
    next h => simp only [h]; exact flat σ _ _ run

private def env (σ : Nat → Nat) (ρ : PureEnv) : PureEnv :=
  ρ.map fun (x,v) => (x,move σ v)

private def jp (σ : Nat → Nat) (j : PureJp) : PureJp :=
  {j with jpBody := edit σ j.jpBody, declEnv := env σ j.declEnv}

private theorem lookup (σ : Nat → Nat) (ρ : PureEnv) (x : Nat) :
    (env σ ρ).lookup? x = (ρ.lookup? x).map (move σ) := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    simp only [PureEnv.lookup?,env,List.map_cons,List.find?] at *
    cases p.1 == x <;> first | rfl | exact ih

private theorem atom (σ : Nat → Nat) (ρ : PureEnv) (a : AnfAtom) :
    evalPureAtom (env σ ρ) a = (evalPureAtom ρ a).map (move σ) := by
  cases a <;> simp [evalPureAtom,lookup,move]

private theorem atoms (σ : Nat → Nat) (ρ : PureEnv) (as : List AnfAtom) :
    evalPureAtoms (env σ ρ) as = (evalPureAtoms ρ as).map (List.map (move σ)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [evalPureAtoms,atom,ih]
    cases evalPureAtom ρ a <;> cases evalPureAtoms ρ as <;> rfl

private theorem many (σ : Nat → Nat) (ρ : PureEnv) (ps : List Nat) (xs : List PureVal) :
    (env σ ρ).bindMany ps (xs.map (move σ)) = env σ (ρ.bindMany ps xs) := by
  induction ps generalizing ρ xs with
  | nil => rfl
  | cons p ps ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact ih (ρ.bind p x) xs

private def Step (σ : Nat → Nat) (a b : Option PureVal) :=
  ∀ v, a = some v → b = some (move σ v)

private def Exps (σ : Nat → Nat) (ds os : Table) (n : Nat) :=
  ∀ ρ js e, (∀ j ∈ js, Fixed σ (pins (PureJp.jpBody j))) → Fixed σ (pins e) →
    Step σ (evalPureExp n ds ρ js e)
      (evalPureExp n os (env σ ρ) (js.map (jp σ)) (edit σ e))

private def Calls (σ : Nat → Nat) (ds os : Table) (n : Nat) :=
  ∀ f xs, Step σ (evalPureModule n ⟨ds,f⟩ xs)
    (evalPureModule n ⟨os,σ f⟩ (xs.map (move σ)))

private def Apps (σ : Nat → Nat) (ds os : Table) (n : Nat) :=
  ∀ f xs, Step σ (evalPureApply n ds f xs)
    (evalPureApply n os (move σ f) (xs.map (move σ)))

private def Rights (σ : Nat → Nat) (ds os : Table) (n : Nat) :=
  ∀ ρ r, Fixed σ (pinned r) → Step σ (evalPureRhs n ds ρ r)
    (evalPureRhs n os (env σ ρ) (rhs σ r))

variable {n : Nat}

private theorem calls (h : Placement σ ds os) (ih : Exps σ ds os n) : Calls σ ds os n := by
  intro f xs v run
  unfold evalPureModule at *
  cases hd : ds[f]? with
  | none => simp [hd] at run
  | some d =>
    simp only [hd,h.linked _ _ hd,List.length_map] at run ⊢
    split at run <;> try contradiction
    next len =>
      simp only [len,ite_true]
      rw [show ([] : PureEnv) = env σ [] from rfl,many]
      exact ih _ [] _ (by simp) (h.fixed d (List.mem_of_getElem? hd)) v run

private theorem apps (hc : Calls σ ds os n) (ha : Apps σ ds os n) : Apps σ ds os (n+1) := by
  intro f xs v run
  cases f <;> try contradiction
  rename_i k ar cs
  rw [move]
  by_cases len : ar ≤ (cs ++ xs).length
  · change CallArity.A _ _ _ _ = _ at run ⊢
    rw [CallArity.aFull _ _ _ _ _ len,CallArity.later,CallArity.seqR] at run
    rw [CallArity.aFull _ _ _ _ _ (by simpa using len),CallArity.later,CallArity.seqR]
    obtain ⟨r,run,rest⟩ := Option.bind_eq_some_iff.mp run
    have ok := hc _ _ _ run
    rw [← List.map_append,← List.map_take,← List.map_drop]
    refine Option.bind_eq_some_iff.mpr ⟨_,ok,?_⟩
    simp only [List.isEmpty_map]
    split at rest
    · next empty => rw [ite_eq_left empty]; cases rest; rfl
    · next more => rw [ite_eq_right more]; exact ha _ _ _ rest
  · simp only [evalPureApply,Nat.lt_of_not_ge len,ite_true] at run
    cases run
    simp [evalPureApply,move,← List.map_append,
      show cs.length + xs.length < ar by simpa using Nat.lt_of_not_ge len]

private theorem tail (hc : Calls σ ds os n) (ρ : PureEnv) (f : Nat) (as : List AnfAtom)
    (js ks : List PureJp) :
    Step σ (evalPureExp (n+1) ds ρ js (.tailCall f as))
      (evalPureExp (n+1) os (env σ ρ) ks (.tailCall (σ f) as)) := by
  change Step _ (CallArity.E _ _ _ _ _) (CallArity.E _ _ _ _ _)
  rw [CallArity.eTail,CallArity.eTail,CallArity.later,CallArity.later,atoms]
  cases evalPureAtoms ρ as
  · intro _ run; contradiction
  · exact hc _ _

set_option maxHeartbeats 800000 in
private theorem rights (h : Placement σ ds os) (hc : Calls σ ds os n) (ha : Apps σ ds os n) :
    Rights σ ds os (n+1) := by
  intro ρ r fix v run
  cases r
  case directCall f as => exact tail hc ρ f as [] [] v run
  case runtimeCall op as =>
    simp only [evalPureRhs,atoms,rhs] at run ⊢
    cases e : evalPureAtoms ρ as with
    | none => rw [e] at run; contradiction
    | some xs => rw [e] at run; exact runtime h.inj op run
  case papData l ts ar cs =>
    simp only [evalPureRhs,rhs,atoms] at run ⊢
    split at run <;> try contradiction
    next f m e =>
      have same := fix f (by simp [pinned,e])
      split at run <;> try contradiction
      next len =>
        obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp run
        simp [len,get,move,same]
  case applyN f as | dispatch _ f as =>
    simp only [evalPureRhs,rhs,atom,atoms] at run ⊢
    split at run <;> try contradiction
    next a b => simp only [a,b,Option.map_some]; exact ha _ _ _ run
  case arrayReserve =>
    simp only [evalPureRhs,rhs,atom,Bind.bind,Option.bind_eq_some_iff] at run ⊢
    obtain ⟨x,hx,run⟩ := run
    cases x <;> try contradiction
    cases run; simp [hx,move]
  case arrayReplicate =>
    simp only [evalPureRhs,rhs,atom,Bind.bind,Option.bind_eq_some_iff] at run ⊢
    obtain ⟨x,hx,run⟩ := run
    cases x <;> try contradiction
    obtain ⟨y,hy,run⟩ := Option.bind_eq_some_iff.mp run
    cases run; simp [hx,hy,move]
  case arraySwapCow =>
    simp only [evalPureRhs,rhs,lookup,atom,Bind.bind,Option.bind_eq_some_iff] at run ⊢
    obtain ⟨x,hx,run⟩ := run
    cases x <;> try contradiction
    obtain ⟨y,hy,run⟩ := Option.bind_eq_some_iff.mp run
    cases y <;> try contradiction
    obtain ⟨z,hz,run⟩ := Option.bind_eq_some_iff.mp run
    cases z <;> try contradiction
    simp [hx,hy,hz,move]
    simp only at run
    split at run
    · next a b => cases run; simp [a,b,move,List.map_set]
    · next miss =>
      cases run
      split
      · next a b =>
        obtain ⟨_,ha,_⟩ := Option.map_eq_some_iff.mp a
        obtain ⟨_,hb,_⟩ := Option.map_eq_some_iff.mp b
        exact (miss _ _ ha hb).elim
      · simp [move]
  case arrayGet =>
    simp only [evalPureRhs,rhs,lookup,atom] at run ⊢
    split at run <;> try contradiction
    next es i h₁ h₂ =>
      simp only [h₁,h₂,Option.map_some,move,List.getElem?_map]
      cases get : es[i.toNat]? with
      | some y => rw [get] at run; cases run; rfl
      | none =>
        rw [get] at run
        obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp run
        simp [h,move]
  case arraySetCow =>
    simp only [evalPureRhs,rhs,lookup,atom] at run ⊢
    split at run <;> try contradiction
    next arr ix val =>
      simp only [arr,ix,val,Option.map_some,move,List.length_map]
      split <;> rename_i test <;> simp only [test,↓reduceIte] at run <;> cases run <;>
        simp [move]
  case atom =>
    simp only [evalPureRhs,rhs,atom] at run ⊢
    rw [run]; rfl
  case ctorBox | reuseCtor | returnFields | mkArray | mkPap =>
    simp only [evalPureRhs,rhs,atoms] at run ⊢
    obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp run
    simp [e,move]
  all_goals
    simp only [evalPureRhs,rhs,lookup,atom] at run ⊢
    split at run <;> try contradiction
    all_goals simp_all only [Option.map_some,move,List.getElem?_map,List.length_map]
    all_goals cases run; simp [move]

private theorem find (σ : Nat → Nat) (js : List PureJp) (j : Nat) :
    (js.map (jp σ)).find? (·.jpId == j) = (js.find? (·.jpId == j)).map (jp σ) := by
  induction js with
  | nil => rfl
  | cons q js ih =>
    simp only [List.map_cons,List.find?,show (jp σ q).jpId = q.jpId from rfl]
    cases q.jpId == j <;> first | rfl | exact ih

private theorem arm (σ : Nat → Nat) (v : PureVal) (as : List AnfAlt)
    (ok : Fixed σ (armPins as)) :
    findMatchingPureAlt (move σ v) (editArms σ as) =
      (findMatchingPureAlt v as).map (fun (ps,xs,e) => (ps,xs.map (move σ),edit σ e)) ∧
    ∀ a ∈ findMatchingPureAlt v as, Fixed σ (pins a.2.2) := by
  induction as with
  | nil => simp [editArms,findMatchingPureAlt]
  | cons a as ih =>
    cases a with
    | mk t sc ps b =>
      rw [armPins,pin_append] at ok
      have rest := ih ok.2
      cases sc <;> cases v <;>
        simp only [editArms,move,findMatchingPureAlt,List.length_map] at rest ⊢ <;> try exact rest
      all_goals split <;> first | exact rest | simp [ok.1]

private theorem exps (ih : Exps σ ds os n) (hr : Rights σ ds os n)
    (hc : Calls σ ds os n) : Exps σ ds os (n+1) := by
  intro ρ js e stack fix v run
  cases e <;> rw [pins.eq_def] at fix <;> try rw [pin_append] at fix
  case ret =>
    simp only [evalPureExp,edit,atom] at run ⊢
    rw [run]; rfl
  case tailCall => exact tail hc _ _ _ _ _ _ run
  case letVal x r b rep =>
    simp only [evalPureExp,edit] at run ⊢
    split at run <;> try contradiction
    next w get =>
      rw [hr _ _ fix.1 _ get]
      exact ih (ρ.bind x w) _ _ stack fix.2 _ run
  case jp j ps a b =>
    simp only [evalPureExp,edit] at run ⊢
    refine ih _ (⟨j,ps,ρ,a⟩ :: js) b ?_ fix.2 _ run
    intro q mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact fix.1
    · exact stack _ mem
  case jmp j as =>
    simp only [evalPureExp,edit,find,atoms] at run ⊢
    split at run <;> try contradiction
    next q ws get read =>
      split at run <;> try contradiction
      next len =>
        simp only [get,read,Option.map_some,jp,List.length_map,len,ite_true,many]
        exact ih _ _ _ stack (stack q (List.mem_of_find?_eq_some get)) _ run
  case cases x as d =>
    rw [edit.eq_def]; simp only [evalPureExp,lookup] at run ⊢
    split at run <;> try contradiction
    next y get =>
      obtain ⟨eq,valid⟩ := arm σ y as fix.1
      simp only [get,Option.map_some,eq]
      split at run
      · next ps vs b hit =>
        simp only [hit,Option.map_some,many]
        exact ih _ _ _ stack (valid _ hit) _ run
      · next miss =>
        rw [miss]
        cases d with
        | none => contradiction
        | some b => exact ih _ _ _ stack fix.2 _ run
  case ifScalar =>
    simp only [evalPureExp,edit,atom] at run ⊢
    split at run <;> try contradiction
    next get =>
      simp only [get,Option.map_some,move]
      split at run <;> simp_all only [↓reduceIte] <;>
        first | exact ih _ _ _ stack fix.1 _ run | exact ih _ _ _ stack fix.2 _ run
  case reset =>
    simp only [evalPureExp,edit,lookup] at run ⊢
    split at run <;> try contradiction
    next get =>
      split at run <;> try contradiction
      next len =>
        simp only [get,Option.map_some,move,List.length_map,len,ite_true,many]
        exact ih _ _ _ stack fix _ run
  all_goals
    rw [edit,evalPureExp]
    exact ih _ _ _ stack fix _ run

private theorem simulation (h : Placement σ ds os) (n : Nat) :
    Exps σ ds os n ∧ Rights σ ds os n ∧ Apps σ ds os n := by
  induction n with
  | zero =>
    exact ⟨by intro _ _ _ _ _ _ run; contradiction,
      by intro _ _ _ _ run; contradiction,by intro _ _ _ run; contradiction⟩
  | succ n ih =>
    have hc := calls h ih.1
    exact ⟨exps ih.1 ih.2.1 hc,rights h hc ih.2.2,apps hc ih.2.2⟩

/-- Underapplication, saturation, overapplication, and calls through
captured functions all retain the source budget. -/
theorem apply (h : Placement σ ds os) {f : PureVal}
    (run : evalPureApply n ds f xs = some v) :
    evalPureApply n os (move σ f) (xs.map (move σ)) = some (move σ v) :=
  (simulation h n).2.2 _ _ _ run

theorem entry (h : Placement σ ds os) {k : Nat}
    (run : evalPureModule n ⟨ds,k⟩ xs = some v) :
    evalPureModule n ⟨os,σ k⟩ (xs.map (move σ)) = some (move σ v) :=
  calls h (simulation h n).1 _ _ _ run

end Placement
end Sinter.Assurance.ClosureLink
