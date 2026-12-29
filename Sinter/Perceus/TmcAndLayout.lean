/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Scalar

/-! Physical constructor order, and selection of the destination-passing
    loop after Perceus has made ownership and shell reuse explicit. -/
set_option autoImplicit false

namespace Sinter.Perceus
open Sinter.Ir

private theorem partition_perm {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter (fun x => !p x) ++ xs.filter p).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases hx : p x
    · simpa [List.filter_cons, hx] using ih.cons x
    · simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      exact List.perm_middle.trans (ih.cons x)

/-- Every original index occurs exactly once, with projection as a left
    inverse. This applies equally to payloads and alternative binders. -/
theorem permuteCtorFields_sound (raw : List Bool) :
    (permuteCtorFields raw).Perm (List.range raw.length) ∧
    (permuteCtorFields raw).Nodup ∧
    ∀ i, i < raw.length → (permuteCtorFields raw)[physicalField raw i]? = some i := by
  have hp : (permuteCtorFields raw).Perm (List.range raw.length) :=
    partition_perm (fun i : Nat => raw[i]?.getD false) _
  refine ⟨hp, hp.nodup_iff.mpr List.nodup_range, ?_⟩
  intro i hi
  have hm := hp.mem_iff.mpr (List.mem_range.mpr hi)
  unfold physicalField
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hm), List.getElem_idxOf]

theorem orderFields_project {α : Type} [Inhabited α] (raw : List Bool) (xs : List α)
    (len : xs.length = raw.length) (i : Nat) (hi : i < xs.length) :
    (orderFields raw xs)[physicalField raw i]? = xs[i]? := by
  rw [orderFields, List.getElem?_map, (permuteCtorFields_sound raw).2.2 i (len ▸ hi)]
  simp [List.getElem?_eq_getElem hi]

#trjitt_verify_axioms permuteCtorFields_sound
#trjitt_verify_axioms orderFields_project

namespace Tmc

/- `none` refuses the entire procedure. `some false` means that the path
   has no recursive constructor. This prevents an accidental partial
   transformation leaving one growing recursive edge. -/
mutual
private def inspect (f arity : Nat) (l : FieldLayout) : AnfExp → Option Bool
  | .letVal r (.directCall g args) body =>
    if g == f then
      if args.length == arity && (tmcSite? l r body).isSome then some true else none
    else inspect f arity l body
  | .letVal _ (.mkPap g ..) body =>
    if g == f then none else inspect f arity l body
  | .letVal _ _ body | .dup _ body | .drop _ body | .reset _ _ _ _ body | .dropReuse _ body =>
    inspect f arity l body
  | .ifScalar _ a b | .jp _ _ a b =>
    (· || ·) <$> inspect f arity l a <*> inspect f arity l b
  | .cases _ alts d =>
    (· || ·) <$> inspectAlts f arity l alts <*> (match d with
      | none => some false | some b => inspect f arity l b)
  | .tailCall g args => if g == f && args.length == arity then some false else none
  | .ret _ | .jmp .. => some false

private def inspectAlts (f arity : Nat) (l : FieldLayout) : List AnfAlt → Option Bool
  | [] => some false
  | .mk _ _ _ b :: rest =>
    (· || ·) <$> inspect f arity l b <*> inspectAlts f arity l rest
end

def eligible (f : Nat) (d : AnfFunDecl) : Bool :=
  d.params.length ≤ 252 && !d.layout.wideResult &&
    inspect f d.params.length d.layout d.body == some true

/-- Keep the checked pure/RC pair intact. Fuse eligible sites while
    lowering to SSA, before AEGraph and native register allocation. -/
def lower (rc : AnfModule) (rt : Array SinterFunc) : SinterModule :=
  lowerAnfToSinterModule rc rt 512 Scalar.fuse eligible

end Tmc

/-! ## Semantics of the constructor spine

A frame represents all the nonrecursive arguments at a selected site.
They may themselves be arbitrary trees. Logical addresses name successive
private allocations, including detached and reinitialized reuse shells.
No assumption about the numerical order of physical heap offsets is needed.
-/
namespace Tmc

structure Frame where
  tag : UInt16
  before : List PureVal
  after : List PureVal

def Frame.plug (f : Frame) (v : PureVal) : PureVal :=
  .ctor f.tag (f.before ++ v :: f.after)

def direct (base : PureVal) : List Frame → PureVal
  | [] => base
  | f :: fs => f.plug (direct base fs)

inductive Link where
  | empty
  | value (v : PureVal)
  | ptr (addr : Nat)

structure Cell where
  rc : UInt32
  frame : Frame
  hole : Link

abbrev Store := Nat → Option Cell

def put (h : Store) (p : Nat) (c : Cell) : Store :=
  fun q => if q = p then some c else h q

def fill (h : Store) (p : Nat) (v : Link) : Option Store := do
  let c ← h p
  if c.rc == 1 then some (put h p { c with hole := v }) else none

/-- Allocate in forward order. Each step patches the previous pending
    slot and tail-transfers to the new one, just as the SSA loop does. -/
def worker (base : PureVal) : List Frame → Store → Nat → Option Store
  | [], h, p => fill h p (.value base)
  | g :: gs, h, p => do
    let h₁ := put h (p+1) ⟨1, g, .empty⟩
    let h₂ ← fill h₁ p (.ptr (p+1))
    worker base gs h₂ (p+1)

def readSpine (h : Store) : Nat → Nat → Option PureVal
  | 0, _ => none
  | n+1, p => do
    let c ← h p
    match c.hole with
    | .empty => none
    | .value x => return c.frame.plug x
    | .ptr q => return c.frame.plug (← readSpine h n q)

private theorem worker_correct (base : PureVal) (fs : List Frame) (f : Frame)
    (h : Store) (p : Nat) (privateCell : h p = some ⟨1,f,.empty⟩)
    (fresh : ∀ q, p < q → h q = none) :
    ∃ h', worker base fs h p = some h' ∧
      readSpine h' (fs.length+1) p = some (direct base (f :: fs)) ∧
      ∀ q, q < p → h' q = h q := by
  induction fs generalizing h p f with
  | nil =>
    refine ⟨put h p ⟨1,f,.value base⟩, ?_, ?_, ?_⟩
    · simp [worker, fill, privateCell]
    · simp [readSpine, put, direct]
    · intro q lt
      simp [put, Nat.ne_of_lt lt]
  | cons g gs ih =>
    let h₁ := put h (p+1) ⟨1,g,.empty⟩
    let h₂ := put h₁ p ⟨1,f,.ptr (p+1)⟩
    have step : fill h₁ p (.ptr (p+1)) = some h₂ := by
      have hp : h₁ p = h p := by simp [h₁, put]
      simp [fill, hp, privateCell, h₂]
    have next : h₂ (p+1) = some ⟨1,g,.empty⟩ := by simp [h₂,h₁,put]
    have tail : ∀ q, p+1 < q → h₂ q = none := by
      intro q hq
      simp [h₂,h₁,put, show q ≠ p by omega, show q ≠ p+1 by omega, fresh q (by omega)]
    obtain ⟨out,run,rd,keep⟩ := ih g h₂ (p+1) next tail
    refine ⟨out, ?_, ?_, ?_⟩
    · change (fill h₁ p (.ptr (p+1)) >>= fun h' => worker base gs h' (p+1)) = _
      rw [step]
      exact run
    · have here : out p = some ⟨1,f,.ptr (p+1)⟩ := by
        rw [keep p (by omega)]
        simp [h₂,put]
      rw [List.length_cons, readSpine, here]
      simp [rd, direct]
    · intro q hq
      rw [keep q (by omega)]
      simp [h₂,h₁,put, show q ≠ p by omega, show q ≠ p+1 by omega]

end Tmc

open Tmc in
/-- Direct recursive construction agrees with the forward stores for
    arbitrary nonempty list/tree spines. All older cells are unchanged. -/
theorem tmc_destination_passing_sound (base : PureVal) (f : Frame) (fs : List Frame)
    (h : Store) (p : Nat) (fresh : ∀ q, p ≤ q → h q = none) :
    ∃ out, worker base fs (put h p ⟨1,f,.empty⟩) p = some out ∧
      readSpine out (fs.length+1) p = some (direct base (f :: fs)) ∧
      ∀ q, q < p → out q = h q := by
  obtain ⟨out,run,rd,keep⟩ := worker_correct base fs f (put h p ⟨1,f,.empty⟩) p
    (by simp [put]) (by
      intro q lt
      simp [put, Nat.ne_of_gt lt, fresh q (Nat.le_of_lt lt)])
  exact ⟨out,run,rd,fun q lt => (keep q lt).trans (by simp [put,Nat.ne_of_lt lt])⟩

#trjitt_verify_axioms tmc_destination_passing_sound

end Sinter.Perceus
