/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipStage

/-! Lexical scope permits a name to be bound twice. The linear
interpreter resolves a name to an owner before any field loan, and a
jump resumes its target in the environment of the jump site. Two
programs inside `PureScope` separate these conventions from the pure
evaluator. Each has a renamed twin that satisfies the full contract. -/
set_option autoImplicit false
set_option maxRecDepth 16384
namespace Sinter.Assurance.OwnershipBoundary
open Sinter.Perceus Sinter.Perceus.RcSound

variable {m : AnfModule} {xs : List PureVal} {v : PureVal} {r w : RcVal} {h g : RcHeap} {n : Nat}

/-- A stable execution has one answer. Every completed run returns it. -/
theorem unique (own : Owned m xs v r h) (run : evalRcModule n m xs = .ok (w,g)) :
    w = r ∧ g = h := by
  obtain ⟨b,stable⟩ := own.stable
  have top := stable b (Nat.le_refl b)
  rcases evalRcModule_prefix run b with e | e <;> rw [e] at top <;> cases top
  exact ⟨rfl,rfl⟩

/-- Only exhaustion can precede the answer. Any other fault is final. -/
theorem no_fault (own : Owned m xs v r h) {f : RcFault} (ne : f ≠ .outOfFuel) :
    evalRcModule n m xs ≠ .error f := by
  intro bad
  obtain ⟨b,stable⟩ := own.stable
  rcases evalRcModule_prefix (stable b (Nat.le_refl b)) n with e | e <;> rw [bad] at e <;> cases e
  exact ne rfl

/-- One completed run with a related and exact result is the entire
obligation for a call. Stability and safety at every fuel follow. -/
theorem owned_iff :
    (∃ r h, Owned m xs v r h) ↔
      ∃ n r h, evalRcModule n m xs = .ok (r,h) ∧ ValRel h r v ∧ Exact h r := by
  constructor
  · rintro ⟨r,h,own⟩
    obtain ⟨b,stable⟩ := own.stable
    exact ⟨b,r,h,stable b (Nat.le_refl b),own.value,own.exactCounts⟩
  · rintro ⟨n,r,h,run,rel,counts⟩
    exact ⟨r,h,Owned.of_run run rel counts⟩

theorem scalar_rel {a b : UInt64} (rel : ValRel h (.scalar a) (.scalar b)) : a = b := by
  cases rel
  rfl

theorem single_scope {d : AnfFunDecl} (nd : (d.params.map Prod.fst).Nodup)
    (ok : Syntax.body ⟨[d],0⟩ (d.params.map Prod.fst) [] d.body = true) : PureScope ⟨[d],0⟩ := by
  refine ⟨by simp,fun e he => ?_⟩
  obtain rfl := List.mem_singleton.mp he
  exact ⟨nd,ok⟩

/-- The matched field takes the name of a live owner. -/
def hidden : AnfModule :=
  ⟨[{name := "hidden", params := [(0,.borrowed),(1,.owned)],
     body := .cases 0 [.mk 1 false [1] (.ret (.var 1))] none}],0⟩

def distinct : AnfModule :=
  ⟨[{name := "distinct", params := [(0,.borrowed),(1,.owned)],
     body := .cases 0 [.mk 1 false [2] (.ret (.var 2))] none}],0⟩

def fieldArgs : List PureVal := [.ctor 1 [.scalar 7],.scalar 9]

local macro "#tooth " id:ident " : " t:term " := " prf:term : command =>
  `(theorem $id : $t := $prf)

/- The source reads the field. The linear lookup finds the owner 9
first, and no release separates the match from the arm. Renaming the
field alone restores the complete postcondition. -/
#tooth tooth_hidden_owner :
    PureScope hidden ∧ evalPureModule 4 hidden fieldArgs = some (.scalar 7) ∧
    (∃ g, evalRcModule 16 (perceusCompileModule hidden) fieldArgs = .ok (.scalar 9,g)) ∧
    (∀ r h, ¬ Owned (perceusCompileModule hidden) fieldArgs (.scalar 7) r h) ∧
    PureScope distinct ∧ evalPureModule 4 distinct fieldArgs = some (.scalar 7) ∧
    ∃ r h, Owned (perceusCompileModule distinct) fieldArgs (.scalar 7) r h := by
  have run : evalRcModule 16 (perceusCompileModule hidden) fieldArgs =
      .ok (.scalar 9,{cells := #[.free],freshAllocs := 1,freeCount := 1}) := rfl
  refine ⟨single_scope (by decide) rfl,rfl,⟨_,run⟩,fun r h own => ?_,
    single_scope (by decide) rfl,rfl,owned_of_checked (m := distinct) (k := 4) rfl rfl⟩
  obtain ⟨rfl,rfl⟩ := unique own run
  exact absurd (scalar_rel own.value) (by decide)

theorem hidden_owner_obstruction : ¬ PerceusRcHeapSound := by
  intro sound
  obtain ⟨scope,run,_,bad,_⟩ := tooth_hidden_owner
  obtain ⟨r,h,own⟩ := sound.insert scope run
  exact bad r h own

/-- No variable is bound twice. The inner join repeats an outer label. -/
def relabeled : AnfModule :=
  ⟨[{name := "relabeled", params := [(0,.owned)],
     body := .jp 0 [] (.ret (.scalar 1)) (.jp 1 [] (.jmp 0 [])
       (.jp 0 [] (.ret (.var 0)) (.jmp 1 [])))}],0⟩

def labeled : AnfModule :=
  ⟨[{name := "labeled", params := [(0,.owned)],
     body := .jp 0 [] (.ret (.scalar 1)) (.jp 1 [] (.jmp 0 [])
       (.jp 2 [] (.ret (.var 0)) (.jmp 1 [])))}],0⟩

/- Both evaluators select the most recent label at the jump. The
compiler read the capture set of the first one, so the parameter has
already been released. The frontend renamer keeps join labels. -/
#tooth tooth_repeated_label :
    PureScope relabeled ∧ (∀ d ∈ relabeled.funcs, NoShadowDecl d = true) ∧
    evalPureModule 6 relabeled [.scalar 5] = some (.scalar 5) ∧
    evalRcModule 8 (perceusCompileModule relabeled) [.scalar 5] = .error (.unboundVar 0) ∧
    (∀ r h, ¬ Owned (perceusCompileModule relabeled) [.scalar 5] (.scalar 5) r h) ∧
    (∃ x, evalRcModule 8 (perceusCompileModule (freshenModule relabeled)) [.scalar 5] =
      .error (.unboundVar x)) ∧
    PureScope labeled ∧ evalPureModule 6 labeled [.scalar 5] = some (.scalar 1) ∧
    ∃ r h, Owned (perceusCompileModule labeled) [.scalar 5] (.scalar 1) r h := by
  have run : evalRcModule 8 (perceusCompileModule relabeled) [.scalar 5] =
      .error (.unboundVar 0) := rfl
  refine ⟨single_scope (by decide) rfl,?_,rfl,run,fun r h own => ?_,⟨_,rfl⟩,
    single_scope (by decide) rfl,rfl,owned_of_checked (m := labeled) (k := 6) rfl rfl⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
      BitSet.contains_empty]
  · exact no_fault own (by decide) run

/-- Distinct variable binders, as supplied by the frontend renamer, do
not repair the contract. Join labels need the same discipline. -/
theorem repeated_label_obstruction :
    ¬ (∀ {p xs v k}, PureScope p → (∀ d ∈ p.funcs, NoShadowDecl d = true) →
        evalPureModule k p xs = some v → ∃ r h, Owned (perceusCompileModule p) xs v r h) := by
  intro sound
  obtain ⟨scope,clean,run,_,bad,_⟩ := tooth_repeated_label
  obtain ⟨r,h,own⟩ := sound scope clean run
  exact bad r h own

theorem live_of_rel {a : Nat} {p : PureVal} (rel : ValRel h (.ptr a) p) :
    ∃ k pl, h.getCell a = .live k pl := by
  cases rel <;> exact ⟨_,_,by assumption⟩

/-- Straight-line code with distinct names. The first payload lane is
read before the snapshot is released as an ordinary owner. -/
def lane : AnfModule :=
  ⟨[{name := "lane", params := [(0,.owned)],
     body := .letVal 1 (.returnFields 3 [.var 0,.scalar 4])
       (.letVal 2 (.readResult 1 (some 0) false) (.ret (.var 2)))}],0⟩

def boxed : AnfModule :=
  ⟨[{name := "boxed", params := [(0,.owned)],
     body := .letVal 1 (.ctorBox 3 [.var 0,.scalar 4])
       (.letVal 2 (.projField 1 0) (.ret (.var 2)))}],0⟩

/- A lane read transfers its payload and leaves the snapshot in place
unless it is the last one. The inserted release then frees the payload
that the function returns. An ordinary constructor has a retained
projection instead. -/
#tooth tooth_result_lane :
    PureScope lane ∧ (∀ d ∈ lane.funcs, NoShadowDecl d = true ∧ ∀ j, jumpsTo j d.body = false) ∧
    evalPureModule 8 lane [.ctor 4 []] = some (.ctor 4 []) ∧
    evalRcModule 16 (perceusCompileModule lane) [.ctor 4 []] =
      .ok (.ptr 0,{cells := #[.free,.free],freshAllocs := 1,freeCount := 2}) ∧
    (∀ r h, ¬ Owned (perceusCompileModule lane) [.ctor 4 []] (.ctor 4 []) r h) ∧
    PureScope boxed ∧ evalPureModule 8 boxed [.ctor 4 []] = some (.ctor 4 []) ∧
    ∃ r h, Owned (perceusCompileModule boxed) [.ctor 4 []] (.ctor 4 []) r h := by
  have run : evalRcModule 16 (perceusCompileModule lane) [.ctor 4 []] =
      .ok (.ptr 0,{cells := #[.free,.free],freshAllocs := 1,freeCount := 2}) := rfl
  refine ⟨single_scope (by decide) rfl,?_,rfl,run,fun r h own => ?_,
    single_scope (by decide) rfl,rfl,owned_of_checked (m := boxed) (k := 8) rfl rfl⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨?_,fun j => by simp [jumpsTo]⟩
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
      BitSet.contains_empty,BitSet.contains_insert]
  · obtain ⟨hr,hh⟩ := unique own run
    subst hr hh
    obtain ⟨k,pl,cell⟩ := live_of_rel own.value
    exact HeapCell.noConfusion cell

/-- Distinct binders and the absence of joins still admit a program
outside the worker protocol for result lanes. -/
theorem result_lane_obstruction :
    ¬ (∀ {p xs v k}, PureScope p →
        (∀ d ∈ p.funcs, NoShadowDecl d = true ∧ ∀ j, jumpsTo j d.body = false) →
        evalPureModule k p xs = some v → ∃ r h, Owned (perceusCompileModule p) xs v r h) := by
  intro sound
  obtain ⟨scope,clean,run,_,bad,_⟩ := tooth_result_lane
  obtain ⟨r,h,own⟩ := sound scope clean run
  exact bad r h own

end Sinter.Assurance.OwnershipBoundary
