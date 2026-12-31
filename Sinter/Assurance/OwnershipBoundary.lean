/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipScope
import Sinter.Assurance.FrontendScope
import Sinter.Assurance.LinkedOwnership

/-! Lexical scope permits a name to be bound twice. The linear
interpreter resolves a name to an owner before any field loan, and a
jump resumes its target in the environment of the jump site. The
first two failures are in the lexical domain before hygiene. The third
uses a field transfer without a multiple-result producer. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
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

/-- Checking the remaining tables requires one exact RC result. The
covered tables and the quantification over all other budgets disappear. -/
theorem insert_remaining : PerceusRcHeapSound ↔
    ∀ {p xs v k}, PureScope p → ResultSources p →
      ¬ ((∀ d ∈ p.funcs, d.signature.returns = none) ∧
          ∀ d ∈ p.funcs, Ownership.Covered p.funcs d) →
      evalPureModule k p xs = some v →
      ∃ n r h, evalRcModule n (perceusCompileModule p) xs = .ok (r,h) ∧ ValRel h r v ∧ Exact h r := by
  constructor
  · intro sound p args result fuel scope lanes _ run
    exact owned_iff.mp (sound.insert scope lanes run)
  · intro rest
    constructor
    intro p args result fuel scope lanes run
    by_cases hit : (∀ d ∈ p.funcs, d.signature.returns = none) ∧
        ∀ d ∈ p.funcs, Ownership.Covered p.funcs d
    · exact Ownership.insert scope hit.1 hit.2 run
    exact owned_iff.mpr (rest scope lanes hit run)

/-- Apply the source rules to the frontend's actual freshening pass.
The input evaluator runs on the raw declaration table at the same fuel. -/
theorem freshen_insert {p : AnfModule} {k : Nat}
    (valid : p.entryFunc < p.funcs.length) (bodies : Erasure.bodies p = true)
    (abi : ScalarABI (freshenModule p))
    (src : ∀ d ∈ (freshenModule p).funcs, Ownership.Covered (freshenModule p).funcs d)
    (run : evalPureModule k p xs = some v) :
    ∃ r h, Owned (perceusCompileModule (freshenModule p)) xs v r h :=
  Ownership.insert_scalar ⟨Erasure.fresh_scope valid bodies,abi⟩ src
    ((freshenModule_evalPure_eq p k xs).trans run)

theorem scalar_rel {a b : UInt64} (rel : ValRel h (.scalar a) (.scalar b)) : a = b := by
  cases rel
  rfl

theorem single_lexical {d : AnfFunDecl} (nd : (d.params.map Prod.fst).Nodup)
    (ok : Syntax.body ⟨[d],0⟩ (d.params.map Prod.fst) [] d.body false = true) : LexicalScope ⟨[d],0⟩ := by
  refine ⟨by simp,fun e he => ?_⟩
  obtain rfl := List.mem_singleton.mp he
  exact ⟨nd,ok⟩

theorem single_scope {d : AnfFunDecl} (fresh : NoShadowDecl d = true)
    (ok : Syntax.body ⟨[d],0⟩ (d.params.map Prod.fst) [] d.body = true) : PureScope ⟨[d],0⟩ := by
  refine ⟨by simp,fun e he => ?_⟩
  obtain rfl := List.mem_singleton.mp he
  exact ⟨fresh,ok⟩

local macro "fresh_names" : tactic =>
  `(tactic| simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
      AlphaHygiene.scanArms,AlphaHygiene.scanDefault,BitSet.contains_empty,BitSet.contains_insert])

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
    LexicalScope hidden ∧ evalPureModule 4 hidden fieldArgs = some (.scalar 7) ∧
    (∃ g, evalRcModule 16 (perceusCompileModule hidden) fieldArgs = .ok (.scalar 9,g)) ∧
    (∀ r h, ¬ Owned (perceusCompileModule hidden) fieldArgs (.scalar 7) r h) ∧
    PureScope distinct ∧ evalPureModule 4 distinct fieldArgs = some (.scalar 7) ∧
    ∃ r h, Owned (perceusCompileModule distinct) fieldArgs (.scalar 7) r h := by
  have run : evalRcModule 16 (perceusCompileModule hidden) fieldArgs =
      .ok (.scalar 9,{cells := #[.free],freshAllocs := 1,freeCount := 1}) := rfl
  refine ⟨single_lexical (by decide) rfl,rfl,⟨_,run⟩,fun r h own => ?_,
    single_scope (by fresh_names) rfl,rfl,owned_of_checked (m := distinct) (k := 4) rfl rfl⟩
  obtain ⟨rfl,rfl⟩ := unique own run
  exact absurd (scalar_rel own.value) (by decide)

theorem hidden_owner_obstruction :
    ¬ (∀ {p xs v k}, LexicalScope p → evalPureModule k p xs = some v →
      ∃ r h, Owned (perceusCompileModule p) xs v r h) := by
  intro sound
  obtain ⟨scope,run,_,bad,_⟩ := tooth_hidden_owner
  obtain ⟨r,h,own⟩ := sound scope run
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
    LexicalScope relabeled ∧ (∀ d ∈ relabeled.funcs, NoShadowDecl d = true) ∧
    evalPureModule 6 relabeled [.scalar 5] = some (.scalar 5) ∧
    evalRcModule 8 (perceusCompileModule relabeled) [.scalar 5] = .error (.unboundVar 0) ∧
    (∀ r h, ¬ Owned (perceusCompileModule relabeled) [.scalar 5] (.scalar 5) r h) ∧
    (∃ x, evalRcModule 8 (perceusCompileModule (freshenModule relabeled)) [.scalar 5] =
      .error (.unboundVar x)) ∧
    PureScope labeled ∧ evalPureModule 6 labeled [.scalar 5] = some (.scalar 1) ∧
    ∃ r h, Owned (perceusCompileModule labeled) [.scalar 5] (.scalar 1) r h := by
  have run : evalRcModule 8 (perceusCompileModule relabeled) [.scalar 5] =
      .error (.unboundVar 0) := rfl
  refine ⟨single_lexical (by decide) rfl,?_,rfl,run,fun r h own => ?_,⟨_,rfl⟩,
    single_scope (by fresh_names) rfl,rfl,owned_of_checked (m := labeled) (k := 6) rfl rfl⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
      BitSet.contains_empty]
  · exact no_fault own (by decide) run

/-- Distinct variable binders, as supplied by the frontend renamer, do
not repair the contract. Join labels need the same discipline. -/
theorem repeated_label_obstruction :
    ¬ (∀ {p xs v k}, LexicalScope p → (∀ d ∈ p.funcs, NoShadowDecl d = true) →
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
  refine ⟨single_scope (by fresh_names) rfl,?_,rfl,run,fun r h own => ?_,
    single_scope (by fresh_names) rfl,rfl,owned_of_checked (m := boxed) (k := 8) rfl rfl⟩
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

/- The renamed control is produced by the actual frontend pass. Even
the pure fuel stays the same. A label collision needs its own check. -/
#tooth tooth_domains :
    ¬ PureScope hidden ∧ ¬ PureScope relabeled ∧ ¬ ResultSources lane ∧
    PureScope (freshenModule hidden) ∧
    evalPureModule 4 (freshenModule hidden) fieldArgs = some (.scalar 7) ∧
    ∃ r h, Owned (perceusCompileModule (freshenModule hidden)) fieldArgs (.scalar 7) r h := by
  refine ⟨?_,?_,?_,Erasure.fresh_scope (by decide) rfl,?_,?_⟩
  · intro wf
    have bad := (wf.2 _ (List.mem_cons_self ..)).1
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
      AlphaHygiene.scanArms,BitSet.contains_empty,BitSet.contains_insert] at bad
  · intro wf
    have bad := (wf.2 _ (List.mem_cons_self ..)).2
    exact Bool.noConfusion (show false = true from bad)
  · intro ok
    exact Bool.noConfusion (show false = true from ok _ (List.mem_cons_self ..))
  · rw [freshenModule_evalPure_eq]; rfl
  · refine freshen_insert (p := hidden) (k := 4) (by decide) rfl rfl ?_ rfl
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    refine .inl ?_
    change Ownership.Program (.cases 0 [.mk 1 false [4] (.ret (.var 4))] none)
    exact .select (.cons (by simp [atomTouchesVar]) .nil)

/-- The callee declares a multi-result shape and returns an ordinary
value. Lexical scope does not relate a signature to its body. -/
def shaped (declared : Option ResultShape) : AnfModule :=
  ⟨[{name := "callee", params := [(0,.owned)], body := .ret (.var 0),
     signature := {returns := declared}},
    {name := "caller", params := [(1,.owned)],
     body := .letVal 2 (.directCall 0 [.var 1]) (.ret (.scalar 0))}],1⟩

theorem shaped_scope (declared : Option ResultShape) : PureScope (shaped declared) := by
  refine ⟨Nat.succ_lt_succ (Nat.zero_lt_succ _),fun d hd => ?_⟩
  simp only [shaped,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · exact ⟨by fresh_names,rfl⟩
  · exact ⟨by fresh_names,rfl⟩

/- The caller of a worker binds a snapshot that has no shell to release.
An ordinary result bound under that convention keeps its owner forever.
With no declared shape the same two bodies release it. -/
#tooth tooth_declared_shape :
    PureScope (shaped (some default)) ∧ ¬ ResultSources (shaped (some default)) ∧
    (∀ d ∈ (shaped (some default)).funcs,
      NoShadowDecl d = true ∧ ∀ j, jumpsTo j d.body = false) ∧
    evalPureModule 8 (shaped (some default)) [.ctor 4 []] = some (.scalar 0) ∧
    evalRcModule 16 (perceusCompileModule (shaped (some default))) [.ctor 4 []] =
      .ok (.scalar 0,{cells := #[.live 1 (.ctor 4 [])],freshAllocs := 1}) ∧
    (∀ r h, ¬ Owned (perceusCompileModule (shaped (some default))) [.ctor 4 []] (.scalar 0) r h) ∧
    evalPureModule 8 (shaped none) [.ctor 4 []] = some (.scalar 0) ∧
    ∃ r h, Owned (perceusCompileModule (shaped none)) [.ctor 4 []] (.scalar 0) r h := by
  have run : evalRcModule 16 (perceusCompileModule (shaped (some default))) [.ctor 4 []] =
      .ok (.scalar 0,{cells := #[.live 1 (.ctor 4 [])],freshAllocs := 1}) := rfl
  refine ⟨shaped_scope _,?_,?_,rfl,run,fun r h own => ?_,rfl,?_⟩
  · intro src
    exact Bool.noConfusion (show false = true from src _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · intro d hd
    simp only [shaped,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl <;> refine ⟨?_,fun j => by simp [jumpsTo]⟩ <;>
      simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
        BitSet.contains_empty,BitSet.contains_insert]
  · obtain ⟨hr,hh⟩ := unique own run
    subst hr hh
    have leak : (1 : Nat) = 0 := own.exactCounts.counts 0
    contradiction

  · refine Ownership.insert_scalar (p := shaped none) (k := 8) ⟨shaped_scope _,rfl⟩ ?_ rfl
    intro d hd
    simp only [shaped,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    · exact .inl (.ret _)
    · exact .inl (.call (.ret _))

/-- A scalar observation consumes the owned operand. The low word of
a multi-limb natural need not identify the input. -/
def low : AnfModule :=
  ⟨[{name := "low",params := [],body := .letVal 0 (.runtimeCall (.numeric .low) [.scalar 7]) (.ret (.var 0))}],0⟩

#tooth tooth_low :
    PureWf low ∧ evalPureModule 4 low [] = some (.scalar 7) ∧
    evalRcModule 8 (perceusCompileModule low) [] = .ok (.scalar 7,{}) ∧
    (∃ r h, Owned (perceusCompileModule low) [] (.scalar 7) r h) ∧
    (RuntimeOp.numeric .low).evalPure (some [.nat (2^128+7)]) = some (.scalar 7) ∧
    (RuntimeOp.numeric .eq).evalPure (some [.nat (2^128+7),.nat 7]) = some (.scalar 0) := by
  have wf : PureWf low := ⟨single_scope (by fresh_names) rfl,rfl⟩
  refine ⟨wf,rfl,rfl,?_,RuntimeOp.numeric_low (2^128+7),?_⟩
  · refine Ownership.insert_scalar (k := 4) wf ?_ rfl
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact .inl (.bind (.numeric _ _) (.ret _))
  · rw [RuntimeOp.numeric_eq, ite_eq_right (by decide)]

def emptyArray (r : AnfRhs) : AnfModule :=
  ⟨[{name := "empty",params := [],body := .letVal 0 r (.ret (.var 0))}],0⟩

def reserveAt (k : Nat) (cap : UInt64) :=
  emptyArray (.runtimeCall (.flat k .reserve) [.scalar cap])

def reserve := reserveAt 1 0

/-- Capacity and stride do not contribute any initialized fields. The
    compiled call owns exactly the fresh empty array at address zero. -/
theorem reserve_owned (k : Nat) (cap : UInt64) (width : 1 ≤ k ∧ k ≤ 8) :
    Owned (perceusCompileModule (reserveAt k cap)) [] (.array []) (.ptr 0)
      {cells := #[.live 1 (.array [])],freshAllocs := 1} := by
  have wf : PureWf (reserveAt k cap) := by
    refine ⟨single_scope (by fresh_names) rfl,?_⟩
    simp [ScalarABI,reserveAt,emptyArray,scalarDecl,Syntax.results,Syntax.resultOp,
      Syntax.runtimeShape,width.1,width.2]
    exact ⟨rfl,rfl⟩
  have src : evalPureModule 4 (reserveAt k cap) [] = some (.array []) := by
    change (match (RuntimeOp.flat k .reserve).evalPure (some [.scalar cap]) with
      | some v => some v | none => none) = _
    simp [RuntimeOp.evalPure,width,FlatOp.eval]
  have run : evalRcModule 8 (perceusCompileModule (reserveAt k cap)) [] =
      .ok (.ptr 0,{cells := #[.live 1 (.array [])],freshAllocs := 1}) := by
    let ds := (perceusCompileModule (reserveAt k cap)).funcs
    change (do
      let (v,g,z) ← evalRcRhs 7 ds {} {} (.runtimeCall (.flat k .reserve) [.scalar cap])
      evalRcExp 7 ds g (z.bindOwned 0 v) [] (.ret (.var 0))) = _
    rw [evalRcRhs,ite_eq_left width]
    rfl
  obtain ⟨r,h,own⟩ := Ownership.insert_scalar wf (by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact .inl (.bind (.flatReserve _ _ width) (.ret _))) src
  obtain ⟨rfl,rfl⟩ := unique own run
  exact own

/- The validated flat reserve and ordinary empty array both return a
single live shell. -/
open Ir in
#tooth tooth_reserve :
    PureWf reserve ∧ checkModuleWf (linked (perceusCompileModule reserve)) = true ∧
    evalPureModule 4 reserve [] = some (.array []) ∧
    evalRcModule 8 (perceusCompileModule reserve) [] =
      .ok (.ptr 0,{cells := #[.live 1 (.array [])],freshAllocs := 1}) ∧
    (∃ r h, Owned (perceusCompileModule reserve) [] (.array []) r h) ∧
    PureWf (emptyArray (.mkArray [])) ∧
    evalPureModule 4 (emptyArray (.mkArray [])) [] = some (.array []) ∧
    ∃ r h, Owned (perceusCompileModule (emptyArray (.mkArray []))) [] (.array []) r h := by
  have wf : PureWf (emptyArray (.mkArray [])) := ⟨single_scope (by fresh_names) rfl,rfl⟩
  refine ⟨⟨single_scope (by fresh_names) rfl,rfl⟩,?_,rfl,rfl,
    ⟨_,_,reserve_owned 1 0 (by decide)⟩,wf,rfl,?_⟩
  · rw [linked_wf_suffix]; witness_refl
  · refine Ownership.insert_scalar (k := 4) wf ?_ rfl
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact .inl (.bind (.array _) (.ret _))

/-- Read a capacity twice and release both unused allocations. -/
def readCapacity : AnfModule :=
  ⟨[{name := "capacity",params := [(0,.owned)],
     body := .letVal 1 (.runtimeCall (.flat 8 .reserve) [.var 0])
       (.letVal 2 (.arrayReserve (.var 0)) (.ret (.var 0)))}],0⟩

#tooth tooth_reserve_borrow :
    ∀ cap : UInt64, evalRcModule 8 (perceusCompileModule readCapacity) [.scalar cap] =
      .ok (.scalar cap,{cells := #[.free,.free],freshAllocs := 2,freeCount := 2}) ∧
    ∃ r h, Owned (perceusCompileModule readCapacity) [.scalar cap] (.scalar cap) r h := by
  intro cap
  have wf : PureWf readCapacity := ⟨single_scope (by fresh_names) rfl,rfl⟩
  refine ⟨rfl,Ownership.insert_scalar (k := 4) wf ?_ rfl⟩
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  exact .inl (.bind (.flatReserve _ _ (by decide)) (.bind (.reserve _) (.ret _)))

#tooth tooth_reserve_malformed :
    evalPureModule 4 (reserveAt 0 1) [] = none ∧
    evalRcModule 8 (perceusCompileModule (reserveAt 0 1)) [] = .error .typeMismatch ∧
    evalPureModule 4 (reserveAt 9 1) [] = none ∧
    evalRcModule 8 (perceusCompileModule (reserveAt 9 1)) [] = .error .typeMismatch ∧
    evalRcRhs 1 [] {} {} (.runtimeCall (.flat 1 .reserve) []) = .error .typeMismatch ∧
    evalRcRhs 1 [] {} {} (.runtimeCall (.flat 1 .reserve) [.scalar 1,.scalar 2]) =
      .error .typeMismatch ∧
    evalPureModule 4 readCapacity [.array []] = none ∧
    evalRcModule 8 (perceusCompileModule readCapacity) [.array []] = .error .typeMismatch :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Sinter.Assurance.OwnershipBoundary
