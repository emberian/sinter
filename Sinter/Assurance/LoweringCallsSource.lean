/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringCallsGraph

/-! Closed ordinary-call graphs before ownership insertion. Each
comparison uses two results, inducing explicit drops in the RC body. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

namespace Sinter.Assurance.Lowering.Calls
open Ir Perceus Perceus.RcSound Cert Cert.LogicalRelation Sinter.Runtime

def compare (name : String) (i j : Nat) : AnfFunDecl :=
  {name,params := [],signature := .scalars [] true
   body := .letVal 0 (.directCall i []) (.letVal 1 (.directCall j [])
     (.letVal 2 (.prim .eq (.var 0) (.var 1)) (.ret (.var 2))))}

inductive Decl (n : Nat) : AnfFunDecl → Prop where
  | literal (name : String) (x : UInt64) : x.toNat < 2^63 → Decl n (leaf name x)
  | test (name : String) (i j : Nat) : i < n → j < n → Decl n (compare name i j)

def Source (p : AnfModule) : Prop :=
  p.entryFunc < p.funcs.length ∧ ∀ d ∈ p.funcs, Decl p.funcs.length d

variable {p : AnfModule} {d : AnfFunDecl} {i : Nat}

private theorem Source.target (src : Source p) (valid : i < p.funcs.length) :
    ∃ u, p.funcs[i]? = some u ∧ u.params = [] ∧ u.signature.returns = none := by
  refine ⟨_,List.getElem?_eq_getElem valid,?_⟩
  have headers (d : AnfFunDecl) (hd : d ∈ p.funcs) : d.params = [] ∧ d.signature.returns = none := by
    cases src.2 d hd <;> exact ⟨rfl,rfl⟩
  exact headers _ (List.getElem_mem valid)

private theorem Source.arity (src : Source p) (valid : i < p.funcs.length) :
    Syntax.arity p i 0 = true := by
  obtain ⟨u,h,params,_⟩ := src.target valid
  simp [Syntax.arity,h,params]

theorem Source.wf (src : Source p) : PureWf p := by
  refine ⟨⟨src.1,?_⟩,List.all_eq_true.mpr ?_⟩
  · intro d hd
    cases src.2 d hd with
    | literal => exact ⟨rfl,rfl⟩
    | test name i j hi hj =>
      constructor
      · simp [compare,NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.mark,
          AlphaHygiene.scan,BitSet.contains_empty,BitSet.contains_insert]
      · change ((Syntax.arity p i 0 && true) && ((Syntax.arity p j 0 && true) && true)) = true
        rw [src.arity hi,src.arity hj]
        rfl
  · intro d hd
    cases src.2 d hd <;> rfl

private theorem inserted (src : Source p) (name : String) {j : Nat}
    (hi : i < p.funcs.length) (hj : j < p.funcs.length) :
    perceusCompileDecl p.funcs (compare name i j) = node name i j := by
  obtain ⟨a,fa,pa,ra⟩ := src.target hi
  obtain ⟨b,fb,pb,rb⟩ := src.target hj
  let body := (compare name i j).body
  let out := elabLive false (255+1) (fun i => p.funcs[i]?) {} {} [] 1000 (.build body) body
  change {compare name i j with body := out.1, nextFreshId := out.2} = _
  unfold out body compare
  simp only [elabLive,fa,fb,pa,pb,Option.any_some,ra,rb]
  witness_refl

theorem Source.graph (src : Source p) : Graph (perceusCompileModule p) := by
  refine ⟨fun _ => True,trivial,?_⟩
  intro i d _ get
  simp only [perceusCompileModule,compileDeclsIndexed_eq,List.getElem?_map] at get
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp get
  cases src.2 u (List.mem_of_getElem? hu) with
  | literal name x h => exact .literal name x h
  | test name i j a b => rw [inserted src name a b]; exact .compare name i j trivial trivial

theorem Source.fits (src : Source p) (room : runtimeFuncs.size + p.funcs.length + 1 ≤ 65535) :
    TableFits (perceusCompileModule p) := by
  apply tableFits_no_apply
  · simp only [LowerM.modHasApplyN,perceusCompileModule,compileDeclsIndexed_eq,List.any_eq_false,List.forall_mem_map]
    intro d hd bad
    cases src.2 d hd with
    | literal => contradiction
    | test name i j a b => rw [inserted src name a b] at bad; contradiction
  · simpa only [perceusCompileModule,compileDeclsIndexed_eq,List.length_map] using room

theorem Source.lower (src : Source p) (fit : TableFits (perceusCompileModule p))
    {k : Nat} {v : PureVal} {args : AbiWords} {w : World}
    (run : evalPureModule k p [] = some v) (packed : ScalarArgs [] args w) :
    ∃ rv h, Owned (perceusCompileModule p) [] v rv h ∧
      ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.exec (image p) ∧
        r.exec (optimized (perceusCompileModule p)) ∧ r.safe (image p) ∧ r.decoded rv h := by
  have check : ∀ d ∈ p.funcs, checkDecl p.funcs d (perceusCompileDecl p.funcs d) = true := by
    intro d hd
    obtain ⟨clean,scope⟩ := src.wf.1.2 d hd
    apply fun (prog : Ownership.Program d.body) => (prog.structured src.wf.2.single scope).check clean
    cases src.2 d hd with
    | literal => exact .ret _
    | test => exact .call (.call (.bind (.prim _ _ _) (.ret _)))
  obtain ⟨rv,h,own⟩ := owned_of_sound (Production.table_sound check run)
  obtain ⟨n,stable⟩ := own.stable
  exact ⟨rv,h,own,src.graph.simulate fit (stable n (Nat.le_refl n)) packed⟩

def shared (x y z : UInt64) : AnfModule :=
  ⟨[compare "root" 1 2,compare "left" 3 4,compare "right" 3 5,
    leaf "common" x,leaf "a" y,leaf "b" z],0⟩

/-- Nested ordinary calls with one shared leaf. All three leaf
payloads vary independently, including both possibilities for the
first result retained across the entire right-hand computation. -/
theorem shared_runs {x y z : UInt64} (hx : x.toNat < 2^63) (hy : y.toNat < 2^63)
    (hz : z.toNat < 2^63) {w : World} (ok : HeapOK w) (limit : HeapLimit w) :
    let p := shared x y z
    let v := evalAnfPrim .eq (evalAnfPrim .eq x y) (evalAnfPrim .eq x z)
    PureWf p ∧ checkModuleWf (image p) = true ∧
    evalPureModule 10 p [] = some (.scalar v) ∧
    evalRcModule 12 (perceusCompileModule p) [] = .ok (.scalar v,{}) ∧
    ∃ r : Run, r.args = [] ∧ r.initial = w ∧ r.exec (image p) ∧
      r.exec (optimized (perceusCompileModule p)) ∧ r.safe (image p) ∧ r.decoded (.scalar v) {} := by
  dsimp only
  have src : Source (shared x y z) := by
    refine ⟨by exact Nat.zero_lt_succ _,?_⟩
    intro d hd
    simp only [shared,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .test _ _ _ (by change 1 < 6; decide) (by change 2 < 6; decide)
    · exact .test _ _ _ (by change 3 < 6; decide) (by change 4 < 6; decide)
    · exact .test _ _ _ (by change 3 < 6; decide) (by change 5 < 6; decide)
    · exact .literal _ _ hx
    · exact .literal _ _ hy
    · exact .literal _ _ hz
  have wf : checkModuleWf (image (shared x y z)) = true := by
    rw [image,linked_wf_suffix]
    witness_refl
  have ev : evalRcModule 12 (perceusCompileModule (shared x y z)) [] = .ok
      (.scalar (evalAnfPrim .eq (evalAnfPrim .eq x y) (evalAnfPrim .eq x z)),{}) := by witness_refl
  exact ⟨src.wf,wf,by witness_refl,ev,src.graph.simulate (TableFits.of_wf wf) ev
    (scalar_nil ok limit)⟩

private theorem unique_word {m : SinterModule} {vs : Arenas} {n k : Nat} {x y : UInt64}
    (one : Scalar.Checks.returnedWord (evalModule n m [] vs) = some x)
    (two : Scalar.Checks.returnedWord (evalModule k m [] vs) = some y) : x = y := by
  cases a : evalModule n m [] vs with
  | none => rw [a] at one; contradiction
  | some u =>
    cases b : evalModule k m [] vs with
    | none => rw [b] at two; contradiction
    | some t =>
      rw [b,same_outcome b a,← a,one] at two
      exact Option.some.inj two

/-- Dropping the range condition would lose a bit in transit. Both
source comparisons fail, but the first sees two copies of the same
word in SSA. No larger execution budget can repair this collision. -/
theorem tooth_shared (vs : Arenas) :
    let p := shared 0x8000000000000000 0 3
    checkModuleWf (image p) = true ∧
    evalRcModule 12 (perceusCompileModule p) [] = .ok (.scalar 1,{}) ∧
    Scalar.Checks.returnedWord (evalModule 33 (image p) [] vs) = some (tagScalar 0) ∧
    ∀ k, Scalar.Checks.returnedWord (evalModule k (image p) [] vs) ≠ some (tagScalar 1) := by
  intro p
  have bad : Scalar.Checks.returnedWord (evalModule 33 (image p) [] vs) = some (tagScalar 0) := by
    rw [evalModule_eq_indexed]
    witness_refl
  refine ⟨?_,by witness_refl,bad,?_⟩
  · rw [image,linked_wf_suffix]
    witness_refl
  exact fun _ good => (by decide : tagScalar 0 ≠ tagScalar 1) (unique_word bad good)

end Sinter.Assurance.Lowering.Calls
