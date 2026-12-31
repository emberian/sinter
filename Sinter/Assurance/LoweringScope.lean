/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarStages
import Sinter.Assurance.OwnershipScope

/-! The scalar source grammar here is independent of layout, SSA
validation and execution. Its declaration proofs work in arbitrary
recursive tables, including ones with generated auxiliary procedures. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
namespace Sinter.Assurance.Lowering
open Ir Perceus Perceus.RcSound Perceus.LowerM Sinter.Runtime Cert

def binary (name : String) (op : AnfPrimOp) : AnfFunDecl :=
  { name, params := [(0,.owned),(1,.owned)], signature := .scalars [0,1] true
    body := .letVal 2 (.prim op (.var 0) (.var 1)) (.ret (.var 2)) }

inductive Worker : AnfFunDecl → Prop where
  | simple {d} : Simple d → Worker d
  | literal (name : String) (x : UInt64) :
      Worker {name,params := [],body := .ret (.scalar x)}
  | select (name : String) (x y : UInt64) : Worker {
      name,params := [(0,.owned)], signature := .scalars [0] true
      body := .ifScalar (.var 0) (.ret (.scalar x)) (.ret (.scalar y)) }
  | binary (name : String) (op : AnfPrimOp) : Worker (Lowering.binary name op)
  | transfer (name : String) (x y : UInt64) : Worker {
      name,params := [(0,.owned)], signature := .scalars [0] true
      body := .jp 5 [1] (.ret (.var 1))
        (.ifScalar (.var 0) (.jmp 5 [.scalar x]) (.jmp 5 [.scalar y])) }

variable {p : AnfModule} {d : AnfFunDecl}

theorem Worker.wf (src : Worker d) (ds : List AnfFunDecl) (mods : List SinterFunc)
    (a : CallTable) (c : LowerContext) (base : c.runtimeSize = runtimeFuncs.size) :
    WfFast.check mods (lowerOne Scalar.fuse Tmc.eligible a c (perceusCompileDecl ds d)).1 = true := by
  obtain ⟨enabled,table,size,fuel,one,self,two,three,drop⟩ := c
  dsimp only at base
  subst size
  cases src with
  | simple h => exact simple_decl h _ _ _ _ rfl
  | literal | select | transfer => as_aux_lemma => witness_refl
  | binary _ op =>
    cases op
    case' fp k => cases k
    all_goals as_aux_lemma => witness_refl

theorem Worker.no_apply (src : Worker d) (ds : List AnfFunDecl) :
    expHasApplyN (perceusCompileDecl ds d).body = false := by
  cases src with
  | simple h => cases h <;> rfl
  | binary _ op =>
    cases op
    case' fp k => cases k
    all_goals rfl
  | _ => rfl

/-- Membership gives the whole source contract from just the entry bound. -/
theorem workers_domain (entry : p.entryFunc < p.funcs.length) (src : ∀ d ∈ p.funcs, Worker d) :
    PureWf p := by
  refine ⟨⟨entry,?_⟩,List.all_eq_true.mpr ?_⟩
  · intro d hd
    cases src d hd
    case' simple h => cases h
    all_goals
      refine ⟨?_,rfl⟩
      simp [binary,NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.mark,AlphaHygiene.scan,
        AlphaHygiene.scanArms,AlphaHygiene.scanDefault,BitSet.contains_empty,BitSet.contains_insert]
  · intro d hd
    cases src d hd with
    | simple h => cases h <;> rfl
    | _ => rfl

/-- Only uncovered rows at their actual positions and generated
dispatchers remain. The release worker is independent of dispatch. -/
def RemainingExcept (p : AnfModule) (covered : Nat → AnfFunDecl → Prop) : Prop :=
  (∀ i d f, p.funcs[i]? = some d → ¬ covered i d →
    Emits (perceusCompileModule p) (perceusCompileDecl p.funcs d,i) f →
    ((image p).funcs.toList.drop runtimeFuncs.size)[i]? = some f →
    WfFast.check (image p).funcs.toList f = true) ∧
  (modHasApplyN (perceusCompileModule p) = true →
    ∀ f ∈ (image p).funcs.toList.drop (runtimeFuncs.size + p.funcs.length), f ≠ release →
      WfFast.check (image p).funcs.toList f = true)

/-- Exact residual obligation for the well-formedness field. In
particular there is no quantification over fictitious lowering contexts. -/
theorem wf_except (wf : PureWf p) (fit : TableFits (perceusCompileModule p))
    (covered : Nat → AnfFunDecl → Prop)
    (proved : ∀ i d f, p.funcs[i]? = some d → covered i d →
      Emits (perceusCompileModule p) (perceusCompileDecl p.funcs d,i) f →
      WfFast.check (image p).funcs.toList f = true) :
    checkModuleWf (image p) = true ↔ RemainingExcept p covered := by
  constructor
  · intro valid
    rw [image,linked_wf_suffix,checkSuffix,Bool.and_eq_true] at valid
    have good := List.all_eq_true.mp valid.2
    constructor
    · intro _ _ f _ _ _ row
      exact good f (List.mem_of_getElem? row)
    · intro _ f hf _
      rw [← List.drop_drop] at hf
      exact good f (List.mem_of_mem_drop hf)
  rintro ⟨rest,dispatch⟩
  have nonempty : (image p).funcs ≠ #[] := by
    intro empty
    have pos := fit.1
    unfold image at empty
    rw [empty] at pos
    exact Nat.lt_irrefl _ pos
  apply suffix_at _ _ nonempty
  · intro i rc f get emitted row
    simp only [perceusCompileModule,compileDeclsIndexed_eq,List.getElem?_map] at get
    obtain ⟨u,atU,rfl⟩ := Option.map_eq_some_iff.mp get
    by_cases known : covered i u
    · exact proved _ _ _ atU known emitted
    · exact rest _ _ _ atU known emitted row
  · intro app
    have len : (perceusCompileModule p).funcs.length = p.funcs.length := by
      simp only [perceusCompileModule,compileDeclsIndexed_eq,List.length_map]
    rw [len]
    exact dispatch app
  · simpa only [perceusCompileModule,compileDeclsIndexed_eq,List.length_map] using wf.1.1

def Remaining (p : AnfModule) := RemainingExcept p (fun _ => Worker)

theorem wf_remaining (wf : PureWf p) (fit : TableFits (perceusCompileModule p)) :
    checkModuleWf (image p) = true ↔ Remaining p := by
  apply wf_except wf fit
  rintro i d f _ known ⟨c,base,_,_,rfl⟩
  exact known.wf _ _ _ _ base

/-- The full well-formedness conclusion for arbitrary mixtures, table
lengths, entry ordinals and literal payloads. No validation premise. -/
theorem workers_wf (wf : PureWf p) (fit : TableFits (perceusCompileModule p))
    (src : ∀ d ∈ p.funcs, Worker d) : checkModuleWf (image p) = true := by
  apply (wf_remaining wf fit).mpr
  constructor
  · exact fun _ _ _ h bad _ _ => (bad (src _ (List.mem_of_getElem? h))).elim
  · intro app
    obtain ⟨d,hd,has⟩ := List.any_eq_true.mp app
    simp only [perceusCompileModule,compileDeclsIndexed_eq,List.mem_map] at hd
    obtain ⟨u,hu,rfl⟩ := hd
    rw [(src u hu).no_apply] at has
    contradiction

theorem Worker.check (src : Worker d) (wf : PureWf p) (hd : d ∈ p.funcs) :
    checkDecl p.funcs d (perceusCompileDecl p.funcs d) = true := by
  obtain ⟨clean,ok⟩ := wf.1.2 d hd
  have finish (prog : Ownership.Program d.body) := (prog.structured wf.2.single ok).check clean
  cases src with
  | simple h => exact h.check _
  | literal => exact finish (.ret _)
  | select => exact finish (.branch (.ret _) (.ret _))
  | binary => exact finish (.bind (.prim _ _ _) (.ret _))
  | transfer => exact finish (.join (.ret _) (.branch (.jump _ _) (.jump _ _)))

/-- Both stage conclusions on the same family. A successful pure
computation may receive arbitrary heaps encoded by the source arguments. -/
theorem workers_stages (entry : p.entryFunc < p.funcs.length) (src : ∀ d ∈ p.funcs, Worker d) :
    (TableFits (perceusCompileModule p) ↔ checkModuleWf (image p) = true) ∧
    ∀ {xs v k}, evalPureModule k p xs = some v →
      ∃ r h, Owned (perceusCompileModule p) xs v r h := by
  have wf := workers_domain entry src
  refine ⟨⟨fun fit => workers_wf wf fit src,TableFits.of_wf⟩,?_⟩
  intro xs v k run
  apply owned_of_sound
  refine Production.table_sound ?_ run
  intro d hd
  exact (src d hd).check wf hd

end Sinter.Assurance.Lowering
