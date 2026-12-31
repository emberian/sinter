/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LinkedOwnership

/-! Keep the correspondence between source ordinals and the exact emitted
procedures through the reverse accumulator, optional release worker and
dispatch tables. Calls are checked against the final (possibly recursive)
table. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Lowering
open Ir Perceus Perceus.LowerM Sinter.Runtime

def release : SinterFunc :=
  lowerAnfDecl runtimeFuncs {
    name := "__sinter_release", params := [(0,.owned)], body := .drop 0 (.ret (.scalar 0)) }

/-- The context carries the actual interning table at this ordinal. -/
def Emits (p : AnfModule) (job : AnfFunDecl × Nat) (fn : SinterFunc) : Prop :=
  ∃ c : LowerContext, c.runtimeSize = runtimeFuncs.size ∧ c.self = job.2 ∧ c.fuel = 512 ∧
    fn = (lowerOne Scalar.fuse Tmc.eligible (CallTable.make p.funcs) c job.1).1

inductive Rows (p : AnfModule) : List (AnfFunDecl × Nat) → List SinterFunc → Prop where
  | nil : Rows p [] []
  | cons {j js f fs} : Emits p j f → Rows p js fs → Rows p (j::js) (f::fs)

variable {p : AnfModule}

private theorem Rows.length {js fs} (h : Rows p js fs) : fs.length = js.length := by
  induction h <;> simp_all

private theorem Rows.lookup {js fs} (h : Rows p js fs) {i : Nat} {j} (atJ : js[i]? = some j) :
    ∃ f, fs[i]? = some f ∧ Emits p j f := by
  induction h generalizing i with
  | nil => simp at atJ
  | cons first _ ih =>
    cases i with
    | zero => cases atJ; exact ⟨_,rfl,first⟩
    | succ i => exact ih (i := i) atJ

private abbrev Acc := Unit × List SinterFunc × ClosedTable

private theorem accumulate (p : AnfModule) (js : List (AnfFunDecl × Nat))
    (step : Acc → AnfFunDecl × Nat → Acc)
    (push : ∀ a j, ∃ f, (step a j).2.1 = f :: a.2.1 ∧ Emits p j f)
    (a : Acc) :
    ∃ fs, (js.foldl step a).2.1.reverse = a.2.1.reverse ++ fs ∧ Rows p js fs := by
  induction js generalizing a with
  | nil => exact ⟨[],by simp,.nil⟩
  | cons j js ih =>
    obtain ⟨f,eq,em⟩ := push a j
    obtain ⟨fs,tail,rows⟩ := ih (step a j)
    exact ⟨f::fs,by rw [List.foldl_cons,tail,eq]; simp, .cons em rows⟩

def Published (p : AnfModule) (m : SinterModule) : Prop :=
  m.funcs = #[] ∨ ∃ fs helper dispatch,
    Rows p p.funcs.zipIdx fs ∧ (helper = [] ∨ helper = [release]) ∧
    (modHasApplyN p = false → dispatch = []) ∧
    m.funcs.toList = runtimeFuncs.toList ++ fs ++ helper ++ dispatch

private theorem finish (p : AnfModule) (pair : Unit × Array SinterFunc)
    (share : Bool) (extra : Array SinterFunc)
    (rows : Rows p p.funcs.zipIdx pair.2.toList)
    (none : modHasApplyN p = false → extra = #[]) :
    Published p (let (state,fs) := pair
      let users := if !share then fs else fs.push release
      if runtimeFuncs.size + users.size + extra.size > 65535 then
        ((state, {funcs := #[],entryFunc := noReg}) : Unit × SinterModule)
      else (state,{funcs := runtimeFuncs ++ users ++ extra,entryFunc := (runtimeFuncs.size + p.entryFunc).toUInt16})).2 := by
  obtain ⟨s,fs⟩ := pair
  dsimp only
  rw [apply_ite Prod.snd]
  by_cases big : runtimeFuncs.size + (if !share then fs else fs.push release).size + extra.size > 65535
  · rw [ite_eq_left big]; exact .inl rfl
  rw [ite_eq_right big]
  right
  refine ⟨fs.toList,if share then [release] else [],extra.toList,rows,
    by cases share <;> simp,fun h => by rw [none h],?_⟩
  cases share <;> simp [List.append_assoc]

private theorem ordered (p : AnfModule) (step : Acc → AnfFunDecl × Nat → Acc)
    (push : ∀ a j, ∃ f, (step a j).2.1 = f :: a.2.1 ∧ Emits p j f) :
    Rows p p.funcs.zipIdx ((p.funcs.zipIdx.foldl step ((),[],[])).2.1.reverse.toArray).toList := by
  obtain ⟨fs,h,r⟩ := accumulate p p.funcs.zipIdx step push ((),[],[])
  rw [List.toList_toArray,h,List.reverse_nil,List.nil_append]
  exact r

private theorem has_runtime : runtimeFuncs.size ≥ 7 := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem published (p : AnfModule) : Published p (linked p) := by
  unfold linked Tmc.lower lowerAnfToSinterModule lowerModuleWith
  apply finish
  · rw [ite_eq_left has_runtime]
    dsimp only
    apply ordered
    rintro ⟨s,fs,t⟩ ⟨d,i⟩
    refine ⟨_,rfl,_,?_,?_,?_,rfl⟩ <;> rfl
  · intro no
    simp only [no,Bool.and_false,Bool.not_false,ite_true]

theorem linked_at {i : Nat} {d : AnfFunDecl} (ok : (linked p).funcs ≠ #[])
    (src : p.funcs[i]? = some d) :
    ∃ f, (linked p).funcs[runtimeFuncs.size + i]? = some f ∧ Emits p (d,i) f := by
  rcases published p with empty | ⟨fs,_,_,rows,_,_,eq⟩
  · contradiction
  obtain ⟨f,h,em⟩ := rows.lookup (i := i) (j := (d,i)) (by simp [List.getElem?_zipIdx,src])
  refine ⟨f,?_,em⟩
  have lt := List.getElem?_eq_some_iff.mp h
  rw [← Array.getElem?_toList,eq,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (by simp),Array.length_toList,Nat.add_sub_cancel_left,
    List.getElem?_append_left lt.choose]
  exact h

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

theorem release_wf (tail : List SinterFunc) :
    WfFast.check (runtimeFuncs.toList ++ tail) release = true := by witness_refl

/-- Only generated dispatchers remain beyond the source declarations
and the separately verified release worker. -/
theorem suffix_at (p : AnfModule) (entry : p.entryFunc < p.funcs.length)
    (ok : (linked p).funcs ≠ #[])
    (user : ∀ i d f, p.funcs[i]? = some d → Emits p (d,i) f →
      ((linked p).funcs.toList.drop runtimeFuncs.size)[i]? = some f →
      WfFast.check (linked p).funcs.toList f = true)
    (dispatcher : modHasApplyN p = true →
      ∀ f ∈ (linked p).funcs.toList.drop (runtimeFuncs.size + p.funcs.length), f ≠ release →
        WfFast.check (linked p).funcs.toList f = true) :
    checkModuleWf (linked p) = true := by
  rcases linked_layout p with ⟨empty,_⟩ | ⟨_,_,_,hit⟩
  · contradiction
  rcases published p with empty | ⟨fs,helper,extra,rows,aux,no,eq⟩
  · contradiction
  have len : fs.length = p.funcs.length := by rw [rows.length,List.length_zipIdx]
  rw [linked_wf_suffix,checkSuffix,Bool.and_eq_true]
  refine ⟨decide_eq_true (hit entry).2,List.all_eq_true.mpr ?_⟩
  intro f hf
  rw [eq,List.append_assoc,List.append_assoc,
    ← Array.length_toList (xs := runtimeFuncs),List.drop_left] at hf
  rcases List.mem_append.mp hf with mem | mem
  · obtain ⟨i,hi,fi⟩ := List.mem_iff_getElem.mp mem
    have src := List.getElem?_eq_getElem (l := p.funcs) (show i < p.funcs.length by omega)
    obtain ⟨g,gi,em⟩ := rows.lookup (i := i) (j := (p.funcs[i]'(by omega),i))
      (by simp [List.getElem?_zipIdx,src])
    rw [List.getElem?_eq_getElem hi,fi] at gi
    cases gi
    apply user _ _ _ src em
    rw [eq,List.append_assoc,List.append_assoc,
      ← Array.length_toList (xs := runtimeFuncs),List.drop_left,
      List.getElem?_append_left hi,List.getElem?_eq_getElem hi,fi]
  · by_cases rel : f = release
    · rw [rel,eq,List.append_assoc,List.append_assoc]
      exact release_wf _
    cases h : modHasApplyN p with
    | true =>
      refine dispatcher h f ?_ rel
      rw [eq, List.append_assoc (runtimeFuncs.toList ++ fs), ← len,
        ← Array.length_toList (xs := runtimeFuncs), ← List.length_append,List.drop_left]
      exact mem
    | false =>
      rw [no h,List.append_nil] at mem
      rcases aux with rfl | rfl
      · contradiction
      exact (rel (List.mem_singleton.mp mem)).elim

theorem suffix (p : AnfModule) (entry : p.entryFunc < p.funcs.length)
    (ok : (linked p).funcs ≠ #[])
    (user : ∀ i d f, p.funcs[i]? = some d → Emits p (d,i) f →
      WfFast.check (linked p).funcs.toList f = true)
    (dispatcher : modHasApplyN p = true →
      ∀ f ∈ (linked p).funcs.toList.drop (runtimeFuncs.size + p.funcs.length),
        WfFast.check (linked p).funcs.toList f = true) :
    checkModuleWf (linked p) = true :=
  suffix_at p entry ok (fun i d f hd em _ => user i d f hd em)
    (fun app f hf _ => dispatcher app f hf)

/-- A source-only family. Declarations can be mixed in any order and
the entry need not be first. The last form transfers a block argument. -/
inductive Simple : AnfFunDecl → Prop where
  | constant (name : String) : Simple {name, params := [], body := .ret (.scalar 0)}
  | identity (name : String) : Simple {name, params := [(0,.owned)], body := .ret (.var 0)}
  | select (name : String) : Simple {
      name, params := [(0,.owned)], signature := .scalars [0] true
      body := .letVal 1 (.prim .bitAnd (.var 0) (.scalar 1))
        (.ifScalar (.var 1) (.ret (.scalar 7)) (.ret (.scalar 9))) }
  | join (name : String) : Simple {
      name, params := [(0,.owned)], signature := .scalars [0] true
      body := .jp 5 [1] (.ret (.var 1))
        (.cases 0 [.mk 1 true [] (.jmp 5 [.scalar 4])] (some (.jmp 5 [.scalar 3]))) }

theorem simple_decl {d : AnfFunDecl} (shape : Simple d) (ds : List AnfFunDecl)
    (mods : List SinterFunc) (a : CallTable) (c : LowerContext)
    (base : c.runtimeSize = runtimeFuncs.size) :
    WfFast.check mods (lowerOne Scalar.fuse Tmc.eligible a c (perceusCompileDecl ds d)).1 = true := by
  obtain ⟨enabled,table,size,fuel,one,self,two,three,drop⟩ := c
  dsimp only at base
  subst size
  cases shape <;> as_aux_lemma => witness_refl

private theorem no_apply (p : AnfModule) (shapes : ∀ d ∈ p.funcs, Simple d) :
    modHasApplyN (perceusCompileModule p) = false := by
  simp only [modHasApplyN,perceusCompileModule,compileDeclsIndexed_eq,List.any_eq_false,List.forall_mem_map]
  intro d hd
  cases shapes d hd <;> exact (by decide : false ≠ true)

theorem simple_wf (p : AnfModule) (entry : p.entryFunc < p.funcs.length)
    (shapes : ∀ d ∈ p.funcs, Simple d)
    (fits : (linked (perceusCompileModule p)).funcs ≠ #[]) :
    checkModuleWf (linked (perceusCompileModule p)) = true := by
  apply suffix _ _ fits
  · intro i d f src em
    obtain ⟨c,base,_,_,rfl⟩ := em
    simp only [perceusCompileModule,compileDeclsIndexed_eq,List.getElem?_map] at src
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp src
    exact simple_decl (shapes a (List.mem_of_getElem? ha)) _ _ _ _ base
  · intro app
    rw [no_apply p shapes] at app
    contradiction
  · simpa only [perceusCompileModule,compileDeclsIndexed_eq,List.length_map] using entry

theorem simple_single {d : AnfFunDecl} (shape : Simple d)
    (ds : List AnfFunDecl) (mods : List SinterFunc) :
    WfFast.check mods (lowerAnfDecl runtimeFuncs (perceusCompileDecl ds d) 512 Scalar.fuse) = true := by
  cases shape <;> as_aux_lemma => witness_refl

/-- All the user rows and at most one shared release procedure. This
does not depend on successful lowering of the individual bodies. -/
private theorem no_dispatch_size (p : AnfModule) (pair : Unit × Array SinterFunc)
    (share : Bool) (extra : Array SinterFunc)
    (rows : Rows p p.funcs.zipIdx pair.2.toList)
    (none : extra = #[])
    (room : runtimeFuncs.size + p.funcs.length + 1 ≤ 65535) :
    let m := (let (state,fs) := pair
      let users := if !share then fs else fs.push release
      if runtimeFuncs.size + users.size + extra.size > 65535 then
        ((state, {funcs := #[],entryFunc := noReg}) : Unit × SinterModule)
      else (state,{funcs := runtimeFuncs ++ users ++ extra,entryFunc := (runtimeFuncs.size + p.entryFunc).toUInt16})).2
    0 < m.funcs.size ∧ m.funcs.size ≤ 65535 := by
  obtain ⟨s,fs⟩ := pair
  have size := rows.length
  simp only [Array.length_toList,List.length_zipIdx] at size
  subst extra
  have pos := has_runtime
  have small : runtimeFuncs.size + p.funcs.length ≤ 65535 := by omega
  have shared : runtimeFuncs.size + (p.funcs.length + 1) ≤ 65535 := by omega
  cases share <;> simp [size,Nat.not_lt_of_ge small,Nat.not_lt_of_ge shared] <;> omega

/-- A source-level capacity bound for arbitrary RC modules using no
dynamic application. It leaves one slot for the optional release helper,
even if the source contains calls, loops, joins or allocations. -/
theorem tableFits_no_apply {rc : AnfModule} (none : modHasApplyN rc = false)
    (room : runtimeFuncs.size + rc.funcs.length + 1 ≤ 65535) : TableFits rc := by
  unfold TableFits linked Tmc.lower lowerAnfToSinterModule lowerModuleWith
  apply no_dispatch_size rc
  · rw [ite_eq_left has_runtime]
    dsimp only
    apply ordered
    rintro ⟨s,fs,t⟩ ⟨d,i⟩
    refine ⟨_,rfl,_,?_,?_,?_,rfl⟩ <;> rfl
  · simp only [none,Bool.and_false,Bool.not_false,ite_true]
  · exact room

private theorem direct_size (p : AnfModule) (pair : Unit × Array SinterFunc)
    (share : Bool) (extra : Array SinterFunc)
    (rows : Rows p p.funcs.zipIdx pair.2.toList)
    (unshared : share = false) (none : extra = #[])
    (fits : runtimeFuncs.size + p.funcs.length ≤ 65535) :
    (let (state,fs) := pair
      let users := if !share then fs else fs.push release
      if runtimeFuncs.size + users.size + extra.size > 65535 then
        ((state, {funcs := #[],entryFunc := noReg}) : Unit × SinterModule)
      else (state,{funcs := runtimeFuncs ++ users ++ extra,entryFunc := (runtimeFuncs.size + p.entryFunc).toUInt16})).2.funcs.size =
      runtimeFuncs.size + p.funcs.length := by
  obtain ⟨s,fs⟩ := pair
  have size := rows.length
  simp only [Array.length_toList,List.length_zipIdx] at size
  subst share extra
  simp [size,Nat.not_lt_of_ge fits]

/-- This class emits no helpers, so the source capacity is both necessary
and sufficient, including equality at the largest representable table. -/
theorem simple_table (p : AnfModule) (entry : p.entryFunc < p.funcs.length)
    (shapes : ∀ d ∈ p.funcs, Simple d) :
    checkModuleWf (linked (perceusCompileModule p)) = true ↔
      runtimeFuncs.size + p.funcs.length ≤ 65535 := by
  refine ⟨fun h => linked_capacity h,fun cap => simple_wf p entry shapes ?_⟩
  let rc := perceusCompileModule p
  have length : rc.funcs.length = p.funcs.length := by
    simp only [rc,perceusCompileModule,compileDeclsIndexed_eq,List.length_map]
  have size : (linked rc).funcs.size = runtimeFuncs.size + rc.funcs.length := by
    unfold linked Tmc.lower lowerAnfToSinterModule lowerModuleWith
    apply direct_size
    · rw [ite_eq_left has_runtime]
      dsimp only
      apply ordered
      rintro ⟨s,fs,t⟩ ⟨d,i⟩
      refine ⟨_,rfl,_,?_,?_,?_,rfl⟩ <;> rfl
    · simp only [decide_eq_true has_runtime,Bool.true_and,rc,perceusCompileModule,
        compileDeclsIndexed_eq,List.any_eq_false,List.forall_mem_map]
      intro d hd
      cases shapes d hd <;> exact (by decide : false ≠ true)
    · simp only [rc,no_apply p shapes,Bool.and_false,Bool.not_false,ite_true]
    · rwa [length]
  intro empty
  change (linked rc).funcs = #[] at empty
  rw [empty,Array.size_empty,length] at size
  omega

end Sinter.Assurance.Lowering
