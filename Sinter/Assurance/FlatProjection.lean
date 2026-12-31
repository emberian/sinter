/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarReturn
import Sinter.Assurance.FlatStores
import Sinter.Assurance.LoweringLiteral

/-! Closed flat literal followed by an input-selected row projection.
The temporary array and its virtual constructors are all consumed before
the scalar returns. The final decoder therefore needs no ghost objects. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
namespace Sinter.Assurance.HeapSim.Projection
open Ir Ir.Slab Perceus Perceus.RcSound Cert Cert.LogicalRelation Sinter.Runtime
open Allocator (rd)
variable {w : World} {u : ArenaView} {x word : UInt64} {args : AbiWords}

def answer (s : Table) (j : Fin 2) (x : UInt64) :=
  (s.rows[x.toNat]?.bind fun row => row[j.val]?).getD s.fallback

theorem read_eval (s : Table) (j : Fin 2) (x : UInt64) :
    FlatOp.eval 2 (.read j.val (some s.fallback)) [.array (Flat.values s.rows),.scalar x] =
      some (.scalar (answer s j x)) := by
  rw [FlatOp.eval,answer]
  obtain ⟨col,bound⟩ := j
  have : col = 0 ∨ col = 1 := by omega
  generalize x.toNat = i
  rcases this with rfl|rfl <;> cases i with
    | zero => rfl
    | succ n => cases n <;> rfl

theorem pure_eval (s : Table) (j : Fin 2) (x : UInt64) :
    evalPureModule 4 (source s j.val) [.scalar x] = some (.scalar (answer s j x)) := by
  let m := source s j.val
  let env : PureEnv := [(1,.array (Flat.values s.rows)),(0,.scalar x)]
  let rhs := AnfRhs.runtimeCall (.flat 2 (.read j.val (some s.fallback))) [.var 1,.var 0]
  let tail := AnfExp.letVal 2 rhs (.ret (.var 2))
  let src := AnfRhs.runtimeCall (.flat 2 .literal) (s.rows.flatten.map AnfAtom.scalar)
  have first : evalPureRhs 3 m.funcs [(0,.scalar x)] src = some (.array (Flat.values s.rows)) := by
    change FlatOp.eval 2 .literal (s.rows.flatten.map PureVal.scalar) = _
    exact Flat.literal (by decide) (by simp [Table.rows])
  change evalPureExp 4 m.funcs [(0,.scalar x)] [] (.letVal 1 src tail) = _
  rw [evalPureExp,first]
  change evalPureExp 3 m.funcs env [] (.letVal 2 rhs (.ret (.var 2))) = _
  have eq : evalPureRhs 2 m.funcs env rhs = some (.scalar (answer s j x)) :=
    read_eval s j x
  rw [evalPureExp,eq]
  rfl

theorem well_formed (s : Table) (j : Fin 2) :
    PureWf (source s j.val) ∧ checkModuleWf (code s j.val) = true := by
  obtain ⟨col,bound⟩ := j
  have : col = 0 ∨ col = 1 := by omega
  rcases this with rfl|rfl
  all_goals
    refine ⟨⟨OwnershipBoundary.single_scope ?_ rfl,?_⟩,?_⟩
    · simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
        BitSet.contains_empty,BitSet.contains_insert]
    · simp [ScalarABI,source,scalarDecl,Syntax.results,Syntax.resultOp,Syntax.runtimeShape,Table.rows]
      exact ⟨rfl,rfl,rfl⟩
    · rw [code,linked_wf_suffix]; path_refl

theorem owned (s : Table) (j : Fin 2) (x : UInt64) :
    ∃ h, Owned (perceusCompileModule (source s j.val)) [.scalar x]
      (.scalar (answer s j x)) (.scalar (answer s j x)) h ∧ ∀ a, h.getCell a = .free := by
  have wf := (well_formed s j).1
  obtain ⟨r,h,own⟩ := Ownership.insert_scalar wf (by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact .inl (.bind (.flat _ _ _ (by decide)) (.bind (.flat _ _ _ (by decide)) (.ret _))))
    (pure_eval s j x)
  have value := own.value
  cases value
  exact ⟨h,own,own.exactCounts.free_of_scalar⟩

/-- A signed negative immediate may lose its highest bit. It still
misses the bounds check, as does a full-width integer in a box. -/
private theorem index_agrees {ρ} (ok : HeapOK w)
    (enc : EncodedWord w ρ (.scalar x) word)
    (canon : Lowering.Taggable x → word = tagScalar x) :
    index word = x ∨ 2 ≤ (index word).toNat ∧ 2 ≤ x.toNat := by
  by_cases tag : Lowering.Taggable x
  · have low := beq_iff_eq.mp (isTaggedScalar_tagScalar x)
    rw [index,canon tag,low,ite_eq_left (by decide)]
    change untagScalar (tagScalar x) = x ∨ _
    rcases tag with pos|neg
    · exact .inl (untagScalar_tagScalar _ pos)
    · right
      change -(2^61) ≤ x.toBitVec.toInt ∧ x.toBitVec.toInt < 0 at neg
      rw [BitVec.toInt_eq_toNat_cond] at neg
      simp only [UInt64.toNat_toBitVec] at neg
      change 2 ≤ (untagScalar (tagScalar x)).toNat ∧ _
      rw [Scalar.untag_tag_mask,UInt64.toNat_and,
        show (0x7fffffffffffffff : UInt64).toNat = 2^63-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
      have := x.toNat_lt
      split at neg <;> omega
  · rcases enc with ⟨fit,_⟩ | ⟨b,hit,_⟩
    · contradiction
    have even : word &&& 1 = 0 := by
      have aligned := (ok.bounds _ _ hit).2.1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and,show (1 : UInt64).toNat = 2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
      change word.toNat % 2 = 0
      omega
    have big : ¬ x.toNat < 2^63 := fun h => tag (.inl h)
    rw [index,even,ite_eq_right (by decide)]
    exact .inr ⟨by decide,by omega⟩

theorem input (pack : ScalarArgs [.scalar x] args w) (s : Table) (j : Fin 2) :
    HeapOK w ∧ ∃ word, args = [word] ∧ answer s j (index word) = answer s j x := by
  obtain ⟨ρ,im,enc,canon,_⟩ := pack.2
  refine ⟨im.valid,?_⟩
  change EncodedList w ρ [.scalar x] args at enc
  change CanonicalWords [.scalar x] args at canon
  rcases args with _ | ⟨y,_ | ⟨z,ys⟩⟩
  · contradiction
  · refine ⟨y,rfl,?_⟩
    rcases index_agrees im.valid enc.1 canon.1 with eq | ⟨i,big⟩
    · rw [eq]
    · rw [answer,answer,List.getElem?_eq_none (show s.rows.length ≤ (index y).toNat from i),
        List.getElem?_eq_none (show s.rows.length ≤ x.toNat from big)]
  · exact False.elim (by have := enc.2; contradiction)

theorem selection {h a} {s : Table} {p : UInt64}
    (rows : Flat.Rows h a w p 2 s.rows) (word : UInt64) (j : Fin 2) :
    selected w.heap p word s j.val = answer s j (index word) := by
  let i := index word
  have ev := read_eval s j i
  unfold selected
  split
  · rename_i valid
    have hit : i.toNat < s.rows.length := by
      rw [← rows.length]; exact valid
    have col : j.val < s.rows[i.toNat].length := by
      have shape : ∀ row ∈ s.rows, row.length = 2 := by simp [Table.rows]
      rw [shape _ (List.getElem_mem hit)]
      exact j.isLt
    obtain ⟨_,actual,_⟩ := rows.read (i := i) (getElem?_pos s.rows i.toNat hit)
      (getElem?_pos s.rows[i.toNat] j.val col) (some s.fallback)
    exact PureVal.scalar.inj (Option.some.inj (actual.symm.trans ev))
  · rename_i invalid
    have actual := (rows.fallback i j s.fallback (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt invalid))).1
    exact PureVal.scalar.inj (Option.some.inj (actual.symm.trans ev))

private theorem decoded_iff {r : Run} {t : World} {h : RcHeap} {y : UInt64}
    (frame : Preserved r.initial.views r.final) (mem : t.views = r.final)
    (valid : HeapOK t) (result : r.result = .answer (tagScalar y))
    (free : ∀ a, h.getCell a = .free) :
    r.decoded (.scalar y) h ↔ Lowering.Taggable y := by
  rw [Run.decoded,result]
  constructor
  · rintro ⟨_,t',_,good,ρ,_,enc⟩
    exact (Lowering.encoded_tag_iff good ρ y).mp enc
  · intro fit
    have im : Physical h (fun _ => 0) t := by
      refine ⟨valid,?_,?_⟩
      · intro i _ busy; exact False.elim (busy (free i))
      · intro i n pl live; rw [free] at live; contradiction
    exact ⟨frame,t,mem,valid,_,im,.inl ⟨fit,rfl⟩⟩

/-- Expose the real return word and post-enqueue memory even when
the caller would lose a bit by returning the selected scalar tagged. -/
theorem run (pack : ScalarArgs [.scalar x] args w) (views : w.views = #[w.heap,u])
    (ready : Flat.Ready w.heap u 2 2) (q : Queue w.heap u) (s : Table) (j : Fin 2) :
    ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.result = .answer (tagScalar (answer s j x)) ∧
      r.final = final w u s ∧ r.exec (code s j.val) ∧ r.safe (code s j.val) ∧
      ∀ h : RcHeap, (∀ a, h.getCell a = .free) →
        (r.decoded (.scalar (answer s j x)) h ↔ Lowering.Taggable (answer s j x)) := by
  obtain ⟨ok,y,rfl,agrees⟩ := input pack s j
  obtain ⟨_,_,_,_,_,rows⟩ := materialized ok ready q s
  have eq : selected (slab w.heap u s) (ptr w.heap u) y s j.val = answer s j x :=
    (selection rows y j).trans agrees
  obtain ⟨drop,frame,t,mem,valid⟩ := after ok views ready q s
  obtain ⟨log,exec⟩ := execute s y j (by rw [← views]; exact ok.spatial) ready drop
  rw [eq] at exec
  let r : Run := ⟨[y],w,256,final w u s,log,.answer (tagScalar (answer s j x))⟩
  have e : r.exec (code s j.val) := by
    change evalModule 256 (code s j.val) [y] w.views =
      some (.returned (tagScalar (answer s j x)) (final w u s) log)
    rw [views]
    exact exec
  refine ⟨r,rfl,rfl,rfl,rfl,e,successful rfl ok.spatial
    (by change w.views.size ≤ 2; rw [views]; exact Nat.le_refl _) e,?_⟩
  exact fun h free => decoded_iff (r := r) frame mem valid rfl free

/-- The final memory and the exact range boundary are independent
of the fuel chosen by either interpreter. -/
theorem outcome {fuel v h} (s : Table) (j : Fin 2) (r : Run)
    (ev : evalRcModule fuel (perceusCompileModule (source s j.val)) [.scalar x] = .ok (v,h))
    (pack : ScalarArgs [.scalar x] r.args r.initial)
    (views : r.initial.views = #[r.initial.heap,u])
    (ready : Flat.Ready r.initial.heap u 2 2) (q : Queue r.initial.heap u)
    (exec : r.exec (code s j.val)) :
    r.result = .answer (tagScalar (answer s j x)) ∧ r.final = final r.initial u s ∧
    r.safe (code s j.val) ∧ (r.decoded v h ↔ Lowering.Taggable (answer s j x)) := by
  obtain ⟨_,own,free⟩ := owned s j x
  obtain ⟨rfl,rfl⟩ := OwnershipBoundary.unique own ev
  obtain ⟨t,a,b,ret,mem,e,_,dec⟩ := run pack views ready q s j
  have ok := (input pack s j).1
  rw [Run.exec,a,b,ret] at e
  have res := Lowering.same_outcome e exec
  cases hr : r.result <;> rw [hr] at res
  · obtain ⟨eq,fin,_⟩ := StepOutcome.returned.inj res
    have safe := successful hr ok.spatial (by rw [views]; exact Nat.le_refl _) exec
    refine ⟨congrArg Result.answer eq.symm,fin.symm.trans mem,safe,?_⟩
    have iff := dec _ free
    rw [Run.decoded,b,ret,fin,eq] at iff
    rw [Run.decoded,hr]
    exact iff
  · cases res

/-- Both dynamic stage obligations for this program family. The only
payload range condition is on the selected result. The three other
fields and an unused default may contain arbitrary 64-bit words. -/
theorem stages (pack : ScalarArgs [.scalar x] args w) (views : w.views = #[w.heap,u])
    (ready : Flat.Ready w.heap u 2 2) (q : Queue w.heap u) (s : Table) (j : Fin 2)
    (fit : Lowering.Taggable (answer s j x)) :
    let rc := perceusCompileModule (source s j.val)
    (∃ h, Owned rc [.scalar x] (.scalar (answer s j x)) (.scalar (answer s j x)) h ∧
      ∀ a, h.getCell a = .free) ∧
    (∃ r : Run, r.args = args ∧ r.initial = w ∧ r.exec (linked rc)) ∧
    ∀ {fuel v h}, evalRcModule fuel rc [.scalar x] = .ok (v,h) →
      ∀ r : Run, r.args = args → r.initial = w → r.exec (linked rc) →
        r.safe (linked rc) ∧ r.decoded v h := by
  obtain ⟨h,own,free⟩ := owned s j x
  obtain ⟨r,a,b,_,_,exec,safe,dec⟩ := run pack views ready q s j
  refine ⟨⟨h,own,free⟩,⟨r,a,b,exec⟩,?_⟩
  intro fuel v g eval t args' world' e
  obtain ⟨rfl,rfl⟩ := OwnershipBoundary.unique own eval
  exact Run.replay safe ((dec _ free).mpr fit) (a.trans args'.symm) (b.trans world'.symm) e

/-- The allocator stage's own hypotheses suffice on this lease path.
In particular no extra side condition on the returned scalar is needed. -/
theorem heap {fuel v h} (s : Table) (j : Fin 2) (r : Run)
    (steps : Lowering.ScalarSteps (perceusCompileModule (source s j.val)) [.scalar x])
    (ev : evalRcModule fuel (perceusCompileModule (source s j.val)) [.scalar x] = .ok (v,h))
    (pack : ScalarArgs [.scalar x] r.args r.initial)
    (views : r.initial.views = #[r.initial.heap,u])
    (ready : Flat.Ready r.initial.heap u 2 2) (q : Queue r.initial.heap u)
    (exec : r.exec (code s j.val)) :
    r.safe (code s j.val) ∧ r.decoded v h := by
  obtain ⟨_,own,_⟩ := owned s j x
  obtain ⟨b,stable⟩ := own.stable
  have fit := steps.returned (stable b (Nat.le_refl b))
  exact (stages pack views ready q s j fit).2.2 ev r rfl rfl exec

end Sinter.Assurance.HeapSim.Projection
