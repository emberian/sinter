/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipStage
import Sinter.Assurance.LinkedTable
import Sinter.Ir.EvalFast

/-! The production linker preserves the runtime prefix in every table
that fits. A return transfers the packed root itself, so it must preserve
the caller's physical image including arbitrary sharing and raw fields. -/
set_option autoImplicit false
namespace Sinter.Assurance
open Ir Perceus Cert Cert.LogicalRelation Sinter.Runtime

theorem linked_layout (rc : AnfModule) :
    AnfSsa.TableLayout rc runtimeFuncs (linked rc) :=
  AnfSsa.table_layout () (fun _ a c d => ((),LowerM.lowerOne Scalar.fuse Tmc.eligible a c d))
    rc runtimeFuncs 512 Scalar.fuse (fun s _ => s)

/-- The runtime procedures need no new validation for any user suffix.
The empty overflow sentinel fails both checks. -/
theorem linked_wf_suffix (rc : AnfModule) :
    checkModuleWf (linked rc) = checkSuffix runtimeFuncs.size (linked rc) := by
  rw [checkModuleWf_eq_fast]
  rcases linked_layout rc with ⟨empty,_⟩ | ⟨pref,_⟩
  · simp [checkModuleWfFast,checkSuffix,empty]
  · exact checkSuffix_eq runtimeFuncs runtimeFuncs_wf _ pref

theorem linked_entry {p : AnfModule} (wf : PureScope p) :
    let m := linked (perceusCompileModule p)
    m.funcs = #[] ∨ (m.entryFunc.toNat = runtimeFuncs.size + p.entryFunc ∧
      m.entryFunc.toNat < m.funcs.size ∧ m.funcs.size ≤ 65535) := by
  rcases linked_layout (perceusCompileModule p) with ⟨empty,_⟩ | ⟨_,_,bound,hit⟩
  · exact .inl empty
  · obtain ⟨eq,lt⟩ := hit (by
      simp only [perceusCompileModule,compileDeclsIndexed_eq,List.length_map]; exact wf.1)
    exact .inr ⟨eq,lt,bound⟩

/-- Every accepted output fits all original procedures and the runtime,
even before counting any dispatchers or shared release worker. -/
theorem linked_capacity {p : AnfModule}
    (ok : checkModuleWf (linked (perceusCompileModule p)) = true) :
    runtimeFuncs.size + p.funcs.length ≤ 65535 := by
  rcases linked_layout (perceusCompileModule p) with ⟨empty,_⟩ | ⟨_,lo,hi,_⟩
  · rw [checkModuleWf_eq_fast,checkModuleWfFast,empty] at ok
    simp at ok
  · have fit := Nat.le_trans lo hi
    simpa only [perceusCompileModule,compileDeclsIndexed_eq,List.length_map] using fit

/-- The capacity domain retains every module the validator accepts. -/
theorem TableFits.of_wf {rc : AnfModule} (ok : checkModuleWf (linked rc) = true) :
    TableFits rc := by
  simp only [checkModuleWf,Bool.and_eq_true,decide_eq_true_eq] at ok
  have entry := ok.1
  rcases linked_layout rc with ⟨empty,_⟩ | ⟨_,_,hi,_⟩
  · rw [empty] at entry
    exact False.elim (Nat.not_lt_zero _ entry)
  · exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) entry,hi⟩

def manyReturns (n : Nat) : AnfModule :=
  ⟨List.replicate n {name := "unit",params := [],body := .ret (.scalar 0)},0⟩

/-- #tooth. Source scope and arity put no bound on the procedure count.
The linker rejects an unrepresentable table instead of wrapping an index. -/
theorem tooth_table_capacity (n : Nat) (big : 65535 < n) :
    PureWf (manyReturns n) ∧
    checkModuleWf (linked (perceusCompileModule (manyReturns n))) = false := by
  constructor
  · refine ⟨⟨by simp [manyReturns]; omega,fun d hd => ?_⟩,List.all_eq_true.mpr ?_⟩
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hd
      exact ⟨.nil,rfl⟩
    · intro d hd
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hd
      rfl
  · apply Bool.eq_false_iff.mpr
    intro ok
    have cap := linked_capacity ok
    rw [manyReturns,List.length_replicate] at cap
    exact Nat.not_le_of_lt big (Nat.le_trans (Nat.le_add_left ..) cap)

/-- Removing the capacity premise from the well-formedness field alone
already forces acceptance of an unrepresentable procedure table. -/
theorem lowering_capacity_obstruction :
    ¬ (∀ p, PureWf p → checkModuleWf (linked (perceusCompileModule p)) = true) := by
  intro wf
  obtain ⟨good,bad⟩ := tooth_table_capacity 65536 (by decide)
  exact Bool.noConfusion ((wf _ good).symm.trans bad)

/-- The upper bound alone accepts the linker's overflow sentinel. -/
theorem overflow_sentinel (n : Nat) (big : 65535 < n) :
    (linked (perceusCompileModule (manyReturns n))).funcs.size = 0 := by
  rcases linked_layout (perceusCompileModule (manyReturns n)) with ⟨empty,_⟩ | ⟨_,lo,hi,_⟩
  · rw [empty]; rfl
  · have fit := Nat.le_trans lo hi
    simp only [perceusCompileModule,compileDeclsIndexed_eq,List.length_map,manyReturns,
      List.length_replicate] at fit
    omega

theorem SafeSteps.run {m : SinterModule} {vs : Arenas} {n fuel : Nat} {s t : ExecState}
    (steps : SafeSteps m vs n s t) (le : n ≤ fuel) :
    runSteps fuel m s = runSteps (fuel-n) m t := by
  induction steps generalizing fuel with
  | zero => rfl
  | step edge _ _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [runSteps,edge,Nat.succ_sub_succ_eq_sub]
      exact ih (fuel := fuel) (by omega)

theorem Run.entered {m : SinterModule} {args : AbiWords} {vs : Arenas} {s : ExecState}
    (atEntry : start (CompositionalLink.closedEnv m) m.entryFunc args #[] vs = some s)
    (n : Nat) : evalModule n m args vs = runSteps n m s := by
  unfold start at atEntry
  simp only [CompositionalLink.closedEnv] at atEntry
  unfold evalModule
  split
  · rename_i hi
    rw [getElem?_pos m.funcs m.entryFunc.toNat hi] at atEntry
    simp only [Option.bind_some,Option.bind_eq_bind] at atEntry
    dsimp only
    split
    · rename_i hb
      rw [dite_eq_left hb] at atEntry
      split
      · rename_i ps hp
        rw [hp] at atEntry
        simp only [Option.bind_some] at atEntry
        split
        · rename_i h
          rw [ite_eq_left h] at atEntry
          cases atEntry
          rfl
        · rename_i h
          rw [ite_eq_right h] at atEntry
          contradiction
      · rename_i hp
        rw [hp] at atEntry
        contradiction
    · rename_i hb
      rw [dite_eq_right hb] at atEntry
      contradiction
  · rename_i hi
    rw [getElem?_neg m.funcs m.entryFunc.toNat hi] at atEntry
    contradiction

/-- A safe trace supplies execution at the actual fuel, including the
two final transitions required by the allocator failure rule. -/
theorem Run.exec_of_safe {r : Run} {m : SinterModule} (safe : r.safe m) : r.exec m := by
  obtain ⟨s,init,trace⟩ := safe
  unfold Run.exec
  rw [Run.entered init]
  cases eq : r.result <;> rw [eq] at trace
  · obtain ⟨n,t,lt,steps,ret⟩ := trace
    rw [steps.run (Nat.le_of_lt lt)]
    cases d : r.fuel - n with
    | zero => omega
    | succ => rw [runSteps,ret]; rfl
  · obtain ⟨n,t,u,lt,steps,edge,_,trap⟩ := trace
    rw [steps.run (by omega : n ≤ r.fuel)]
    have pos : r.fuel - n = r.fuel - n - 2 + 2 := by omega
    rw [pos,runSteps,edge]
    simp only [runSteps,trap]
    rfl

namespace ReturnRoot
open Perceus.RcSound

def source : AnfModule :=
  ⟨[{name := "identity",params := [(0,.owned)],body := .ret (.var 0)}],0⟩
def rc := perceusCompileModule source
def code := linked rc

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

theorem wf : checkModuleWf code = true := by
  rw [code,linked_wf_suffix]
  decide +kernel

private def initial (x : UInt64) (vs : Arenas) : ExecState :=
  { funcId := code.entryFunc,blkId := 0,pc := 0,regs := #[x,0],frames := [],arenas := vs,snaps := [] }

private def log (x : UInt64) : List ObserveSnap :=
  [{obsId := 100,funcId := code.entryFunc,blkId := 0,pc := 0,regs := #[x,0]}]

private def ready (x : UInt64) (vs : Arenas) :=
  { initial x vs with pc := 1, snaps := log x }

private theorem trace (x : UInt64) (vs : Arenas) :
    start (CompositionalLink.closedEnv code) code.entryFunc [x] #[] vs = some (initial x vs) ∧
    stepState code (initial x vs) = some (.next (ready x vs)) ∧
    stepState code (ready x vs) = some (.returned x vs (log x)) := by
  rw [← indexedStep_eq]
  exact ⟨by witness_refl,by witness_refl,by witness_refl⟩

private theorem self {w : World} (ok : HeapOK w) : Preserved w.views w.views :=
  ⟨ok.spatial,rfl,fun _ v hv => ⟨v,hv,rfl,rfl,rfl,fun _ => rfl⟩⟩

/-- No small-word, type, or scalar assumption on the source argument.
The very same injection decodes the result and all guest bytes survive. -/
theorem lower_image {xs : List PureVal} {v : RcVal} {h : RcHeap} {k : Nat}
    {args : AbiWords} {w : World}
    (run : evalRcModule k rc xs = .ok (v,h)) (packed : PackedImage xs args w) :
    ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.exec code ∧ r.safe code ∧ r.decoded v h := by
  rcases xs with _|⟨a,_|⟨b,bs⟩⟩
  · contradiction
  case cons.cons => contradiction
  unfold PackedImage at packed
  rw [encodeArgs,encodeArgs] at packed
  cases e : encodeVal {} a with
  | mk u g =>
    simp only [e] at packed
    obtain ⟨ρ,im,words⟩ := packed
    cases args with
    | nil => contradiction
    | cons x tail =>
      change EncodedWord w ρ u x ∧ EncodedList w ρ [] tail at words
      obtain ⟨word,empty⟩ := words
      cases tail with
      | cons => contradiction
      | nil =>
        have success : evalRcModule 1 rc [a] = .ok (u,g) := by
          simp only [evalRcModule,encodeArgs,e]
          try rfl
        rcases evalRcModule_prefix success k with timeout | same
        · rw [timeout] at run; contradiction
        cases same.symm.trans run
        let r : Run := ⟨[x],w,2,w.views,log x,.answer x⟩
        have safe : r.safe code := by
          obtain ⟨s,t,u⟩ := trace x w.views
          exact ⟨_,s,1,_,by exact Nat.lt_succ_self 1,.step t (self im.valid) (.zero _ (self im.valid)),u⟩
        exact ⟨r,rfl,rfl,Run.exec_of_safe safe,safe,self im.valid,w,rfl,im.valid,ρ,im,word⟩

theorem lower {xs : List PureVal} {v : RcVal} {h : RcHeap} {k : Nat}
    {args : AbiWords} {w : World}
    (run : evalRcModule k rc xs = .ok (v,h)) (packed : PackedArgs xs args w) :
    ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.exec code ∧ r.safe code ∧ r.decoded v h :=
  lower_image run packed.2

end ReturnRoot
end Sinter.Assurance
