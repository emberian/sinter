/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.WholeSystemSpec
import Sinter.Assurance.FrontendMasked
import Sinter.Assurance.ScalarStages

/-! Trace refinement from a decoded declaration to the two installed files.
An erased argument can occur anywhere around the live root. The caller can
pass an entire value graph, including boxed words and shared fields. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

namespace Sinter.Assurance.Project
open Sinter.Ir Sinter.Perceus Sinter.Perceus.RcSound Sinter.Frontend Sinter.Cert
open LogicalRelation Erasure CicErasureSim

structure Metadata where
  name : String
  fresh : Nat
  origin : Option WorkerOrigin

def program (d : Metadata) : AnfModule :=
  ⟨[{name := d.name, params := [(0,.owned)], body := .ret (.var 0), nextFreshId := d.fresh,
     signature := {slots := [(0,.scannedPtr 0,false)],result := .scannedPtr 0}, origin := d.origin}],0⟩

def rc (d : Metadata) := perceusCompileModule (program d)
def code (d : Metadata) := linked (rc d)

variable {d : Metadata} {env : KEnv} {entry : KName} {b : Images} {fmt : ElfFormat}

theorem wf (d : Metadata) : checkModuleWf (code d) = true := by
  rw [code,linked_wf_suffix]
  witness_refl

theorem accepted (d : Metadata) : RcSound.accepted (program d) = true := by
  rw [RcSound.accepted,checkPerceusModule,Bool.and_eq_true]
  refine ⟨by witness_refl,?_⟩
  simp only [program,perceusCompileModule,compileDeclsIndexed_eq,List.map_cons,List.map_nil,
    checkDecls, Bool.and_true, checkDecl, Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨rfl,rfl,by simp⟩,by witness_refl⟩

private def initial (d : Metadata) (x : UInt64) (vs : Arenas) : ExecState :=
  {funcId := (code d).entryFunc,blkId := 0,pc := 0,regs := #[x,0],frames := [],arenas := vs,snaps := []}

private def log (d : Metadata) (x : UInt64) : List ObserveSnap :=
  [{obsId := 100,funcId := (code d).entryFunc,blkId := 0,pc := 0,regs := #[x,0]}]

private def ready (d : Metadata) (x : UInt64) (vs : Arenas) :=
  { initial d x vs with pc := 1, snaps := log d x }

theorem safe (d : Metadata) (x : UInt64) {w : World} (ok : HeapOK w) :
    Run.safe ⟨[x],w,2,w.views,log d x,.answer x⟩ (code d) := by
  have iso := Preserved.refl ok.spatial
  refine ⟨initial d x w.views,by witness_refl,1,ready d x w.views,by exact Nat.lt_succ_self 1,
    .step ?_ iso (.zero _ iso),?_⟩
  all_goals rw [← indexedStep_eq]; witness_refl

/-- All compiled source events with a single live slot. The metadata
appears in the optimization and emission inputs, but never in the ABI. -/
theorem realized {l r : Mask}
    (src : ProjectionBody env entry l r) (left : l.count false = 0) (right : r.count false = 0)
    (compiled : compileKernelToAnf env entry = .ok (program d,rc d)) :
    Realized env entry (program d) (rc d) := by
  refine src.production (d := (program d).funcs.head!) (x := 0) compiled rfl ?_ ?_ ?_ rfl
  · intro u hu
    exact List.mem_singleton.mp hu
  · change 1 = _
    simp [List.count_append,left,right]
  · rw [left]; rfl

/-- For every packed root the machine returns exactly the incoming word.
No uniqueness of the physical encoding is needed. -/
theorem physical {xs : List PureVal} {v : RcVal} {h : RcHeap} {k : Nat}
    {args : AbiWords} {w : World}
    (run : evalRcModule k (rc d) xs = .ok (v,h)) (packed : PackedImage xs args w) :
    ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.safe (code d) ∧ r.decoded v h ∧
      r.final = w.views ∧ ∃ x, args = [x] ∧ r.result = .answer x := by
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
        have success : evalRcModule 1 (rc d) [a] = .ok (u,g) := by
          simp only [evalRcModule,encodeArgs,e]
          try rfl
        rcases evalRcModule_prefix success k with timeout | same
        · rw [timeout] at run; contradiction
        cases same.symm.trans run
        exact ⟨_,rfl,rfl,safe d x im.valid,
          ⟨Preserved.refl im.valid.spatial,w,rfl,im.valid,ρ,im,word⟩,rfl,x,rfl,rfl⟩

/-- Replaying a projection neither changes a single arena byte nor
allocates a new root. In particular the reply is pointer-identical. -/
def SameRoot (c : Call) (r : Run) :=
  r.final = c.world.views ∧ ∃ x, c.words = [x] ∧ r.result = .answer x

theorem execute {c : Call}
    (proof : Realized env entry (program d) (rc d))
    (valid : c.valid env entry (program d)) :
    ∃ r, Executed (program d) (rc d) c r ∧ SameRoot c r := by
  obtain ⟨ev,inputs,pack⟩ := valid
  obtain ⟨v,rep,k,run⟩ := proof.2.2 _ _ ev inputs
  obtain ⟨u,h,own⟩ := owned_of_checked (m := program d) (rc := rc d) (accepted d) run
  obtain ⟨n,stable⟩ := own.stable
  obtain ⟨z,a,w,ok,dec,same⟩ := physical (d := d) (stable n (Nat.le_refl _)) pack.packed.2
  exact ⟨z,Executed.of_safe rep run own a w ok dec,same⟩

end Sinter.Assurance.Project
