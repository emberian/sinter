/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringDischarge
import Sinter.Assurance.LoweringWitness

/-! Exact execution and decoding for literal results on arbitrary packed
worlds. The machine trace is independent of the payload range. -/
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

namespace Sinter.Assurance.Lowering
open Ir Perceus Perceus.RcSound Cert Cert.LogicalRelation

/-- A let binding can declare a vector local, so the signature check
depends on the body and stays a premise. -/
theorem single_wf {b : AnfExp} (scope : Syntax.body (single b) [] [] b = true)
    (clean : NoShadowExp {} b = true) (abi : ScalarABI (single b)) : PureWf (single b) := by
  refine ⟨⟨Nat.zero_lt_succ _,?_⟩,abi⟩
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  exact ⟨clean,scope⟩

/-- An odd ABI word cannot be a raw box, even if the decoder is allowed
to choose an entirely different logical world for the returned bytes. -/
theorem encoded_tag_iff {w : World} (ok : HeapOK w) (ρ : HeapInjection.Injection) (x : UInt64) :
    EncodedWord w ρ (.scalar x) (tagScalar x) ↔
      x.toNat < 2^63 ∨ -(2^61) ≤ x.toInt64.toInt ∧ x.toInt64.toInt < 0 := by
  refine ⟨?_,fun range => .inl ⟨range,rfl⟩⟩
  rintro (⟨range,_⟩ | ⟨b,atB,_⟩)
  · exact range
  have aligned := (ok.bounds _ _ atB).2.1
  have bit := beq_iff_eq.mp (isTaggedScalar_tagScalar x)
  have odd := congrArg UInt64.toNat bit
  rw [UInt64.toNat_and,show (1 : UInt64).toNat = 2^1-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at odd
  omega

/-- The guard needs only zero reflection. Small negatives can lose a
sign bit without becoming zero. The sole nonzero collision is bit 63. -/
theorem Taggable.guard {x : UInt64} (fit : Taggable x) :
    untagScalar (tagScalar x) = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  rw [Scalar.untag_tag_mask] at h
  have low := congrArg UInt64.toNat h
  rw [UInt64.toNat_and,show (0x7fffffffffffffff : UInt64).toNat = 2^63-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at low
  change x.toNat % 2^63 = 0 at low
  have max := x.toNat_lt
  have cases' : x = 0 ∨ x = 0x8000000000000000 := by
    rw [← UInt64.toNat_inj,← UInt64.toNat_inj]
    change x.toNat = 0 ∨ x.toNat = 2^63
    omega
  rcases cases' with rfl | rfl
  · rfl
  · exact absurd fit (by unfold Taggable; decide)

private theorem scalar_words {w : World} {ρ : HeapInjection.Injection}
    (xs : List UInt64) (fit : ∀ x ∈ xs, Taggable x) (ws : AbiWords) :
    EncodedList w ρ (xs.map RcVal.scalar) ws ∧ CanonicalWords (xs.map RcVal.scalar) ws ↔
      ws = xs.map tagScalar := by
  induction xs generalizing ws with
  | nil => cases ws <;> simp [EncodedList,CanonicalWords]
  | cons x xs ih =>
    have hx := fit x (List.mem_cons_self ..)
    have tail := ih (fun y hy => fit y (List.mem_cons_of_mem _ hy))
    cases ws with
    | nil => simp [EncodedList]
    | cons y ys =>
      constructor
      · rintro ⟨⟨_,enc⟩,⟨head,canon⟩⟩
        rw [List.map_cons,head hx,(tail ys).mp ⟨enc,canon⟩]
      · intro eq
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨enc,canon⟩ := (tail _).mpr rfl
        exact ⟨⟨.inl ⟨hx,rfl⟩,enc⟩,fun _ => rfl,canon⟩

/-- The unique ABI word vector for any number of immediate arguments.
The result holds even when the world also contains boxes of those values. -/
theorem scalar_args {w : World} (ok : HeapOK w) (limit : HeapLimit w)
    (xs : List UInt64) (fit : ∀ x ∈ xs, Taggable x) (ws : AbiWords) :
    ScalarArgs (xs.map PureVal.scalar) ws w ↔ ws = xs.map tagScalar := by
  have encode : encodeArgs {} (xs.map PureVal.scalar) = (xs.map RcVal.scalar,{}) := by
    clear fit
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,encodeArgs,ih]; rfl
  unfold ScalarArgs
  rw [encode]
  constructor
  · rintro ⟨_,_,_,enc,canon,_⟩
    exact (scalar_words xs fit ws).mp ⟨enc,canon⟩
  · intro eq
    obtain ⟨_,ρ,im,_⟩ := packed_nil ok limit
    obtain ⟨enc,canon⟩ := (scalar_words (w := w) (ρ := ρ) xs fit ws).mpr eq
    exact ⟨limit,ρ,im,enc,canon,fun _ _ _ live => by simp [RcHeap.getCell] at live⟩

theorem scalar_nil {w : World} (ok : HeapOK w) (limit : HeapLimit w) : ScalarArgs [] [] w :=
  (scalar_args ok limit [] (by simp) []).mpr rfl

theorem scalar_input {w : World} (ok : HeapOK w) (limit : HeapLimit w)
    {x : UInt64} (fit : Taggable x) : ScalarArgs [.scalar x] [tagScalar x] w :=
  (scalar_args ok limit [x] (by simpa using fit) _).mpr rfl

namespace Literal

def source (x : UInt64) := single (.ret (.scalar x))
def code (x : UInt64) := image (source x)

theorem valid (x : UInt64) :
    PureWf (source x) ∧ TableFits (perceusCompileModule (source x)) ∧
    TaggedSteps (perceusCompileModule (source x)) [] ∧
    evalRcModule 1 (perceusCompileModule (source x)) [] = .ok (.scalar x,{}) ∧
    checkModuleWf (code x) = true := by
  have check : checkModuleWf (code x) = true := by
    rw [code,image,linked_wf_suffix]; witness_refl
  refine ⟨single_wf rfl rfl rfl,TableFits.of_wf check,?_,rfl,check⟩
  intro d hd _
  obtain rfl := Option.some.inj hd
  exact InRange.ret

def output (x : UInt64) (w : World) : Run :=
  ⟨[],w,3,w.views,[{obsId := 100,funcId := (code x).entryFunc,blkId := 0,pc := 0,regs := #[0,0]}],
    .answer (tagScalar x)⟩

variable {w : World}

theorem safe (x : UInt64) (ok : HeapOK w) : (output x w).safe (code x) := by
  let m := code x
  let s := HeapSim.initial m [] w.views
  let t := HeapSim.successor m s
  let u := HeapSim.successor m t
  have frame := Preserved.refl ok.spatial
  have hs : Preserved w.views s.arenas := by rw [show s.arenas = w.views by witness_refl]; exact frame
  have ht : Preserved w.views t.arenas := by rw [show t.arenas = w.views by witness_refl]; exact frame
  have hu : Preserved w.views u.arenas := by rw [show u.arenas = w.views by witness_refl]; exact frame
  refine ⟨s,by witness_refl,2,u,Nat.lt_succ_self _,?_,?_⟩
  · exact .step (t := t) (by rw [← indexedStep_eq]; witness_refl) hs
      (.step (by rw [← indexedStep_eq]; witness_refl) ht (.zero _ hu))
  · rw [← indexedStep_eq]; witness_refl

theorem decoded_iff (x : UInt64) (packed : PackedArgs [] [] w) :
    (output x w).decoded (.scalar x) {} ↔
      x.toNat < 2^63 ∨ -(2^61) ≤ x.toInt64.toInt ∧ x.toInt64.toInt < 0 := by
  constructor
  · rintro ⟨_,z,_,ok,ρ,_,word⟩
    exact (encoded_tag_iff ok ρ x).mp word
  · obtain ⟨_,ρ,im,_⟩ := packed
    exact fun range => ⟨Preserved.refl im.valid.spatial,w,rfl,im.valid,ρ,im,
      (encoded_tag_iff im.valid ρ x).mpr range⟩

/-- This characterizes *all* successful budgets and includes guest views.
Use the reverse replay to rule out any alternative decoding. -/
theorem physical_iff (x : UInt64) (packed : PackedArgs [] [] w) :
    (∃ r : Run, r.args = [] ∧ r.initial = w ∧ r.safe (code x) ∧ r.decoded (.scalar x) {}) ↔
      x.toNat < 2^63 ∨ -(2^61) ≤ x.toInt64.toInt ∧ x.toInt64.toInt < 0 := by
  obtain ⟨ρ,im,_⟩ := packed.2
  have trace := safe x im.valid
  rw [← decoded_iff x packed]
  constructor
  · rintro ⟨r,a,b,steps,dec⟩
    exact (Run.replay steps dec a b (Run.exec_of_safe trace)).2
  · exact fun dec => ⟨output x w,rfl,rfl,trace,dec⟩

theorem steps_iff (x : UInt64) :
    ScalarSteps (perceusCompileModule (source x)) [] ↔ Taggable x := by
  refine ⟨fun range => ?_,fun fit => ⟨(valid x).2.2.1,?_⟩⟩
  · exact range.2 _ rfl rfl _ .refl x rfl
  · intro d hd _
    obtain rfl := Option.some.inj hd
    exact Along.ret (FitsAtom.literal fit)

/-- For every literal, including signed immediates, the source domain
coincides exactly with existence of a safe, correctly decoded trace. -/
theorem scalar_iff (x : UInt64) (packed : ScalarArgs [] [] w) :
    ScalarSteps (perceusCompileModule (source x)) [] ↔
      ∃ r : Run, r.args = [] ∧ r.initial = w ∧ r.safe (code x) ∧ r.decoded (.scalar x) {} :=
  (steps_iff x).trans (physical_iff x packed.packed).symm

open Frontend

/-- Last literal before the frontend switches to its large-Nat path. -/
def kernel : KEnv := {decls := [.defn (.mkSimple "main") [] (.const (.mkSimple "Nat") [])
  (.lit (.natVal (2^62-1))) none]}

/-- The upper immediate boundary survives the production frontend,
ownership insertion, linking and execution on any formatted heap. -/
theorem kernel_run (ok : HeapOK w) (limit : HeapLimit w) :
    let x : UInt64 := 0x3fffffffffffffff
    ∃ p rc, compileKernelToAnf kernel (.mkSimple "main") = .ok (p,rc) ∧
      rc = perceusCompileModule p ∧ PureWf p ∧ TableFits rc ∧
      ScalarSteps rc [] ∧ ScalarArgs [] [] w ∧
      evalRcModule 1 rc [] = .ok (.scalar x,{}) ∧
      checkModuleWf (linked rc) = true ∧
      ∃ r : Run, r.args = [] ∧ r.initial = w ∧ r.result = .answer (tagScalar x) ∧
        r.exec (linked rc) ∧ r.safe (linked rc) ∧ r.decoded (.scalar x) {} := by
  intro x
  let p : AnfModule := ⟨[{
    name := "main",params := [],body := .ret (.scalar x),
    nextFreshId := 0,origin := some {decl := .mkSimple "main"}}],0⟩
  let rc := perceusCompileModule p
  have same : linked rc = code x := by witness_refl
  have check : checkModuleWf (linked rc) = true := by rw [same]; exact (valid x).2.2.2.2
  have pack := scalar_nil ok limit
  have fit : Taggable x := .inl (by unfold x; decide)
  refine ⟨p,rc,by witness_refl,rfl,?_,TableFits.of_wf check,?_,pack,rfl,check,?_⟩
  · refine ⟨⟨Nat.zero_lt_succ _,?_⟩,rfl⟩
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨rfl,rfl⟩
  · constructor <;> intro d hd _ <;> obtain rfl := Option.some.inj hd
    · exact InRange.ret
    · exact Along.ret (FitsAtom.literal fit)
  · rw [same]
    have trace := safe x ok
    exact ⟨output x w,rfl,rfl,rfl,Run.exec_of_safe trace,trace,(decoded_iff x pack.packed).mpr fit⟩

end Literal
end Sinter.Assurance.Lowering
