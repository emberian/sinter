/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringLiteral

/-! The general heap decoder admits two words for one narrow scalar. A guard
tests the payload bits of the word it receives, so the boxed form of zero
takes the nonzero arm. The source path has no primitive, and every scalar
on it is a small immediate. -/
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

namespace Sinter.Assurance.Lowering
open Ir Perceus Perceus.RcSound Cert Cert.LogicalRelation

/-- A tagged return must agree on the low 63 bits. The box alternative
needs an aligned address. Signed and unsigned interpretations can differ. -/
theorem encoded_tag_eq {w : World} (ok : HeapOK w) {ρ : HeapInjection.Injection} {x y : UInt64}
    (enc : EncodedWord w ρ (.scalar x) (tagScalar y)) : tagScalar y = tagScalar x := by
  rcases enc with ⟨_,eq⟩ | ⟨b,atB,_⟩
  · exact eq
  exfalso
  have aligned := (ok.bounds _ _ atB).2.1
  have bit := beq_iff_eq.mp (isTaggedScalar_tagScalar y)
  have odd := congrArg UInt64.toNat bit
  rw [UInt64.toNat_and,show (1 : UInt64).toNat = 2^1-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at odd
  omega

/-- Package a returned word as a run with its actual final memory. The
module is a variable, so this argument never evaluates a lowered image. -/
theorem answer_run {m : SinterModule} {n : Nat} {args : AbiWords} {w : World} {y : UInt64}
    (obs : Scalar.Checks.returnedWord (evalModule n m args w.views) = some y) :
    ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.result = .answer y ∧ r.exec m := by
  cases e : evalModule n m args w.views with
  | none => rw [e] at obs; contradiction
  | some o =>
    rw [e] at obs
    cases o with
    | next => contradiction
    | trapped => contradiction
    | returned v mem log =>
      obtain rfl := Option.some.inj obs
      exact ⟨⟨args,w,n,mem,log,.answer v⟩,rfl,rfl,rfl,e⟩

/-- Canonical argument words have the source branch decision, even
when the same world contains an unscanned box for that value. -/
theorem scalar_guard {x y : UInt64} {w : World} (fit : Taggable x)
    (pack : ScalarArgs [.scalar x] [y] w) :
    y = tagScalar x ∧ (untagScalar y = 0 ↔ x = 0) := by
  obtain ⟨_,_,_,_,canon,_⟩ := pack
  have eq : y = tagScalar x := canon.1 fit
  exact ⟨eq,by rw [eq]; exact fit.guard⟩

namespace Boxed

def source : AnfModule :=
  ⟨[{name := "main",params := [(0,.owned)],
     body := .ifScalar (.var 0) (.ret (.scalar 42)) (.ret (.scalar 7))}],0⟩
def code := image source

def block : Block := {tag := 0,scan := [],raw := [0]}

/-- A formatted arena whose only object is an unscanned box of zero. -/
def view : ArenaView :=
  {basePtr := 0x100000,maskPow2Minus1 := 255,byteLen := 256
   bytes := ByteArray.mk ⟨([152,256] ++ List.replicate 14 0 ++ [packSplitObjHdr 1 0 0 1,0] ++
     List.replicate 16 0).foldr SinterFunc.prependWord []⟩}

def work : ArenaView := (Runtime.mkFreshHeapArenas 256 64)[1]!

def world : World := ⟨[(128,block)],token 128,{heap := {},participants := 0},view,#[view,work]⟩

private theorem at_iff {p : UInt64} {b : Block} : world.At p b ↔ p = 128 ∧ b = block := by
  simp [World.At,world]

theorem world_ok : HeapOK world ∧ HeapLimit world := by
  refine ⟨⟨rfl,⟨8,rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,by unfold HeapLimit; decide +kernel⟩
  · have geometry : view.wf = true ∧ work.wf = true ∧
        view.basePtr.toNat + view.bytes.size ≤ work.basePtr.toNat ∧
        work.basePtr.toNat + work.bytes.size ≤ 2^64 := by decide +kernel
    obtain ⟨hv,hu,dis,cap⟩ := geometry
    intro i a h
    obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
    change i < 2 at lt
    have which : i = 0 ∨ i = 1 := by omega
    rcases which with rfl | rfl
    · refine ⟨hv,Nat.le_trans dis (by omega),?_⟩
      intro j b hj ne
      obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp hj
      change j < 2 at lt
      obtain rfl : j = 1 := by omega
      exact .inl dis
    · refine ⟨hu,cap,?_⟩
      intro j b hj ne
      obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp hj
      change j < 2 at lt
      obtain rfl : j = 0 := by omega
      exact .inr dis
  · intro p pos
    by_cases here : (128 : UInt64) = p
    · subst here
      exact ⟨block,at_iff.mpr ⟨rfl,rfl⟩,rfl⟩
    · have none : world.owners p = 0 := by simp [world,token,here]
      omega
  · intro p a b ha hb
    rw [(at_iff.mp ha).2,(at_iff.mp hb).2]
  · decide +kernel
  · intro p a q b ha hb ne
    exact (ne ((at_iff.mp ha).1.trans (at_iff.mp hb).1.symm)).elim
  · intro p b hb
    obtain ⟨rfl,rfl⟩ := at_iff.mp hb
    decide +kernel
  · intro p b hb _
    obtain ⟨rfl,rfl⟩ := at_iff.mp hb
    decide +kernel
  · intro p b hb i w hw
    obtain ⟨rfl,rfl⟩ := at_iff.mp hb
    match i with
    | 0 => cases hw; decide +kernel
    | 1 => cases hw; decide +kernel
    | n+2 => simp [block,Block.words,Block.fields] at hw
  · intro p b q hb mem _
    obtain ⟨rfl,rfl⟩ := at_iff.mp hb
    cases mem
  · intro p b i hb sl
    obtain ⟨rfl,rfl⟩ := at_iff.mp hb
    cases sl
  · intro p b q c i hb _ sl _
    obtain ⟨rfl,rfl⟩ := at_iff.mp hb
    cases sl

private theorem physical : Physical {} (fun _ => 0) world := by
  have free (a : Nat) : ({} : RcHeap).getCell a = .free := getCell_out_of_bounds _ (by simp)
  exact ⟨world_ok.1,fun i _ busy => False.elim (busy (free i)),
    fun i _ _ live => by rw [free] at live; contradiction⟩

/-- Both words satisfy the packing relation for the same source value. -/
theorem packed :
    PackedArgs [.scalar 0] [tagScalar 0] world ∧ PackedArgs [.scalar 0] [128] world := by
  refine ⟨⟨world_ok.2,?_⟩,⟨world_ok.2,?_⟩⟩
  · change ∃ ρ, Physical {} ρ world ∧ EncodedList world ρ [.scalar 0] [tagScalar 0]
    exact ⟨_,physical,.inl ⟨.inl (by decide),rfl⟩,trivial⟩
  · change ∃ ρ, Physical {} ρ world ∧ EncodedList world ρ [.scalar 0] [128]
    exact ⟨_,physical,.inr ⟨block,at_iff.mpr ⟨rfl,rfl⟩,rfl,rfl⟩,trivial⟩

theorem valid :
    PureWf source ∧ TableFits (perceusCompileModule source) ∧
    TaggedSteps (perceusCompileModule source) [.scalar 0] ∧
    evalRcModule 8 (perceusCompileModule source) [.scalar 0] = .ok (.scalar 7,{}) ∧
    checkModuleWf code = true := by
  have check : checkModuleWf code = true := by
    rw [code,image,linked_wf_suffix]; witness_refl
  refine ⟨⟨⟨by decide,?_⟩,rfl⟩,TableFits.of_wf check,?_,rfl,check⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨?_,rfl⟩
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,BitSet.contains_empty]
  · intro d hd _
    obtain rfl := Option.some.inj hd
    show InRange _ (.exp _ _ [] (.ifScalar (.var 0) (.drop 0 (.ret (.scalar 42)))
      (.drop 0 (.ret (.scalar 7)))) [])
    refine InRange.step (by trivial) ?_
    intro q edge
    cases edge with
    | branch => split <;> exact InRange.drop fun _ _ => InRange.ret

theorem steps : ScalarSteps (perceusCompileModule source) [.scalar 0] := by
  refine ⟨valid.2.2.1,?_⟩
  intro d hd _
  obtain rfl := Option.some.inj hd
  show Along _ (.exp _ _ [] (.ifScalar (.var 0) (.drop 0 (.ret (.scalar 42)))
    (.drop 0 (.ret (.scalar 7)))) []) Point.representable
  refine Along.step ?_ ?_
  · intro x h
    change Except.ok (RcVal.scalar 0) = Except.ok (RcVal.scalar x) at h
    cases h
    exact .inl (by decide)
  · intro q edge
    cases edge with
    | branch =>
      split <;> exact Along.drop fun _ _ => Along.ret (FitsAtom.literal (.inl (by decide)))

theorem boxed_excluded : ¬ ScalarArgs [.scalar 0] [128] world := by
  intro pack
  have bad := (scalar_guard (.inl (by decide)) pack).1
  exact absurd bad (by decide)

private def answer : Option StepOutcome → Option (UInt64 × Arenas)
  | some (.returned y vs _) => some (y,vs)
  | _ => none

private theorem zero_obs (vs : Arenas) :
    answer (evalModule 64 code [tagScalar 0] vs) = some (tagScalar 7,vs) := by
  rw [code,evalModule_eq_indexed]; witness_refl

/-- The canonical zero selects the source arm. On any formatted arena
pair, the linked execution is safe and preserves the heap byte for byte. -/
theorem tagged_run {w : World} (ok : HeapOK w) (limit : HeapLimit w)
    (pair : w.views.size ≤ 2) :
    ScalarArgs [.scalar 0] [tagScalar 0] w ∧
    ∃ r : Run, r.args = [tagScalar 0] ∧ r.initial = w ∧ r.result = .answer (tagScalar 7) ∧
      r.exec code ∧ r.safe code ∧ r.decoded (.scalar 7) {} := by
  refine ⟨scalar_input ok limit (.inl (by decide)),?_⟩
  have obs := zero_obs w.views
  cases ev : evalModule 64 code [tagScalar 0] w.views with
  | none => rw [ev] at obs; contradiction
  | some o =>
    rw [ev] at obs
    cases o with
    | next | trapped => contradiction
    | returned y mem log =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj obs)
      obtain ⟨_,ρ,im,_⟩ := packed_nil ok limit
      let r : Run := ⟨[tagScalar 0],w,64,w.views,log,.answer (tagScalar 7)⟩
      have exec : r.exec code := ev
      exact ⟨r,rfl,rfl,rfl,exec,HeapSim.successful (y := tagScalar 7) rfl ok.spatial pair exec,
        Preserved.refl ok.spatial,w,rfl,ok,ρ,im,.inl ⟨.inl (by decide),rfl⟩⟩

private theorem tagged_obs :
    Scalar.Checks.returnedWord (evalModule 64 code [tagScalar 0] world.views) =
      some (tagScalar 7) := by
  rw [code,evalModule_eq_indexed]; witness_refl

private theorem boxed_obs :
    Scalar.Checks.returnedWord (evalModule 64 code [128] world.views) =
      some (tagScalar 42) := by
  rw [code,evalModule_eq_indexed]; witness_refl

local macro "#tooth " id:ident " : " t:term " := " prf:term : command =>
  `(theorem $id : $t := $prf)

/- The tagged word takes the source arm. The boxed word for the
same value returns the other literal, on a safe run that releases the box. -/
#tooth tooth_boxed_guard :
    Scalar.Checks.returnedWord (evalModule 64 code [tagScalar 0] world.views) =
      some (tagScalar 7) ∧
    ∃ r : Run, r.args = [128] ∧ r.initial = world ∧ r.result = .answer (tagScalar 42) ∧
      r.exec code ∧ r.safe code ∧ ¬ r.decoded (.scalar 7) {} := by
  obtain ⟨r,args,init,answer,exec⟩ := answer_run boxed_obs
  refine ⟨tagged_obs,r,args,init,answer,exec,
    HeapSim.successful answer (by rw [init]; exact world_ok.1.spatial)
      (by rw [init]; exact (by decide : world.views.size ≤ 2)) exec,?_⟩
  rintro ⟨_,z,_,ok,word⟩
  rw [answer] at word
  obtain ⟨ρ,_,enc⟩ := word
  exact absurd (encoded_tag_eq ok enc) (by decide)

/-- Validation of the image and a bound on every literal cannot close
the heap stage. The packing relation itself has to fix the word. -/
theorem encoding_obstruction :
    ¬ (∀ {p xs v h k} (r : Run), PureWf p → TableFits (perceusCompileModule p) →
      TaggedSteps (perceusCompileModule p) xs → checkModuleWf (image p) = true →
      evalRcModule k (perceusCompileModule p) xs = .ok (v,h) →
      PackedArgs xs r.args r.initial → r.exec (image p) → r.decoded v h) := by
  intro heap
  obtain ⟨wf,fit,range,run,check⟩ := valid
  obtain ⟨_,r,args,init,_,exec,_,bad⟩ := tooth_boxed_guard
  exact bad (heap r wf fit range check run (by rw [args,init]; exact packed.2) exec)

end Boxed
end Sinter.Assurance.Lowering
