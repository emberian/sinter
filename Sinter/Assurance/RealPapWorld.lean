/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.RealPapLink

/-! An inhabited world with both workers reachable. Each closure has a
separate physical address, shared slot, and capture. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
namespace Sinter.Assurance.RealPap
open Sinter.Perceus hiding ValRel
open Sinter.Ir Sinter.Cert.LogicalRelation Sinter.Cert.CompositionalLink
open OpenArrow

def view : ArenaView :=
  ⟨0x100000,255,256,ByteArray.mk (Array.replicate 128 0 ++
    #[0,0,0,0,254,255,2,0, 1,0,4,0,2,0,0,0, 85,0,0,0,0,0,0,0,
      0,0,0,0,254,255,2,0, 3,0,4,0,2,0,0,0, 199,0,0,0,0,0,0,0] ++ Array.replicate 96 0)⟩

def heap : World :=
  ⟨[(128,block false 42 0),(152,block true 99 1)],empty,Example.papWorld.gc,view,#[view]⟩

private theorem cells {w b} : heap.At w b ↔
    (w = 128 ∧ b = block false 42 0) ∨ (w = 152 ∧ b = block true 99 1) := by
  simp [World.At,heap]

theorem heapOK : HeapOK heap := by
  refine ⟨rfl,⟨8,rfl⟩,?_,fun _ h => (Nat.lt_irrefl _ h).elim,?_,by decide +kernel,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro i v h
    obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp h
    change i < 1 at lt
    obtain rfl : i = 0 := by omega
    subst v
    refine ⟨(by decide +kernel : heap.heap.wf = true),
      (by decide +kernel : heap.heap.basePtr.toNat + heap.heap.bytes.size ≤ 2^64),?_⟩
    intro j u hj ne
    have bound := (getElem?_eq_some_iff.mp hj).1
    change j < 1 at bound
    omega
  · intro p a b l r
    rcases cells.mp l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases cells.mp r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> first | rfl | contradiction
  · intro p a q b l r ne
    rcases cells.mp l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases cells.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      first | exact (ne rfl).elim | decide +kernel
  · intro p b loc
    rcases cells.mp loc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  · intro p b loc sl
    rcases cells.mp loc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction
  · intro p b loc i w h
    rcases cells.mp loc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      match i with
      | 0 | 1 | 2 => cases h; decide +kernel
      | n+3 => simp [block,Block.words,Block.fields] at h
  · intro p b q loc mem even
    rcases cells.mp loc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [block] at mem <;> rcases mem with rfl|rfl <;> contradiction
  · intro p b i loc sl
    rcases cells.mp loc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> (cases sl; decide +kernel)
  · intro p a q b i l r sa sb
    rcases cells.mp l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases cells.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [block] at sa sb <;> first | rfl | omega

theorem first : heap.At 128 (block false 42 0) := cells.mpr (.inl ⟨rfl,rfl⟩)
theorem second : heap.At 152 (block true 99 1) := cells.mpr (.inr ⟨rfl,rfl⟩)
theorem valid : Example.noRoots.Valid heap := ⟨fun _ => Nat.le_refl _,fun _ => Nat.zero_le _⟩

/-- Additional client procedures may be installed beyond the checked
module. Both old targets keep their original worker rows and slots. -/
def extended (ds : List AnfFunDecl) (fs : Array SinterFunc) : Language :=
  {lang with
    pureCode := source.funcs ++ ds
    machine := closedEnv {code with funcs := code.funcs ++ fs}}

theorem appended (ds : List AnfFunDecl) (fs : Array SinterFunc) (s : Bool) :
    InstalledAt (extended ds fs) s :=
  ⟨.append _ _,rfl,by cases s <;> rfl,rfl⟩

/-- Both function types hold at every index in the enlarged tables. -/
theorem bothTyped (ds : List AnfFunDecl) (fs : Array SinterFunc) (k : Nat) :
    ValRel (extended ds fs) k unary (pap false 42) 128 heap ∧
    ValRel (extended ds fs) k (.arrow unary unary) (pap true 99) 152 heap :=
  ⟨installedArrow (appended ds fs false) first (by decide) (fun _ => rfl) k,
   installedArrow (appended ds fs true) second (by decide) (by simp) k⟩

/-- Independently supplied suffixes require no reachability or value
hypothesis. The dispatcher can only reach its original targets here.
This theorem does not assert static validity of the suffix. -/
theorem callbackAppended (fs : Array SinterFunc)
    (x : UInt64) (small : x.toNat < 2^63) :
    ∃ k n p views last a b,
      evalModule k {code with funcs := code.funcs ++ fs, entryFunc := 107} [152,128] heap.views =
        some (.returned p views a) ∧
      evalModule n {code with funcs := code.funcs ++ fs, entryFunc := 107} [p,tagScalar x] views =
        some (.returned (tagScalar 42) last b) := by
  obtain ⟨U,p,V,outer,inner,_⟩ := both (appended [] fs) heapOK valid rfl second first (by decide) (by decide) small
  obtain ⟨k,a,l⟩ := outer.closed (m := {code with funcs := code.funcs ++ fs}) rfl
  obtain ⟨n,b,r⟩ := inner.closed (m := {code with funcs := code.funcs ++ fs}) rfl
  exact ⟨k,n,p,U.views,V.views,a,b,l,r⟩

/-- The second worker transports a function implemented by the first.
The dispatcher then reads the function at the returned address using
the returned views. No heap, execution or interface premise remains. -/
theorem callback (x : UInt64) (small : x.toNat < 2^63) :
    ∃ k n p views last a b,
      evalModule k {code with entryFunc := 107} [152,128] heap.views =
        some (.returned p views a) ∧
      evalModule n {code with entryFunc := 107} [p,tagScalar x] views =
        some (.returned (tagScalar 42) last b) := by
  simpa only [Array.append_empty] using callbackAppended #[] x small

/-- The same new argument and worker arity give different results at
the two target indices. This uses the ordinary module entry. -/
theorem distinguish (x : UInt64) (small : x.toNat < 2^63) (ne : x ≠ 42) :
    ∃ a b,
      evalModule 47 code [128,tagScalar x] heap.views =
        some (.returned (tagScalar 42) heap.views a) ∧
      evalModule 47 code [152,tagScalar x] heap.views =
        some (.returned (tagScalar x) heap.views b) ∧ tagScalar x ≠ tagScalar 42 := by
  obtain ⟨a,left⟩ := (application heapOK valid rfl first (by decide) small 0).2.2.1
  obtain ⟨b,right⟩ := (application heapOK valid rfl second (by decide) small 0).2.2.1
  exact ⟨a,b,left,right,mt (tagged_order x 42 small (by decide)).1.mp ne⟩


/-- The invocation wrapper has the same arity as the registered workers.
Changing just the first PAP's function index to that wrapper must reach
the dispatch rejection edge. -/
def unregistered : Array ArenaView :=
  #[view.writeMasked .w64 128 8 (packPapMeta 4 2 1)]

set_option maxHeartbeats 3200000 in
theorem rejected :
    source.funcs[4]!.params.length = 2 ∧
    (match evalModule 47 code [128,tagScalar 13] unregistered with
      | some (.trapped 91 ..) => true
      | _ => false) = true := by
  refine ⟨rfl,?_⟩
  rw [evalModule_eq_indexed]
  decide +kernel

end Sinter.Assurance.RealPap
