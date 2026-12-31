/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalFlat
import Sinter.Assurance.OwnershipBoundary
import Sinter.Assurance.LoweringDischarge

/-! The flat reserve path in the production linked table. Only two
entry shapes are emitted. Factoring out the constants lets the symbolic
execution share one allocator path across all multiword strides. -/
set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 4000000
namespace Sinter.Assurance.HeapSim.Flat
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open Allocator (observe segment domainRow)
open OwnershipBoundary (reserveAt reserve_owned)
def code (k : Nat) (cap : UInt64) := linked (perceusCompileModule (reserveAt k cap))

private def single (cap : UInt64) := SinterFunc.ofSlots "empty" 0 .i64
  #[.tok,.i64,.i64,.tok,.i64,.tok] #[⟨0,6,0,0,0⟩]
  #[.observePt 100 0, .const64 .i64 1 cap, .call .i64 2 3 ArrayLayout.alloc 0 1 0,
    .const64 .i64 4 (rawArrayHeader 1), .sliceStore .w64 5 0 2 4 3 0, .ret .i64 2 5] #[1]

private def multi (k : Nat) (cap : UInt64) := SinterFunc.ofSlots "empty" 0 .i64
  #[.tok,.i64,.i64,.i64,.tok,.tok,.i64,.i64,.i64,.tok,.i64,.tok,.tok]
  #[⟨0,5,0,0,0⟩,⟨5,6,0,0,5⟩,⟨6,13,0,0,4⟩]
  #[.observePt 100 0, .const64 .i64 1 cap,
    .const64 .i64 2 (0x1fffffffffffffff / k.toUInt64), .cmp .ule false 3 1 2,
    .brCond 3 2 0 0 1 0 0 0, .trap 10, .const64 .i64 6 k.toUInt64,
    .alu .mul64 7 1 6, .call .i64 8 9 ArrayLayout.alloc 0 1 4,
    .const64 .i64 10 (rawArrayHeader k), .sliceStore .w64 11 0 8 10 9 0,
    .sliceStore .w64 12 0 8 1 11 16, .ret .i64 8 12] #[7]

private def image (f : SinterFunc) : SinterModule :=
  {funcs := runtimeFuncs.push f, entryFunc := runtimeFuncs.size.toUInt16}

private def trace (v u : ArenaView) (m : SinterModule) (path : Path.Path) :=
  let r := Path.run 256 m [] #[v,u] path
  (r.1,observe r.2)

private def path := [true,true,true,true,false]

private theorem single_path (v u : ArenaView) (cap : UInt64) :
    trace v u (image (single cap)) path = (Reserve.small v u cap .array,
      .ok (pointer v u 1 cap) #[output v u 1 cap,u]) := by path_refl

private theorem multi_path (v u : ArenaView) (k : Nat) (cap : UInt64) :
    let n := cap*k.toUInt64
    let p := Reserve.pointer v u .array n
    let a := Reserve.init (Reserve.base v u .array n) p n
    trace v u (image (multi k cap)) (true::path) =
      ((evalCmp .ule false cap (0x1fffffffffffffff / k.toUInt64) != 0) = true ∧
       Reserve.small v u n .array,
       .ok p #[Allocator.wr (Allocator.wr a p (rawArrayHeader k)) p cap 16,u]) := by
  dsimp only
  path_refl

private theorem emitted {k : Nat} (width : 1 ≤ k ∧ k ≤ 8) (cap : UInt64) :
    code k cap = image (if k = 1 then single cap else multi k cap) := by
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> path_refl

variable {v u : ArenaView} {w : World} {k : Nat} {cap : UInt64}

/-- The lease has more room after this allocation. The returned slot
is an aligned, in-arena interval including the entire reserved tail. -/
structure Ready (v u : ArenaView) (k : Nat) (cap : UInt64) : Prop where
  width : 1 ≤ k ∧ k ≤ 8
  small : cap.toNat*k ≤ 508
  lease : Allocator.active v u (Reserve.request .array (count k cap)) false
  lo : 128 ≤ (pointer v u k cap).toNat
  align : (pointer v u k cap).toNat % 8 = 0
  fit : (pointer v u k cap).toNat + span k cap ≤ v.byteLen.toNat

private theorem replay {m path g p z} (eq : trace v u m path = (g,.ok p #[z,u])) (good : g) :
    ∃ log, evalModule 256 m [] #[v,u] = some (.returned p #[z,u] log) := by
  have e : observe (evalModule 256 m [] #[v,u]) = .ok p #[z,u] := by
    rw [Path.run_ok 256 m [] #[v,u] path (by change (trace v u m path).1; rw [eq]; exact good)]
    exact congrArg Prod.snd eq
  cases run : evalModule 256 m [] #[v,u] with
  | none => rw [run] at e; contradiction
  | some o =>
    rw [run] at e
    cases o with
    | next | trapped => contradiction
    | returned _ _ log => cases e; exact ⟨log,rfl⟩

theorem execute (ok : Ready v u k cap) :
    ∃ log, evalModule 256 (code k cap) [] #[v,u] =
      some (.returned (pointer v u k cap) #[output v u k cap,u] log) := by
  have width := ok.width
  have small := ok.small
  have len : (count k cap).toNat = cap.toNat*k := by
    unfold count
    split
    · subst k; simp
    · rw [UInt64.toNat_mul,show k.toUInt64.toNat = k from Nat.mod_eq_of_lt (by omega : k < 2^64)]
      exact Nat.mod_eq_of_lt (by omega)
  have scaled : Reserve.small v u (count k cap) .array := by
    refine ⟨?_,ok.lease⟩
    have le : count k cap ≤ 508 := UInt64.le_iff_toNat_le.mpr (len ▸ small)
    simp [Reserve.words,evalCmp,le]
  rw [emitted width]
  by_cases hk : k = 1
  · subst k
    exact replay (single_path ..) scaled
  rw [ite_eq_right hk]
  have le : cap ≤ 0x1fffffffffffffff / k.toUInt64 := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_div,show k.toUInt64.toNat = k from Nat.mod_eq_of_lt (by omega : k < 2^64)]
    exact (Nat.le_div_iff_mul_le width.1).mpr (Nat.le_trans small (by decide))
  simp only [output,pointer,finish,count,hk,↓reduceIte] at scaled ⊢
  exact replay (multi_path v u k cap) ⟨by simp [evalCmp,le],scaled⟩

private def bare (w : World) : World := {w with cells := [], owners := empty}

private theorem bare_image (ok : HeapOK w) :
    Physical {} (fun _ => 0) (bare w) := by
  refine ⟨⟨ok.arena,ok.mask,ok.spatial,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp [bare,World.At,empty,RcHeap.getCell]

def resultHeap := (({} : RcHeap).allocFresh (.array [])).2

/-- A closed call starts with no RC cells. No assumptions about the
contents of the new slot or the rest of the heap are needed. -/
theorem run (ok : HeapOK w) (views : w.views = #[w.heap,u]) (ready : Ready w.heap u k cap) :
    ∃ r : Run, r.initial = w ∧ r.args = [] ∧ r.result = .answer (pointer w.heap u k cap) ∧
      r.exec (code k cap) ∧ r.safe (code k cap) ∧ r.decoded (.ptr 0) resultHeap := by
  let p := pointer w.heap u k cap
  let z := output w.heap u k cap
  let t := publish (bare w) z p (block k)
  have fr : Fresh {} (fun _ => 0) p := by constructor <;> simp [RcHeap.getCell]
  have slot : Slot (bare w) p (span k cap) :=
    ⟨ready.lo,ready.align,ready.fit,by simp [Disjoint,World.At,bare]⟩
  have ctl (a d) : Control (bare w) a d := by simp [Control,Disjoint,World.At,bare]
  obtain ⟨phys,frame⟩ := allocate (u := u) (bare_image ok) ready.width (ctl _ _) (ctl _ _) slot fr
  obtain ⟨log,exec⟩ := execute ready
  let r : Run := ⟨[],w,256,#[z,u],log,.answer p⟩
  have ev : r.exec (code k cap) := by
    change evalModule 256 _ [] w.views = some (.returned p #[z,u] log)
    rw [views]; exact exec
  have mem : t.views = #[z,u] := by change w.views.set! 0 z = _; rw [views]; rfl
  have pres : Preserved w.views #[z,u] := by rw [← mem]; exact frame
  exact ⟨r,rfl,rfl,rfl,ev,successful rfl ok.spatial (by change w.views.size ≤ 2; rw [views]; exact Nat.le_refl _) ev,
    pres,t,mem,phys.valid,_,phys,(fr.insert (.array [])).atNew.symm⟩

theorem stages (packed : ScalarArgs [] [] w) (views : w.views = #[w.heap,u])
    (ready : Ready w.heap u k cap) :
    Owned (perceusCompileModule (reserveAt k cap)) [] (.array []) (.ptr 0) resultHeap ∧
    (∃ r : Run, r.args = [] ∧ r.initial = w ∧ r.exec (code k cap)) ∧
    ∀ {fuel v h}, RcSound.evalRcModule fuel (perceusCompileModule (reserveAt k cap)) [] = .ok (v,h) →
      ∀ r : Run, r.args = [] → r.initial = w → r.exec (code k cap) →
        r.safe (code k cap) ∧ r.decoded v h := by
  have own := reserve_owned k cap ready.width
  obtain ⟨_,im,_⟩ := packed.packed.2
  obtain ⟨r,init,args,_,exec,safe,dec⟩ := run im.valid views ready
  refine ⟨own,⟨r,args,init,exec⟩,?_⟩
  intro fuel v h eval t a b e
  obtain ⟨rfl,rfl⟩ := OwnershipBoundary.unique own eval
  exact Run.replay safe dec (args.trans a.symm) (init.trans b.symm) e

end Sinter.Assurance.HeapSim.Flat
