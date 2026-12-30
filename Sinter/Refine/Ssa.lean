/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Refine.Rows
import Sinter.Backend.RegAlloc
import Sinter.Opt.SsaDce

/-! Proof-side observations of the SSA pipeline. No production pass imports
this module. Model inputs can use any order or multiplicity for live names.
Graph order and parameter order, which affect allocation, are preserved. -/
set_option autoImplicit false
namespace Sinter.Refine
open Sinter.Ir Sinter.Backend TreeScan Sinter.Opt

noncomputable section

structure FlowView where
  graph : GraphData
  width : Nat
  bound : width ≤ 1024
  ins : List (List VReg)
  outs : List (List VReg)

private def rows {n : Nat} (a : Array (BitSet n)) :=
  a.toList.map fun s => s.foldSetBits (fun xs x => x :: xs) []

instance : Abstract FlowFlat FlowView :=
  ⟨fun f => ⟨f.toGraphData,f.width,f.widthOk,rows f.ins,rows f.outs⟩⟩

def FlowRel : Rel FlowView FlowFlat := fun s f =>
  s.graph = f.toGraphData ∧ s.width = f.width ∧
    ListArrayRel ListBitSetRel s.ins f.ins ∧ ListArrayRel ListBitSetRel s.outs f.outs

private theorem rows_rel {n : Nat} (a : Array (BitSet n)) (width : n ≤ 1024) :
    ListArrayRel ListBitSetRel (rows a) a := by
  intro i
  rw [rows,List.getElem?_map,Array.getElem?_toList]
  cases a[i]? with
  | none => trivial
  | some b => exact fun r => b.foldSetBits_mem width r

theorem flow_view (f : FlowFlat) : FlowRel ⟦f⟧ f :=
  ⟨rfl,rfl,rows_rel _ f.widthOk,rows_rel _ f.widthOk⟩

-- The model can reconstruct a canonical packed row. This inverse exists
-- only for the proof. Its correctness is extensional, including padding.
def FlowView.pack (f : FlowView) : FlowFlat :=
  ⟨f.graph,f.width,f.bound,(f.ins.map (BitSet.pack f.width)).toArray,
    (f.outs.map (BitSet.pack f.width)).toArray⟩

private theorem pack_rows {n : Nat} (width : n ≤ 1024) {xs : List (List VReg)}
    {a : Array (BitSet n)} (h : ListArrayRel ListBitSetRel xs a) :
    (xs.map (BitSet.pack n)).toArray = a := by
  apply Array.ext'
  apply List.ext_getElem?
  intro i
  rw [List.toList_toArray,List.getElem?_map]
  rw [Array.getElem?_toList (xs := a)]
  specialize h i
  cases x : xs[i]? <;> cases y : a[i]? <;> rw [x,y] at h <;>
    first | exact False.elim h | rfl | exact congrArg some (BitSet.pack_eq width h)

theorem FlowRel.pack_eq {s : FlowView} {f : FlowFlat} (h : FlowRel s f) : s.pack = f := by
  rcases s with ⟨g,n,hn,xs,ys⟩
  rcases f with ⟨g',m,hm,a,b⟩
  obtain ⟨rfl,rfl,x,y⟩ := h
  unfold FlowView.pack
  dsimp only
  rw [pack_rows hn x,pack_rows hn y]

def flowSpec (fn : SinterFunc) (ss : Array (List SinterSlot)) : FlowView :=
  ⟦analyzeReference fn ss⟧

theorem flow_refines (fn : SinterFunc) :
    (Eq ⇒ᵣ FlowRel) (flowSpec fn) (analyzeWithSlices fn) := by
  rintro ss _ rfl
  rw [flowSpec,analyzeWithSlices_eq]
  exact flow_view _

-- The escape code denotes an exact finite value. The ordinary projection
-- observes only UInt32 cells, including the distinct infinity sentinel.
private def readCost (t : Min.Table) (i : Nat) : Option Nat :=
  if i ≥ t.data.size then t.sparse[i]? else
  match U32Table.lookup t.data i with
  | some 0xfffffffe => t.large.findSomeRev? (fun p => if p.1 == i then some p.2 else none)
  | v => v

private theorem cost_eq (t : Min.Table) : readCost t = t.get := by
  funext i
  unfold readCost U32Table.lookup Min.Table.get
  by_cases hi : i < t.data.size
  · rw [ite_eq_right (Nat.not_le_of_gt hi)]
    simp only [dite_eq_left hi, beq_iff_eq]
    by_cases missing : t.data[i] = U32Table.infinity
    · rw [ite_eq_left missing,ite_eq_left missing]
    · rw [ite_eq_right missing,ite_eq_right missing]
      by_cases large : t.data[i] = 0xfffffffe
      · rw [ite_eq_left large,large]; rfl
      · have ne : t.data[i].toNat ≠ 0xfffffffe := fun h => large (UInt32.toNat_inj.mp h)
        rw [ite_eq_right large]
        split
        · rename_i he; exact (ne (Option.some.inj he)).elim
        · rfl
  · rw [ite_eq_left (Nat.le_of_not_gt hi), dite_eq_right hi]

structure DistView where
  ins : Nat → Option Nat
  outs : Nat → Option Nat
  loops : Min.Loops

instance : Abstract Min.MinFlat DistView := ⟨fun d => ⟨readCost d.ins,readCost d.outs,d.loops⟩⟩

def DistRel : Rel DistView Min.MinFlat := fun s d =>
  s.loops = d.loops ∧ (∀ i, s.ins i = d.ins.get i) ∧ (∀ i, s.outs i = d.outs.get i)

theorem dist_view (d : Min.MinFlat) : DistRel ⟦d⟧ d :=
  ⟨rfl,congrFun (cost_eq _),congrFun (cost_eq _)⟩

-- Observe a block using the original association-list interface. Every
-- copy of a duplicated key denotes the same value, even for escaped costs.
def costs (keys : List VReg) (read : Nat → Option Nat) (base : Nat) : List (VReg × Nat) :=
  keys.filterMap fun x => (read (base + x.toNat)).map (x, ·)

private theorem costs_lookup (keys : List VReg) (read : Nat → Option Nat) (base : Nat)
    (r : VReg) : (costs keys read base).lookup r =
      if r ∈ keys then read (base + r.toNat) else none := by
  induction keys with
  | nil => simp [costs]
  | cons x xs ih =>
    unfold costs at *
    simp only [List.filterMap_cons,List.mem_cons]
    by_cases e : r = x
    · subst x
      cases he : read (base + r.toNat) <;> simp [ih,he]
    · have ne : (r == x) = false := Bool.eq_false_iff.mpr (fun h => e (beq_iff_eq.mp h))
      cases read (base + x.toNat) <;> simp [List.lookup_cons,ih,e,ne]

theorem DistRel.outRow {s : DistView} {d : Min.MinFlat} (h : DistRel s d)
    {w : Nat} {keys : List VReg} {bits : BitSet w} (live : ListBitSetRel keys bits)
    (base : Nat) (r : VReg) :
    (costs keys s.outs base).lookup r =
      if bits.mem r then d.outs.get (base + r.toNat) else none := by
  rw [costs_lookup,h.2.2]
  simp only [show r ∈ keys ↔ bits.mem r = true from live r]

def distSpec (fn : SinterFunc) (s : FlowView) :=
  (s,⟦Min.distancesReference fn s.pack s.graph.toTree⟧)

def distExec (fn : SinterFunc) (f : FlowFlat) :=
  (f,Min.distances fn f f.toTree)

theorem distances_refine (fn : SinterFunc) :
    (FlowRel ⇒ᵣ ProdRel FlowRel DistRel) (distSpec fn) (distExec fn) := by
  intro s f h
  refine ⟨h,?_⟩
  simp only [distSpec,distExec,h.pack_eq,h.1,Min.distances_eq]
  exact dist_view _

structure PlanView where
  steps : Array (List Min.Step)
  cold : Array Bool
  entry : Nat → VReg → Option Nat
  depth : Array Nat

instance : Abstract Min.Plan PlanView := ⟨fun p =>
  ⟨p.steps,p.cold,fun b x => (p.entry[b]?.getD #[]).toList.lookup x,p.depth⟩⟩

def PlanRel : Rel PlanView Min.Plan := fun s p =>
  s.steps = p.steps ∧ s.cold = p.cold ∧ s.depth = p.depth ∧
    ∀ b x, s.entry b x = Min.entryUse (p.entry[b]?.getD #[]) x

theorem plan_view (p : Min.Plan) : PlanRel ⟦p⟧ p := by
  refine ⟨rfl,rfl,rfl,fun b x => ?_⟩
  change (p.entry[b]?.getD #[]).toList.lookup x = _
  simp only [Min.entryUse,List.lookup_eq_findSome?,Array.findSome?_toList]
  congr 1
  funext pair
  rw [BEq.comm]

variable (fn : SinterFunc) (k limit : Nat) (fixed : Bool)

def planSpec (x : FlowView × DistView) : PlanView :=
  ⟦Min.planReference x.2.outs x.2.loops fn x.1.pack x.1.graph.toTree k limit fixed⟧

def planExec (x : FlowFlat × Min.MinFlat) : Min.Plan :=
  Min.planFrom x.2 fn x.1 x.1.toTree k limit fixed

theorem plan_refines :
    (ProdRel FlowRel DistRel ⇒ᵣ PlanRel) (planSpec fn k limit fixed) (planExec fn k limit fixed) := by
  rintro ⟨s,u⟩ ⟨f,d⟩ ⟨(hs : FlowRel s f),(hd : DistRel u d)⟩
  simp only [planSpec,planExec,hs.pack_eq,hs.1,funext hd.2.2,hd.1,Min.planFrom_eq]
  exact plan_view _

/-- Specialize horizontal composition to the actual slice-to-plan call.
The executable side carries no specification records or conversion calls. -/
theorem pipeline :
    (Eq ⇒ᵣ PlanRel) (planSpec fn k limit fixed ∘ distSpec fn ∘ flowSpec fn)
      (fun ss => let f := analyzeWithSlices fn ss; Min.plan fn f (dominators f) k limit fixed) :=
  ((flow_refines fn).comp (distances_refine fn)).comp (plan_refines fn k limit fixed)

/-- TreeScan observes just the cold mask when comparing spill candidates. -/
theorem cold_refines : (PlanRel ⇒ᵣ Eq) PlanView.cold Min.Plan.cold :=
  fun _ _ h => h.2.1

theorem wf_refines : (Eq ⇒ᵣ Eq) checkModuleWf checkModuleWfFast :=
  Arrow.of_eq checkModuleWf_eq_fast

theorem analyze_refines :
    (Eq ⇒ᵣ FlowRel)
      (fun f : SinterFunc => flowSpec f (f.blockSlices.getD (Array.replicate f.blocks.size [])))
      analyze := by
  rintro f _ rfl
  rw [analyze]
  exact flow_refines f _ _ rfl

-- The allocator must observe exactly the same plan (including snapshot
-- order) under any reordering or duplication of the live-set model.
def allocSpec (ng nv : Nat) (saved : List UInt8) (f : SinterFunc) : AllocPlan :=
  let model := flowSpec f (f.blockSlices.getD (Array.replicate f.blocks.size []))
  allocateWith f model.pack (points f model.pack) ng nv saved

theorem allocation_refines (ng nv : Nat) (saved : List UInt8) :
    (Eq ⇒ᵣ Eq) (allocSpec ng nv saved) (fun f => allocate f ng nv saved) := by
  rintro f _ rfl
  have h := analyze_refines f f rfl
  dsimp only [allocSpec] at h ⊢
  rw [h.pack_eq]
  rfl

theorem compact_allocate (ng nv : Nat) (saved : List UInt8) :
    (Eq ⇒ᵣ Eq) (allocSpec ng nv saved ∘ Dce.compactSpec)
      (fun f => allocate (Dce.compact f) ng nv saved) :=
  Dce.compact_refines.comp (allocation_refines ng nv saved)

end
end Sinter.Refine
