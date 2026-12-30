/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.X64
import Sinter.Backend.Arm64
import Sinter.Runtime.FixedPrefix

/-! Process-local templates, keyed by the original runtime ordinal, target
and ABI. No code, plan or validation result comes from the disk catalog. -/
set_option autoImplicit false
namespace Sinter.Backend
open Sinter.Ir Sinter.Runtime

private structure Variants (W : Type) where
  ordinary : Thunk (Option (RuntimeTemplate W))
  direct : Thunk (Option (RuntimeTemplate W))

private def variants {W} (emit : Bool → Option (RuntimeTemplate W)) : Variants W :=
  ⟨Thunk.mk fun _ => emit false, Thunk.mk fun _ => emit true⟩

private structure RuntimeRow where
  decoded : DecodedFunc
  x64 : Variants X64.X64FuncWitness
  arm : Variants Arm64.Arm64FuncWitness

private def prepareRow (fn : SinterFunc) (_wf : checkFuncWf runtimeFuncs fn = true) : Option RuntimeRow := do
  let data := replayData fn
  let d ← data.native
  return ⟨d, variants (X64.runtimeTemplate · fn d), variants (Arm64.runtimeTemplate · fn d)⟩

structure RuntimeCompiledCache where
  private rows : Array (Thunk (Option RuntimeRow))

/-- Only demanded rows are forced. Each thunk is shared across all jobs. -/
def runtimeCache : RuntimeCompiledCache :=
  ⟨runtimeFuncs.attach.map fun fn => Thunk.mk fun _ => prepareRow fn.val (by
    have all := fixedPrefix
    rw [WfFast.check_eq] at all
    exact List.all_eq_true.mp all fn.val (by simpa using fn.property))⟩

private def runtimeSites := runtimeFuncs.map fun f => Thunk.mk fun _ => Opt.RuntimeSlice.callSites f

def linkFastRuntime (roots : List Nat) (src : SinterModule) :=
  Opt.RuntimeSlice.linkFast runtimeFuncs runtimeSites roots src

namespace RuntimeCompiledCache

private def fetch {W} (c : RuntimeCompiledCache) (pick : RuntimeRow → Variants W)
    (heap : Bool) (i : Nat) : Option (RuntimeTemplate W) := do
  let row ← (← c.rows[i]?).get
  let pair := pick row
  if heap then pair.direct.get else pair.ordinary.get

def x64 (c : RuntimeCompiledCache) (p : Opt.RuntimeSlice) (heap : Bool) :=
  spliceRuntime p (c.fetch RuntimeRow.x64 heap) fun w entryOff blkOffs =>
    { w with entryOff, blkOffs }

def arm (c : RuntimeCompiledCache) (p : Opt.RuntimeSlice) (heap : Bool) :=
  spliceRuntime p (c.fetch RuntimeRow.arm heap) fun w entryOff blkOffs =>
    { w with entryOff, blkOffs }

end RuntimeCompiledCache

/-- Only the checked linker can supply the CLI's slice. It checks the
    inverse renaming of every retained slot. Verify that the middle end
    preserved that prefix. The original runtime was checked against itself
    and each fixup must map back inside the retained prefix. -/
def sameRuntime (m : SinterModule) (p : Opt.RuntimeSlice) : Bool :=
  p.rtCount ≤ m.funcs.size && p.rtCount ≤ p.ir.funcs.size &&
    (List.range p.rtCount).all fun i => Opt.Dce.exactFuncEq m.funcs[i]! p.ir.funcs[i]!

/-- The checked linker supplies the inverse call mapping. The cached
    stream witnesses successful decoding, even for a noncanonical slab.
    No control-flow or operand checks are run on the retained library. -/
def certifyRuntime {src dst : SinterModule} {roots : List Nat} {p : Opt.RuntimeSlice}
    (cache : ModuleReplay dst)
    (starts : ∀ i (hi : i < runtimeFuncs.size) (hj : i < src.funcs.size), src.funcs[i] = runtimeFuncs[i])
    (link : Opt.pruneUnreachableRuntime runtimeFuncs.size roots src = some p)
    (kept : p.ir.funcs.size = dst.funcs.size ∧
      ∀ i (hi : i < p.ir.funcs.size) (hj : i < dst.funcs.size), i < p.rtCount → dst.funcs[i] = p.ir.funcs[i]) :
    Option (ModuleReplay dst) := do
  let .isTrue part := (inferInstance : Decidable (p.partitioned runtimeFuncs.size = true)) | none
  let ready := (cache.rows.toList.take p.rtCount).all (fun row => row.2.slots.isSome)
  let .isTrue stream := (inferInstance : Decidable (ready = true)) | none
  have checked : (dst.funcs.toList.take p.rtCount).all (checkFuncWf dst.funcs) = true := by
    have wf := fixedPrefix
    rw [WfFast.check_eq] at wf
    refine Opt.RuntimeSlice.prefix_wf starts wf (Option.filter_eq_some_iff.mp link).2 part kept.1 kept.2 ?_
    intro i hi h
    simp only [ready,cache.valid,Array.toList_map,← List.map_take,List.all_map,
      Function.comp_def,List.all_eq_true] at stream
    have mem : dst.funcs[i] ∈ dst.funcs.toList.take p.rtCount := by
      have le : i < (dst.funcs.toList.take p.rtCount).length := by simp; omega
      simpa using List.getElem_mem (l := dst.funcs.toList.take p.rtCount) le
    exact stream _ mem
  return {cache with certified := p.rtCount, prefixWf := checked}

def prepareSuffix (m : SinterModule) (p : Opt.RuntimeSlice) (cache : ModuleReplay m) : Option (Array DecodedFunc) := do
  guard (m.entryFunc.toNat < m.funcs.size && sameRuntime m p)
  let mods := m.funcs.toList
  let mut ds := #[]
  for i in [p.rtCount:m.funcs.size] do
    let f ← m.funcs[i]?
    let data := cache.fetch i f
    guard (WfFast.checkSlices mods f (f.opsSlab.size == 16 * f.numOps.toNat) data.slices)
    ds := ds.push (← data.native)
  return ds

end Sinter.Backend
