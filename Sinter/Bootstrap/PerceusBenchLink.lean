/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.PerceusBenchLower

/-! Validate relocation and the checked passes up to the spill boundary.
The split validator can work on the concrete image without repeating lowering. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 6400000

namespace Sinter.Bootstrap.Perceus
open Sinter.Ir Sinter.Frontend

private abbrev Linked := Except String (Nat × SinterModule × List (String × Nat))

private def relocateExports (exports : List (String × Nat))
    (slice : Option Sinter.Opt.RuntimeSlice) : Linked := do
  let some p := slice
    | throw "RB runtime slice failed validation"
  let relocated ← exports.mapM fun (name, i) => do
    let some j := p.relocate? i | throw s!"missing RB export {name}"
    pure (name, j)
  return (p.rtCount, p.ir, relocated)

private def relocateRb (src : Lowered) : Linked := do
  let (m, exports) ← src
  relocateExports exports (Sinter.Opt.pruneUnreachableRuntime rbRuntime.size [] m)

def linkRb (pass : Nat → SinterModule → SinterModule) (src : Lowered) : Lowered := do
  let (n, m, exports) ← relocateRb src
  return (pass n m, exports)

def rbCompiled : Lowered := linkRb checkedMiddleEndFrom rbSource

/-- The relocated, unoptimized module, with its validated export indices. -/
def rbRaw : Lowered := linkRb (fun _ => id) rbLowered

local elab "rb_image" : term => do
  let .ok (n,m,ex) := relocateRb rbInput | throwError "RB relocation failed"
  imageOf n m ex

private def rbImage : Image := rb_image

def rbBeforeSplit : SinterModule :=
  { funcs := ⟨rbImage.rows.map ImageRow.unpack⟩, entryFunc := rbImage.entry }

def rbConcreteExports := rbImage.exports

private def inputParts : SinterModule × List (String × Nat) :=
  match rbInput with
  | .ok x => x
  | .error _ => ({ funcs := #[], entryFunc := 0 }, [])

local elab "relocation_ids" : term => do
  let some p := Sinter.Opt.pruneUnreachableRuntime rbRuntime.size [] inputParts.1
    | throwError "RB relocation failed"
  return Lean.toExpr (p.oldIds, p.newIds)

private def ids : Array UInt16 × Array UInt16 := relocation_ids
private def relocated : Sinter.Opt.RuntimeSlice :=
  ⟨rbBeforeSplit, rbImage.count, ids.1, ids.2⟩

-- Keep the reachability computation and its independent validation in
-- separate conversions. Both directions of the index map are checked.
private theorem relocatedValid :
    Sinter.Opt.RuntimeSlice.check inputParts.1 relocated = true := by witness_refl

private theorem proposedAndChecked :
    Sinter.Opt.pruneUnreachableRuntime rbRuntime.size [] inputParts.1 = some relocated := by
  unfold Sinter.Opt.pruneUnreachableRuntime
  exact Option.filter_eq_some_iff.mpr ⟨by witness_refl, relocatedValid⟩

private theorem input_eq : rbInput = .ok inputParts := by witness_refl

private theorem relocateInput (x : SinterModule × List (String × Nat)) (p : Sinter.Opt.RuntimeSlice)
    (ok : Sinter.Opt.pruneUnreachableRuntime rbRuntime.size [] x.1 = some p) :
    relocateRb (.ok x) = relocateExports x.2 (some p) :=
  congrArg (relocateExports x.2) ok

private theorem exports_eq :
    relocateExports inputParts.2 (some relocated) =
      .ok (rbImage.count, rbBeforeSplit, rbConcreteExports) := by witness_refl

/-- Check every field, including encoded bytes, relocated exports and
    the boundary between runtime and user functions. -/
private theorem rbLinked_eq :
    relocateRb rbLowered = .ok (rbImage.count, rbBeforeSplit, rbConcreteExports) :=
  (congrArg relocateRb (rbLowered_eq.trans input_eq)).trans
    ((relocateInput inputParts relocated proposedAndChecked).trans exports_eq)

private def users := rbBeforeSplit.funcs.toList.drop rbImage.count

/-- Bound the lifetime of a kernel reduction by checking independent
    groups. The second proof always covers the complete remaining tail. -/
theorem allParts {α : Type} (xs : List α) (p : α → Bool) (k : Nat)
    (a : (xs.take k).all p = true) (b : (xs.drop k).all p = true) : xs.all p = true := by
  conv => lhs; arg 1; rw [← List.take_append_drop k xs]
  rw [List.all_append, a, b]
  rfl

private theorem rbLoops : users.map Sinter.Opt.LoopOpt.optimizeIfScalar = users := by
  witness_refl

private theorem rbDce : users.map Sinter.Opt.Dce.compact = users := by
  witness_refl

private theorem rbAe :
    users.all (aeUnchanged (Sinter.Opt.AeGraph.modHasNoHiWrite rbBeforeSplit)
      (rbBeforeSplit.funcs.size == 1)) = true := by
  have scalar : Sinter.Opt.AeGraph.modHasNoHiWrite rbBeforeSplit = true := by decide +kernel
  rw [scalar]
  refine allParts _ _ 1 ?_ (allParts _ _ 1 ?_ (allParts _ _ 1 ?_ (allParts _ _ 1 ?_ (allParts _ _ 1 ?_ ?_)))) <;> decide +kernel

theorem rbStage : rbCompiled = linkRb checkedSpillFrom rbLowered := by
  have raw : rbSource = rbLowered := by
    unfold rbSource lowerKernelBinEntries
    rw [rbRoundTrip]
    rfl
  rw [rbCompiled, raw]
  unfold linkRb
  rw [rbLinked_eq]
  exact congrArg (fun m => (Except.ok (m,rbConcreteExports) : Lowered))
    (checkedMiddleEndFrom_spill _ _ rbLoops rbAe rbDce)

def rbRuntimeCount := rbImage.count

theorem rbAtSpill :
    rbCompiled = .ok (checkedSpillFrom rbRuntimeCount rbBeforeSplit, rbConcreteExports) := by
  rw [rbStage]
  unfold linkRb
  rw [rbLinked_eq]
  rfl

end Sinter.Bootstrap.Perceus
