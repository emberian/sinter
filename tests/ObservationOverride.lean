-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAuto

/-!
Adversarial source fixture. The override intentionally disagrees with
its kernel body. A proof between the kernel bodies can still be valid.
Only the ordinary entry should retain responsibility for this input.
-/
set_option autoImplicit false
namespace ObservationOverrideTest
open Lean Meta Elab Command Sinter.Elab.ObservationAuto

def actual (_ : Nat) := 991
@[implemented_by actual] def charge (x : Nat) :=
  (([x+1,3,0,7] : List Nat).drop (x % 4)).head?.getD 13
def caller (x : Nat) := charge x + 17
def aliasCharge := charge
def outer (x : Nat) := aliasCharge x + 17
@[extern "observation_test_only"] def external (x : Nat) := charge x
def foreignClient (n : Nat) := external n
def viaRule (x : Nat) := (([x+1,3,0,7] : List Nat).drop (x % 4)).head?.getD 13
@[csimp] theorem redirect : viaRule = charge := rfl
def throughRule (x : Nat) := viaRule x + 17

-- An outer cut can eliminate the helper before normal discovery ever
-- visits it. Its kernel proof still does not justify this executable.
def direct (x : Nat) := caller x
def plain (x : Nat) := (([x+1,3,0,7] : List Nat).drop (x % 4)).head?.getD 13
theorem caller_eq (x : Nat) : caller x = plain x + 17 := rfl
register_observation_laws [caller_eq]

example : caller 1 = 20 := by decide +kernel
#guard caller 1 == 1008

private def refuses (root blocker : Name) (cfg : Limits := {}) : MetaM Unit := do
  let name := root.appendAfter "_candidate"
  let r ← optimize root name cfg
  unless r.selected == root && r.link.isNone && r.cuts.isEmpty &&
      r.refused.any (fun p => p.1 == blocker) && !(← getEnv).contains name do
    throwError "unexpected plan for {root} via {blocker}: {r.selected}, {r.refused}"

run_cmd liftTermElabM do
  refuses ``charge ``charge
  refuses ``caller ``charge
  refuses ``outer ``charge {definitions := 1}
  refuses ``direct ``charge {explore := true}
  refuses ``foreignClient ``external
  refuses ``throughRule ``charge
  let r ← optimize ``plain `ObservationOverrideTest.allowed
  unless r.link.isSome do throwError "unrelated override blocked clean source"

-- A registered law can also introduce an override into the replacement.
def normal (x : Nat) := plain x
theorem introduce (x : Nat) : normal x = charge x := rfl
register_observation_laws [introduce]
def consumer (x : Nat) := normal x
run_cmd liftTermElabM do refuses ``consumer ``charge

-- Only the generated pair fits. The two adversarial declarations below
-- have the same protection, module, safety, names and type signatures.
universe u
inductive Generated (α : Type u) where
  | empty | item (x : α) | more (x y : α)
def legitimate (t : Generated Nat) := plain t.ctorIdx
inductive Count : Nat → Type where
  | start : Count 0 | next (n : Nat) : Count (n+1)
def indexed (t : Count 0) := plain t.ctorIdx

set_option genCtorIdx false in
inductive WrongTag where | a | b
protected unsafe def WrongTag.ctorIdx._impl (_ : WrongTag) := 99
@[implemented_by WrongTag.ctorIdx._impl] protected def WrongTag.ctorIdx (x : WrongTag) :=
  WrongTag.casesOn (motive := fun _ => Nat) x (nat_lit 0) (nat_lit 1)

set_option genCtorIdx false in
inductive WrongLaw where | a | b
protected unsafe def WrongLaw.ctorIdx._impl (x : WrongLaw) := getObjTagNat x
@[implemented_by WrongLaw.ctorIdx._impl] protected def WrongLaw.ctorIdx (x : WrongLaw) :=
  WrongLaw.casesOn (motive := fun _ => Nat) x (nat_lit 1) (nat_lit 0)

run_cmd liftTermElabM do
  let r ← optimize ``legitimate `ObservationOverrideTest.generated
  unless r.link.isSome do throwError "generated constructor tag blocked: {r.refused}"
  let idx ← optimize ``indexed `ObservationOverrideTest.indexedTag
  unless idx.link.isSome do throwError "generated indexed tag blocked: {idx.refused}"
  let env ← getEnv
  for n in [``WrongTag.ctorIdx, ``WrongLaw.ctorIdx] do
    let impl := n.str "_impl"
    unless isProtected env n && isProtected env impl &&
        Compiler.getImplementedBy? env n == some impl && (isCtorIdxCore? env n).isSome do
      throwError "spoof lost its metadata"
  refuses ``WrongTag.ctorIdx ``WrongTag.ctorIdx
  refuses ``WrongLaw.ctorIdx ``WrongLaw.ctorIdx

end ObservationOverrideTest
