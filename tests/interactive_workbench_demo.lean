/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Elab.LiveBench
namespace Workbench

def erased (_α : Type) (n : Nat) (_ : True) : Nat := n
#sinter_xray erased

def inc (n : Nat) : Nat := Nat.add n 1
def twice (n : Nat) : Nat := Nat.add n n
def sourceInc (n : Nat) := Nat.add n 1
@[csimp] theorem sourceInc_eq : sourceInc = inc := rfl
def redirected (x : Nat) := sourceInc x
#sinter_xray redirected
#sinter_xray inc
#sinter_xray twice
#sinter_asm twice
inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)

-- Exercise the public memory-only reflector independently of the commands.
run_cmd do
  let env ← Lean.getEnv
  let .ok k := Sinter.Elab.extractEnvConeToKEnv env `Workbench.redirected
    | throwError "reflection failed"
  unless k.csimpRules.any (fun r => r.proofThm == .mkStr2 "Workbench" "sourceInc_eq") &&
      (k.findThmType? (.mkStr2 "Workbench" "sourceInc_eq")).isSome &&
      (k.findDecl? (.mkStr2 "Workbench" "inc")).isSome &&
      (k.findDecl? (.mkStr2 "Workbench" "twice")).isNone do
    throwError "wrong rewrite or dependency cone"
  if let .error e := Sinter.Frontend.compileKernelToAnf k (.mkStr2 "Workbench" "redirected") then
    throwError "ordinary frontend rejected reflected cone: {reprStr e}"
  let .ok t := Sinter.Elab.extractEnvConeToKEnv env `Workbench.Tree.node
    | throwError "constructor reflection failed"
  unless (t.findCtorListForInd (.mkStr2 "Workbench" "Tree")).length == 2 &&
      (t.findRec? (.mkStr3 "Workbench" "Tree" "rec")).any (fun r => r.rules.length == 2) do
    throwError "missing constructor or reduction rules"
  if let .ok _ := Sinter.Elab.extractEnvConeToKEnv env `Workbench.noSuchEntry then
    throwError "missing entry accepted"

def fork (t : Tree) : Tree := .node t 0 t

def mirror (t : Tree) : Tree :=
  match t with
  | .leaf => .leaf
  | .node l v r => .node r v l

#sinter_why_alloc fork
#sinter_asm fork
#sinter_xray mirror

structure State where
  n : Nat
  m : Nat

def update (s : State) : State := ⟨s.m, s.n⟩
def runState (n : Nat) := (update ⟨n, Nat.add n 1⟩).n
#sinter_xray runState

structure Dict where
  apply : Nat → Nat
def via (d : Dict) (n : Nat) : Nat := d.apply (d.apply n)
def dictionary (n : Nat) := via ⟨inc⟩ n
def captured (x : Nat) : Dict := ⟨fun y => Nat.add x y⟩
#sinter_why_alloc captured
#sinter_xray dictionary
#sinter_schedule dictionary do
  specialize (maxRounds := 4)
  unbox_contify
  perceus_borrows
  lower_ssa (tmc := true)
  aegraph
  assert_zero_alloc
  assert_max_pap 0
  assert_spills_le 0
  assert_code_bytes_le 256
  emit_certified
#sinter_asm dictionary

#sinter_schedule runState do
  specialize
  unbox_contify
  infer_borrows
  elab_perceus
  lower_ssa
  emit_certified

#sinter_schedule mirror do
  perceus_borrows
  assert_min_reuses 1
  assert_zero_alloc
  lower_ssa (tmc := false)
  emit_certified

/-- error: Sinter assert_zero_alloc failed: observed 1 fresh ctorBox, 0 mkPap, 0 reuseCtor -/
#guard_msgs in
#sinter_schedule fork do
  perceus_borrows
  assert_zero_alloc
  lower_ssa
  emit_certified
/-- error: Sinter elab_perceus failed: Perceus replay rejected (check for residual PAP, dynamic apply, array or projection) -/
#guard_msgs in
#sinter_schedule captured do
  specialize
  perceus_borrows
  lower_ssa
  emit_certified

-- An explicit failed rewrite must stop. The inspector's baseline for a
-- caller-containing entry is only available when no schedule was supplied.
/-- error: Sinter aegraph failed: strict AeGraph replay rejected (entry calls are outside the strict fragment) -/
#guard_msgs in
#sinter_schedule fork do
  perceus_borrows
  lower_ssa
  aegraph
  emit_certified

/-- error: input exceeds the tagged Nat range -/
#guard_msgs in
#sinter_eval_native twice 9223372036854775808

#sinter_eval_native dictionary 40
#sinter_eval_native twice 21
#sinter_eval_native redirected 41
#sinter_emit_plugin dictionary "build/interactive-workbench/dictionary.so"
end Workbench
