/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Elab.Inspect

namespace Sinter.Elab.RulesTest
open Sinter.Frontend Sinter.Perceus

section
@[local sinter_inline_phase 1] def wrap (x : Nat) := x
@[local sinter_rule 2] theorem twice (x : Nat) : wrap (wrap x) = wrap x := rfl
#trjitt_verify_axioms twice

def exampleFn (x : Nat) := wrap (wrap x)
/--
info: Sinter.Elab.RulesTest.exampleFn
phase 2
  inline Sinter.Elab.RulesTest.wrap held until phase 1
  Sinter.Elab.RulesTest.twice fired 1
phase 1
  inline Sinter.Elab.RulesTest.wrap fired 1
phase 0
  inline Sinter.Elab.RulesTest.wrap skipped (no matching head)
-/
#guard_msgs in
#sinter_rules exampleFn

run_cmd do
  let n := ``exampleFn
  let .ok i := Rules.reflect (← Lean.getEnv) n | throwError "reflection failed"
  let .ok (_,before) := eraseEntry i.env (kernelName n) | throwError "baseline erasure failed"
  let .ok c := Hints.VerifiedRules.certify i.prg | throwError "expected identity laws"
  let .ok (idx,s) := eraseEntry i.env (kernelName n) (some c) | throwError "erasure failed"
  unless before.outFuncs.size == 2 && s.outFuncs.size == 1 do
    throwError "wrapper was not removed before lowering"
  let some (.scalar 37) := evalPureModule 30 ⟨s.outFuncs.toList,idx⟩ [.scalar 37]
    | throwError "wrong result after inlining"
end

section
attribute [local sinter_rule] List.reverse_reverse List.map_map List.append_assoc

def reverseTwice (xs : List Nat) := xs.reverse.reverse
def twoMaps (xs : List Nat) (f g : Nat → Nat) := (xs.map f).map g
def appendThree (a b c : List Nat) := (a ++ b) ++ c
def singleMap (xs : List Nat) (f g : Nat → Nat) := xs.map (g ∘ f)
def associated (a b c : List Nat) := a ++ (b ++ c)
def plain (xs : List Nat) := xs

/--
info: Sinter.Elab.RulesTest.twoMaps
Kernel preview. Missing evaluator laws for List.reverse_reverse, List.map_map, List.append_assoc
phase 2
  List.reverse_reverse skipped (no matching head)
  List.map_map fired 1
  List.append_assoc skipped (no matching head)
phase 1
phase 0
-/
#guard_msgs in
#sinter_rules twoMaps

-- Compare transformed bodies with separately elaborated source, including
-- implicit arguments, universe vectors, de Bruijn slots and composition order.
run_cmd do
  for (n, expected) in [(``twoMaps, ``singleMap), (``appendThree, ``associated),
                         (``reverseTwice, ``plain)] do
    let .ok i := Rules.reflect (← Lean.getEnv) n | throwError "cannot reflect {n}"
    unless (Hints.VerifiedRules.certify i.prg).isOk == false do
      throwError "a preview lacking an evaluator model reached code generation"
    let .ok other := extractEnvConeToKEnv (← Lean.getEnv) expected
      | throwError "cannot reflect {expected}"
    let some (.defn _ _ _ v _) := i.env.findDecl? (kernelName n) | throwError "missing {n}"
    let some (.defn _ _ _ want _) := other.findDecl? (kernelName expected)
      | throwError "missing {expected}"
    unless (Rules.prepare i.prg true v).expr == want do throwError "wrong rewrite for {n}"
end

section
def first (a _b : Nat) := a
@[local sinter_rule 0] theorem firstAssoc (a b c : Nat) :
    first (first a b) c = first a (first b c) := rfl
#trjitt_verify_axioms firstAssoc

def left (a b c : Nat) := first (first a b) c
def right (a b c : Nat) := first a (first b c)

/--
info: Sinter.Elab.RulesTest.left
phase 2
phase 1
phase 0
  Sinter.Elab.RulesTest.firstAssoc fired 1
-/
#guard_msgs in
#sinter_rules left

run_cmd do
  let .ok i := Rules.reflect (← Lean.getEnv) ``left | throwError "missing input"
  let .ok c := Hints.VerifiedRules.certify i.prg | throwError "expected associativity law"
  let some (.defn _ _ _ v _) := i.env.findDecl? (kernelName ``left) | throwError "missing left"
  let .ok other := extractEnvConeToKEnv (← Lean.getEnv) ``right | throwError "missing right"
  let some (.defn _ _ _ w _) := other.findDecl? (kernelName ``right) | throwError "missing body"
  unless Rules.rewrite c v == w do throwError "associativity failed"
  let .ok (idx,s) := eraseEntry i.env (kernelName ``left) (some c) | throwError "erasure failed"
  let some (.scalar 19) := evalPureModule 50 ⟨s.outFuncs.toList,idx⟩ [.scalar 19,.scalar 7,.scalar 8]
    | throwError "wrong result after reassociation"
end

section
@[local sinter_inline_phase 1] def via (g : Nat → Nat) (x : Nat) := g x
def after (g f : Nat → Nat) (x : Nat) := g (f x)
@[local sinter_rule 2] theorem fuse (g f : Nat → Nat) (x : Nat) :
    via g (via f x) = via (after g f) x := rfl
#trjitt_verify_axioms fuse
def pipeline (g f : Nat → Nat) (x : Nat) := via g (via f x)
def fused (g f : Nat → Nat) (x : Nat) := via (after g f) x
def inlined (g f : Nat → Nat) (x : Nat) := after g f x
def closedPipe (x : Nat) := via Nat.succ (via Nat.succ x)

run_cmd do
  let .ok i := Rules.reflect (← Lean.getEnv) ``pipeline | throwError "missing pipeline"
  let .ok c := Hints.VerifiedRules.certify i.prg | throwError "expected fusion law"
  let some (.defn _ _ _ v _) := i.env.findDecl? (kernelName ``pipeline) | throwError "missing input"
  let .ok other := extractEnvConeToKEnv (← Lean.getEnv) ``fused | throwError "missing fused"
  let some (.defn _ _ _ w _) := other.findDecl? (kernelName ``fused) | throwError "missing body"
  let openBody := (Hints.VerifiedRules.peelBody v).2
  let mid := Hints.VerifiedRules.phase true c.prg .high ⟨openBody,[]⟩
  unless mid.expr == (Hints.VerifiedRules.peelBody w).2 do throwError "fusion failed"
  let out := (Hints.VerifiedRules.peelBody (Rules.rewrite c v)).2
  let (head,args) := out.getAppFnArgs
  let .lam .. := head | throwError "phase 1 did not unfold via"
  let .ok expected := extractEnvConeToKEnv (← Lean.getEnv) ``inlined | throwError "missing inlined"
  let some (.defn _ _ _ goal _) := expected.findDecl? (kernelName ``inlined)
    | throwError "missing result"
  unless betaApps head args == (Hints.VerifiedRules.peelBody goal).2 do
    throwError "capture during inlining"
  let .ok k := Rules.reflect (← Lean.getEnv) ``closedPipe | throwError "missing closedPipe"
  let .ok cert := Hints.VerifiedRules.certify k.prg | throwError "missing inline or fusion law"
  let .ok (idx,s) := eraseEntry k.env (kernelName ``closedPipe) (some cert)
    | throwError "could not lower fused composition"
  let some (.scalar 42) := evalPureModule 200 ⟨s.outFuncs.toList,idx⟩ [.scalar 40]
    | throwError "wrong result for fused composition"
end

section
def ignoreArg (_ : Nat) := Nat.zero
theorem extra (x y : Nat) : ignoreArg x = ignoreArg y := rfl
#trjitt_verify_axioms extra

/-- error: Sinter rejected Sinter.Elab.RulesTest.extra (Sinter.Hints.VerifiedRules.Refusal.unboundSlot) -/
#guard_msgs in
attribute [local sinter_rule] extra

/-- error: Sinter expects phase 2, 1 or 0 -/
#guard_msgs in
attribute [local sinter_rule 3] twice
end

end Sinter.Elab.RulesTest
