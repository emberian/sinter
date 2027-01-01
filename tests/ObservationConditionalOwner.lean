-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationOwnership

set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConditionalOwnerTest
open Lean Meta Elab Command Sinter.Elab

structure Slots where
  buf : Array (Option Nat)
  next : Nat
  tally : Nat

def consume (s : Slots) : Option (Nat × Slots) :=
  match s with
  | ⟨buf, n, t⟩ =>
    if n ≥ buf.size then none else
    let i := n + 0
    match buf[i]! with
    | none => none
    | some x => some (x, ⟨buf.set! i none,n+1,t+x⟩)

def step (s : Slots) :=
  match consume s with
  | none => s
  | some (_,next) => next

def report (k : Slots → Nat) (s : Slots) :=
  match consume s with
  | none => k s
  | some (_,next) => k next

def loop (k : Nat) : Nat → Slots → Slots
  | 0, s => s
  | fuel+1, s =>
    if s.tally > k then s else
    match consume s with
    | none => s
    | some (_,next) => loop k fuel next

-- A successful continuation still requiring the original owner cannot
-- take this route. Neither can a consumer that ignores failure entirely.
def snapshot (s : Slots) :=
  match consume s with
  | none => (s,s)
  | some (_,next) => (s,next)

def constantFailure (s : Slots) :=
  match consume s with
  | none => 0
  | some (_,next) => next.tally

-- Matching the surface type and finding a write do not prove that the
-- read failure is a failed transition.
def substitutes (s : Slots) : Option (Nat × Slots) :=
  match s with
  | ⟨buf,n,t⟩ =>
    if n ≥ buf.size then none else
    match buf[n]! with
    | none => some (0,⟨buf,n+1,t⟩)
    | some x => some (x,⟨buf.set! n none,n+1,t+x⟩)

def different (s : Slots) :=
  match substitutes s with
  | none => s
  | some (_,next) => next

def twice (k : Slots → Slots → Slots) (s : Slots) :=
  match consume s with
  | none => s
  | some (_,next) => k next next

def projected (o : Option (Nat × Nat)) (s : Slots) : Slots :=
  if (o.map Prod.snd).getD 3 < s.tally then s else
  match consume s with
  | none => s
  | some (_,next) => next

-- When the plan has to expose a recursive kernel step, leave the read
-- observer as a separate operation so it cannot claim the update's shell.
def guarded (o : Option (Nat × Nat)) : Nat → Slots → Slots
  | 0, s => s
  | fuel+1, s =>
    if (o.map Prod.snd).getD 3 < s.tally then s else
    match consume s with
    | none => s
    | some (_,next) => guarded o fuel next

def computed (o : Option (Nat × Nat)) (s : Slots) : Slots :=
  if (o.map (fun p => p.1 * p.2)).getD 3 < s.tally then s else
  match consume s with
  | none => s
  | some (_,next) => next

private def checkPlan (src dst : Name) : MetaM Unit := do
  let .defnInfo d ← getConstInfo src | throwError "expected source"
  let (value,proof) ← ObservationOwnership.plan d
  unless (value.find? (·.isConstOf ``Array.set!)).isSome &&
      (value.find? (·.isConstOf ``consume)).isNone do
    throwError "update did not cross the call"
  addDecl (.defnDecl {name := dst, type := d.type, value, levelParams := [], hints := .abbrev, safety := .safe})
  let type ← mkEq (mkConst src) (mkConst dst)
  addDecl (.thmDecl {name := dst.appendAfter "_link",levelParams := [],type,value := proof})

run_cmd liftTermElabM do
  checkPlan ``step `ConditionalOwnerTest.direct
  checkPlan ``report `ConditionalOwnerTest.send
  checkPlan ``loop `ConditionalOwnerTest.advance
  checkPlan ``projected `ConditionalOwnerTest.field
  checkPlan ``guarded `ConditionalOwnerTest.guardedStep
  checkPlan ``computed `ConditionalOwnerTest.expr
  for (n,keep) in [(`ConditionalOwnerTest.field,false),(`ConditionalOwnerTest.expr,true),
                   (`ConditionalOwnerTest.guardedStep,true)] do
    let .defnInfo d ← getConstInfo n | throwError "missing observation"
    unless (d.value.find? (·.isConstOf ``Option.map)).isSome == keep do
      throwError "unexpected optional observer in {n}"
  for n in [``snapshot,``constantFailure,``different,``twice] do
    let .defnInfo d ← getConstInfo n | throwError "missing control"
    unless ObservationOwnership.candidate (← getEnv) d do throwError "missed control {n}"
    if (← observing? (ObservationOwnership.plan d)).isSome then throwError "accepted {n}"
  if ((Compiler.CSimp.ext.getState (← getEnv)).map.find? ``step).isSome then
    throwError "the strategy must not install a compiler rule"

example : step = direct := direct_link
example : report = send := send_link
example : loop = advance := advance_link

-- The indexed read is guarded even on an empty input. A hole in the
-- buffer is a second genuine failure and must return the old state too.
example : (direct ⟨#[],0,19⟩).tally = 19 := rfl
example : (direct ⟨#[none],0,19⟩).next = 0 := rfl
example : (different ⟨#[none],0,19⟩).next = 1 := rfl
example : (direct ⟨#[some 7],0,19⟩).buf = #[none] := rfl
example : (advance 100 3 ⟨#[some 4,some 5,none],0,0⟩).tally = 9 := rfl
#guard (snapshot ⟨#[some 7],0,19⟩).1.buf == #[some 7]
#guard (snapshot ⟨#[some 7],0,19⟩).2.buf == #[none]
#print axioms Sinter.Core.Observation.Ownership.transport
#print axioms Sinter.Core.Observation.Ownership.decideMap
end ConditionalOwnerTest
