-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationReduce

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ObservationReduceTest
open Lean Meta Elab Command Sinter.Elab.ObservationReduce
open Sinter.Core.Observation.Reduce

-- The chosen key depends on an answer from the preceding iteration.
-- No producer result is needed by an empty loop or an unreached key.
def adaptive (n : Nat) :=
  trace id (fun _ s => s%5) (fun k => if k == 0 then 4 else 0)
    (fun _ _ v => v) n 0 .empty
#guard adaptive 0 == (0,[])
#guard adaptive 1 == (4,[0])
#guard adaptive 200 == (0,[0,4])

-- Two residues of one quotient classify the requests. Extra dependence
-- on the unprojected input would make the same optimization unsound.
def parse (x : Nat) :=
  if x / 17 % 2 == 0 then 5 else if x / 17 % 3 == 0 then 7 else 11

def loop : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => loop i ((parse (s+i) + 7*s)%91)

def bill (n : Nat) := loop n 3 + 19
run_cmd liftTermElabM do optimize ``bill `ObservationReduceTest.fast
example : bill = fast := fast_link
example (i s : Nat) : loop i s = fast.cached i s := congrFun (congrFun fast.cached_link i) s
def events (n s : Nat) :=
  trace id (fun i x => (x+i)/17%6)
    (fun k => if k%2 == 0 then 5 else if k%3 == 0 then 7 else 11)
    (fun _ x v => (v+7*x)%91) n s .empty
example (n s : Nat) : (events n s).1 = fast.cached n s ∧ (events n s).2.length ≤ 6 :=
  fast.cached_trace n s
example : fast 11 = bill 11 := congrFun fast_link.symm 11

def hidden (x : Nat) := x%5+x
def broad (x : Nat) := x%5+x%7
def q (x : Nat) := x%3
opaque externalAnswer (n : Nat) : Nat := n+1
def callsOpaque (x : Nat) := externalAnswer (x%4)

def late : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => late i (if i%2 == 0 then q s else s)
def leaks : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => leaks i (hidden s)
def large : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => large i (broad s)
def opaqueLoop : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => opaqueLoop i (callsOpaque s)

private def refuse (source : Name) : MetaM Unit := do
  let target := `ObservationReduceTest.rejected
  let accepted ← try
    optimize source target
    pure true
  catch ex =>
    unless (← ex.toMessageData.toString).contains "no finite residual" do throw ex
    pure false
  if accepted || (← getEnv).contains (target ++ `cached) then
    throwError "ineligible memoization {source}"

run_cmd liftTermElabM do
  for n in [``late,``leaks,``large,``opaqueLoop] do refuse n
  if ((Compiler.CSimp.ext.getState (← getEnv)).map.find? ``bill).isSome then
    throwError "memoization must not install a rule"

-- A different operator with the same notation is not a finite key.
section
local instance : HMod Nat Nat Nat := ⟨fun x _ => x⟩
def notBounded (x : Nat) := x%2
def shadow : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => shadow i (notBounded s)
run_cmd liftTermElabM do refuse ``shadow
end
end ObservationReduceTest
