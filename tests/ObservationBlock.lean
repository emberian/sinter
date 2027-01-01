-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAuto

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace BlockTest
open Sinter.Core.Observation.Block
open Lean Meta Elab Command Sinter.Elab

-- Different strides, a period not dividing the state cap and arbitrary
-- seeds. The time-dependent loop can wrap in the middle of a block.
def amount (x : Nat) := if x % 3 == 0 then 4 else 1
def schedule : Nat → Nat → Nat
  | 0, s => s
  | i+1,s => schedule i ((s + amount (s+i*2) + 2) % 2003)

def tick : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => tick i ((s + amount s) % 2003)

def launch (n : Nat) := schedule n ((n * 71 + 1999) % 2003)
def high (n : Nat) := tick n (2^80+19)

run_cmd liftTermElabM do
  for (source,dst) in [(``launch,`BlockTest.quick),(``high,`BlockTest.wide)] do
    let report ← ObservationAuto.optimize source dst
    unless report.loop == some "block width 64, period 3" &&
        report.selected == dst && report.cuts.size == 1 do
      throwError "expected a period-three jump, got {toJson report}"
    for ax in ← collectAxioms (dst.appendAfter "_link") do
      unless ax == ``propext || ax == ``Quot.sound do throwError "unexpected {ax}"

example : launch = quick := quick_link
example : high = wide := wide_link
example (n s : Nat) : schedule n s = quick.block n s := congrFun (congrFun quick.block_link n) s

-- Missing the wrap check changes which questions the next steps ask.
#guard window amount 0 0 5 0 2 4 == 4
#guard (4 + delta amount 0 0 2 4) % 5 == 1
#guard fast amount 0 0 5 2 (delta amount 0 0 2) 2 4 == 4

-- Refuse to jump across changes to the control path or the base case.
def wrongBase : Nat → Nat → Nat
  | 0,s => s+1
  | i+1,s => wrongBase i ((s + amount (s+i) + 2) % 2003)
def varying (x : Nat) := x + x % 2
def notPeriodic : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => notPeriodic i ((s + varying s) % 2003)

run_cmd liftTermElabM do
  for source in [``wrongBase,``notPeriodic] do
    let report ← ObservationAuto.optimize source (source.appendAfter "Attempt")
    if report.loop.any (·.startsWith "block") then throwError "incorrect jump for {source}"
  let r ← ObservationAuto.optimize ``launch `BlockTest.disabled {blockWidth := 0}
  if r.trials.any (·.strategy == "block") then throwError "disabled jump was tried"

end BlockTest

-- A non-power-of-two budget exercises a final partial block.
namespace BlockTest
open Lean Meta Elab Command Sinter.Elab
run_cmd liftTermElabM do
  let r ← ObservationAuto.optimize ``launch `BlockTest.bySeven {blockWidth := 7}
  unless r.loop == some "block width 7, period 3" do
    throwError "unrecognized block description"
example : launch = bySeven := bySeven_link
end BlockTest
