-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationShape
import Sinter.Elab.ObservationSpine

set_option autoImplicit false

namespace Exposure
open Lean Elab Command Sinter.Elab

-- A producer and a consumer may meet after beta reduction, including
-- when one of the operation names is passed as a value.
def partialConsumer (xs : List Nat) (n : Nat) :=
  xs.length + ((fun (k : List Nat → Nat) => k (List.range n)) List.length)
def partialProducer (xs : List Nat) (n : Nat) :=
  xs.length + ((fun (p : Nat → List Nat) => (p n).length) List.range)
def separate (xs : List Nat) :=
  let ys := List.range xs.length
  ys.sum + xs.length
def connected (xs : List Nat) :=
  let ys := List.range xs.length
  ys.sum + (ys.map Nat.succ).length

run_cmd do
  for src in [``partialConsumer, ``partialProducer, ``connected] do
    ObservationSynthesis.discover [ObservationSpine.strategy] (mkIdent src)

run_cmd liftTermElabM do
  let .defnInfo d ← getConstInfo ``separate | throwError "missing source"
  if (← observing? (ObservationSpine.plan d)).isSome then throwError "unconnected stages"

example (xs : List Nat) (n : Nat) : partialConsumer_spine xs n = xs.length + n := rfl
example (xs : List Nat) (n : Nat) : partialProducer_spine xs n = xs.length + n := rfl
example : connected = connected_spine := connected_spine_correct

-- The first branch is independent of the structural argument. Smart
-- unfolding alone cannot expose it for an unknown list. Keep the
-- recursive equations even when Lean provides a smart unfolding lemma.
def read : List Nat → Nat → Nat
  | _, 0 => 77
  | [], _+1 => 6
  | x::xs, i+1 => x + read xs (i+3)
termination_by structural xs _ => xs

def dynamic (x : Nat) := List.range x
def client (x : Nat) := read (dynamic x) 0

run_cmd liftTermElabM do
  let .defnInfo d ← getConstInfo ``client | throwError "missing client"
  let (v,h) ← ObservationShape.plan d
  let name := `Exposure.scalar
  addDecl (.defnDecl {name,type := d.type,value := v,levelParams := [],hints := .abbrev,safety := .safe})
  let type ← Meta.mkEq (mkConst d.name) (mkConst name)
  addDecl (.thmDecl {name := name.appendAfter "_link",levelParams := [],type,value := h})

example : client = scalar := scalar_link
example (n : Nat) : scalar n = 77 := rfl
end Exposure
