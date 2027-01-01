-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationPrepared

set_option autoImplicit false
namespace PreparedAutoTest
open Lean Meta Elab Command Sinter.Elab Sinter.Core.Observation

-- No hint is attached to this implementation or its caller.
def keep (xs : Array Nat) : Array Nat :=
  match xs.toList with
  | [] => #[]
  | [x] => #[x]
  | x::y::ys => ((y::ys).foldl (fun p z =>
    if p.1 = z then (z,p.2) else (z,p.2.push z)) (x,#[x])).2

def digest (n w offset b m : Nat) :=
  let xs := (Array.range n).map fun i =>
    let k := i / w
    (k*k + k + offset) % 7
  let ys := keep xs
  ys.foldl (fun h v => (h*b + v)%m) ys.size

def sample (w i : Nat) := (i/w + 2*(i/w))%13
def update (h v : Nat) := (h*43 + v)%79
def named (n w : Nat) :=
  let ys := Runs.compress ((Array.range n).map (sample w))
  let count := ys.size
  ys.foldl update count

-- The expensive seed is a strict outer binding. It must not move
-- into the generator when the intermediate arrays disappear.
def costly (n : Nat) := (List.range n).foldl (· + ·) 0
def captured (n : Nat) :=
  let offset := costly n
  let xs := (Array.range n).map fun i => i/4 + offset
  let ys := keep xs
  ys.foldl (fun h v => (h*17 + v)%31) ys.size

-- An array binding can be an input to the generator rather than an
-- intermediate array eliminated by the plan.
def values (n : Nat) := (Array.range (n+1)).map fun x => x*x
def table (n : Nat) :=
  let v := values n
  let xs := (Array.range n).map fun i => v[i/3]?.getD 0
  let ys := keep xs
  ys.foldl update ys.size

-- Keep the full traversal if the quotient does not capture the index
-- or is implemented by an unfamiliar instance.
def mixed (n w : Nat) :=
  let ys := keep ((Array.range n).map fun i => i/w + i)
  ys.foldl update ys.size
abbrev customDiv : HDiv Nat Nat Nat := ⟨Nat.add⟩
def nonstandard (n w : Nat) :=
  let ys := keep ((Array.range n).map fun i => @HDiv.hDiv Nat Nat Nat customDiv i w)
  ys.foldl update ys.size

def wrong (n : Nat) :=
  let ys := keep ((Array.range n).map fun i => i/3)
  ys.foldl update (ys.size+1)
def clipped (n : Nat) :=
  let ys := keep ((Array.range n).map fun i => i/3)
  ys.foldl update ys.size 1
def nonlinear (n : Nat) :=
  let ys := keep ((Array.range n).map fun i => i/3)
  ys.foldl (fun h v => (h*(h+1)+v)%13) ys.size
def corrupt (n : Nat) :=
  let ys := ((Array.range n).map fun i => i/3).reverse
  ys.foldl update ys.size
def external (n : Nat) (f : Nat → Nat) :=
  let ys := keep ((Array.range n).map f)
  ys.foldl update ys.size

private def test (name : Name) (bucket : Bool) : MetaM Unit := do
  let .defnInfo d ← getConstInfo name | failure
  let strategy := ObservationPrepared.strategy
  unless strategy.candidate (← getEnv) d do throwError "missed {name}"
  let (v,h) ← strategy.plan d
  let calls := v.getUsedConstants
  unless calls.contains ``Prepared.one && (calls.contains ``Prepared.bucketCount == bucket) do
    throwError "unexpected stream {v}"
  if [``Array.foldl,``Array.map,``Array.range,``keep,``Runs.compress].any calls.contains then
    throwError "surviving producer in {v}"
  if name == ``captured || name == ``table then
    let capture := if name == ``captured then ``costly else ``values
    let .lam _ _ (.letE _ _ rhs body _) _ := v | throwError "capture was sunk"
    unless rhs.isAppOf capture && !body.getUsedConstants.contains capture do
      throwError "capture duplicated"
  let dst := name.appendAfter "_stream"
  addAndCompile (.defnDecl {name := dst, levelParams := [], type := d.type, value := v,
                            hints := .abbrev, safety := .safe})
  let type ← mkEq (mkConst name) (mkConst dst)
  let link := dst.appendAfter "_link"
  addDecl (.thmDecl {name := link, levelParams := [], type, value := h})
  for ax in ← collectAxioms link do
    unless ax == ``propext || ax == ``Quot.sound do throwError "unexpected axiom {ax} in {link}"

run_cmd liftTermElabM do
  for n in [``digest,``named,``captured,``table] do test n true
  for n in [``mixed,``nonstandard] do test n false
  for n in [``wrong,``clipped,``nonlinear,``corrupt,``external] do
    let .defnInfo d ← getConstInfo n | failure
    unless ObservationPrepared.candidate (← getEnv) d do throwError "skipped control {n}"
    if (← observing? (ObservationPrepared.plan d)).isSome then throwError "accepted {n}"

example : digest = digest_stream := digest_stream_link
example : named = named_stream := named_stream_link
#guard (List.range 31).all fun n =>
  [0,1,2,3,7,31].all fun w =>
    digest n w 2 3 0 == digest_stream n w 2 3 0 &&
    digest n w 4 5 13 == digest_stream n w 4 5 13 &&
    mixed n w == mixed_stream n w &&
    named n w == named_stream n w && nonstandard n w == nonstandard_stream n w

end PreparedAutoTest
