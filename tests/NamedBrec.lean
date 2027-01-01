-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationRelink

/-! Relink through an ordinary name. The first step reads at most the
    immediate predecessor. The second needs a previous result from the
    history. Both must still compute the original function. -/
set_option autoImplicit false
set_option Elab.async false
namespace NamedBrec
open Lean Meta Elab Command Sinter.Elab.ObservationRelink

def walk : Nat → Nat → Nat
  | 0, h => h
  | i+1, h => walk i ((37*h + i) % 1000003)

def start (n : Nat) := walk n 17

def older : Nat → Nat
  | 0 => 2
  | 1 => 7
  | n+2 => (older n + 3 * older (n+1)) % 1000003

def observe (n : Nat) := older n

-- The solver can unfold Nat.below in a lambda annotation while the
-- declaration still carries the original interface. Keep that distinction.
private def clone (root worker candidate out : Name) : MetaM Unit := do
  let .defnInfo d ← getConstInfo worker | throwError "missing step"
  let .lam x ty (.lam h hist body hi) xi := d.value | throwError "unexpected step"
  let exposed ← withLocalDeclD x ty fun arg => do
    let reduced ← whnf (hist.instantiate1 arg)
    unless reduced.isAppOf ``Nat.rec do throwError "expected an unfolded history, got {reduced}"
    return reduced.abstract #[arg]
  let value := Expr.lam x ty (.lam h exposed body hi) xi
  addDecl (.defnDecl {name := candidate,levelParams := [],type := d.type,value,hints := .abbrev,safety := .safe})
  let witness := candidate.appendAfter "_link"
  let type ← mkEq (mkConst worker) (mkConst candidate)
  addDecl (.thmDecl {name := witness,levelParams := [],type,value := ← mkEqRefl d.value})
  relink root out #[(worker,candidate,witness)]

run_cmd liftTermElabM do
  clone ``start ``walk._f `NamedBrec.advance `NamedBrec.fast
  clone ``observe ``older._f `NamedBrec.past `NamedBrec.history

example : start = fast := fast_link
example : observe = history := history_link

end NamedBrec
