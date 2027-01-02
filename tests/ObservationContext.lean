-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationContext

set_option autoImplicit false
namespace ContextTest
open Lean Meta Elab Command Sinter.Elab

-- The table is unknown in the recursive function. In a caller, it
-- contains an input-dependent flag. Only the evolving cursor and the
-- remaining time determine which fields the next step will read.
structure Catalog where
  active : Bool
  rates : List Nat

def quote (c : Catalog) (k : Nat) (off : Bool) :=
  if !c.active || off then 3 else c.rates[k]?.getD 5

def loop (c : Catalog) : Nat → Nat → Nat
  | 0,s => s
  | n+1,s =>
    let v := quote c ((n+s)%5) ((n/3)%2 == 0)
    loop c n ((s*7+v)%997)

def query (n : Nat) := loop ⟨n%2 == 0,[11,8,19,20]⟩ n 13

run_cmd liftTermElabM do
  let .defnInfo d ← getConstInfo ``query | throwError "missing query"
  unless ObservationContext.candidate (← getEnv) d do throwError "missed context"
  let (v,h) ← ObservationContext.plan d
  let some recursor := v.find? (·.isAppOfArity ``Nat.rec 5)
    | throwError "missing residual loop"
  unless recursor.getAppArgs[1]!.isLambda do
    throwError "identity base must expose its state binder"
  for name in [``loop,``quote,``Catalog.mk] do
    if v.getUsedConstants.contains name then throwError "retained {name}"
  addDecl (.defnDecl {name := `ContextTest.fast, type := d.type, levelParams := [], value := v,
                      hints := .abbrev, safety := .safe})
  let ty ← mkEq (mkConst d.name) (mkConst `ContextTest.fast)
  addDecl (.thmDecl {name := `ContextTest.link, levelParams := [], type := ty, value := h})

example : query = fast := link
example : query 0 = fast 0 := rfl
example : query 25 = fast 25 := by decide +kernel

def wrongBase (c : Catalog) : Nat → Nat → Nat
  | 0,s => s+9
  | n+1,s => wrongBase c n (s + quote c (n%5) false)
def huge (c : Catalog) : Nat → Nat → Nat
  | 0,s => s
  | n+1,s => huge c n (s + quote c ((n+s)%16) (n%15 == 0))
def policy (c : Catalog) : Nat → Nat → Nat
  | 0,s => s
  | n+1,s => policy c n (s + quote c (n%5) false)
opaque external : Catalog := ⟨true,[3]⟩

def wrong (n : Nat) := wrongBase ⟨true,[1]⟩ n 1
def tooWide (n : Nat) := huge ⟨true,[3]⟩ n 5
def hidden (n : Nat) := policy external n 7
def openClient (c : Catalog) (n : Nat) := loop c n 8

run_cmd liftTermElabM do
  for n in [``wrong,``tooWide,``hidden,``openClient] do
    let .defnInfo d ← getConstInfo n | throwError "missing test"
    if (← observing? (ObservationContext.plan d)).isSome then
      throwError "unexpected plan for {n}"

end ContextTest
