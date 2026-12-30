-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Anf

/-! Share the fields of a closed, loop-invariant constructor producer.
    Peel the first test so a zero-trip loop never evaluates the producer.
    Only the private worker receives the additional parameters. -/
set_option autoImplicit false
namespace Sinter.Perceus.InvariantCase

private abbrev Scan := StateT (List Nat) Option

/-- Check the transitive call graph, including mutually recursive SCCs.
    Unknown calls and primitives with observable state prevent sharing. -/
private def pureTree (ds : Array AnfFunDecl) : Nat → AnfExp → Scan Unit
  | 0, _ => failure
  | fuel+1, e => do
    let walk := pureTree ds fuel
    let call := fun (f : Nat) => do
      if !(← get).contains f then
        let some d := ds[f]? | failure
        modify (f :: ·)
        walk d.body
    match e with
    | .ret .. | .jmp .. => pure ()
    | .tailCall f _ => call f
    | .jp _ _ l r | .ifScalar _ l r => walk l *> walk r
    | .cases _ arms deflt =>
      for .mk _ _ _ b in arms do walk b
      if let some b := deflt then walk b
    | .letVal _ r b _ =>
      match r with
      | .directCall f _ => call f
      | .runtimeCall (.numeric _) _ | .runtimeCall (.literal _) []
      | .runtimeCall (.bytes .get) _ | .atom .. | .prim .. | .ctorBox ..
      | .projField .. | .arrayLen .. | .arrayGet .. => pure ()
      | _ => failure
      walk b
    | _ => failure

/-- Keep loop-invariant names unshadowed on every redirected edge. -/
private def redirect (src dst : Nat) (extra : List Nat) : Nat → AnfExp → Option AnfExp
  | 0, _ => none
  | fuel+1, e => do
    let go := redirect src dst extra fuel
    match e with
    | .tailCall f args =>
      if f != src then return e
      return .tailCall dst (args ++ extra.map AnfAtom.var)
    | .letVal x r b rep =>
      guard (!extra.contains x)
      return .letVal x r (← go b) rep
    | .ifScalar c l r => return .ifScalar c (← go l) (← go r)
    | .jp j ps l r =>
      guard (!ps.any extra.contains)
      return .jp j ps (← go l) (← go r)
    | .cases x arms d =>
      let arms' ← arms.mapM fun (.mk t sc ps b) => do
        guard (!ps.any extra.contains)
        pure (AnfAlt.mk t sc ps (← go b))
      return .cases x arms' (← d.mapM go)
    | .ret .. | .jmp .. => return e
    | _ => none

private def split? (ds : Array AnfFunDecl) (i worker : Nat)
    (d : AnfFunDecl) : Option (AnfFunDecl × AnfFunDecl) := do
  let .letVal c test@(.runtimeCall (.numeric .eq) _) (.ifScalar (.var y) done step) := d.body | none
  guard (c == y)
  let .letVal bytes lit@(.runtimeCall (.literal _) []) (.letVal p call@(.directCall _ args)
    (.cases x [.mk tag false fields body] none)) := step | none
  guard (x == p && !expMentionsVar p body && !fields.isEmpty)
  guard (args.all fun | .var v => v == bytes | .scalar _ => true)
  let xs := d.params.map Prod.fst
  let extra := bytes :: fields
  let vars := c :: p :: xs ++ extra
  guard (vars.eraseDups.length == vars.length && !xs.contains c)
  guard (d.layout.rawReads.isEmpty && !extra.any d.layout.wide.contains)
  let _ ← (pureTree ds 256 d.body).run [i]
  let loop ← redirect i worker extra 256 body
  let start := AnfExp.tailCall worker ((xs ++ extra).map AnfAtom.var)
  let first := AnfExp.letVal bytes lit (.letVal p call (.cases p [.mk tag false fields start] none))
  let wrap := fun e => AnfExp.letVal c test (.ifScalar (.var c) done e)
  return ({d with body := wrap first},
    {d with name := d.name ++ "._invariant", body := wrap loop
            params := d.params ++ extra.map (·, BorrowMode.owned)})

def share (m : AnfModule) : AnfModule := Id.run do
  let ds := m.funcs.toArray
  let mut out := ds
  for i in [:ds.size] do
    if let some (entry,worker) := split? ds i out.size ds[i]! then
      out := (out.set! i entry).push worker
  return {m with funcs := out.toList}

end Sinter.Perceus.InvariantCase
