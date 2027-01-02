-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.MonadUnbox
import Sinter.Perceus.RcSound

/-! An unrelated declaration cannot supply the missing budget for a
    seventeenth distinct reference position in a two-function program. -/
set_option autoImplicit false
namespace RefClosure
open Sinter.Perceus Sinter.Core.MonadUnbox

private def program (n : Nat) (padding : Bool) (escape := false) : AnfModule :=
  let callee : AnfFunDecl := {
    name := "peek", params := (List.range n).map fun i => (i,.owned)
    body := if escape then .ret (.var (n-1)) else
      .letVal n (.runtimeCall (.ref .get) [.var 0]) (.ret (.var n))
    nextFreshId := n+1 }
  -- The first read observes the private cell, the last the caller's
  -- external cell. Repeat position zero to exercise key reuse.
  let args := fun i => (List.replicate n (AnfAtom.var 0)).set i (.var 1)
  let finish := AnfExp.letVal (n+2) (.directCall 1 (args 0))
    (.letVal (n+3) (.prim .add (.var (n+2)) (.var (n+1))) (.ret (.var (n+3))))
  let calls := (List.range n).foldr (fun i rest =>
    AnfExp.letVal (2+i) (.directCall 1 (args i)) rest) finish
  let caller : AnfFunDecl := {
    name := "caller", params := [(0,.owned)], nextFreshId := n+4
    body := .letVal 1 (.runtimeCall (.ref .new) [.scalar 42]) calls }
  let unrelated : AnfFunDecl := {name := "other", params := [], body := .ret (.scalar 1)}
  ⟨[caller,callee] ++ (if padding then [unrelated] else []),0⟩

private def keepsCell (m : AnfModule) :=
  m.funcs[0]!.body matches .letVal _ (.runtimeCall (.ref .new) _) ..

private def promoted (n : Nat) (padding : Bool) :=
  let src := program n padding
  let dst := promoteLocalRefs src
  !keepsCell dst && dst.funcs.length == src.funcs.length + n

#guard promoted 17 false
#guard promoted 17 true
#guard promoted 25 false

-- A final worker returning its reference invalidates the entire group.
#guard [false,true].all fun padding =>
  let m := program 17 padding true
  let out := promoteLocalRefs m
  keepsCell out && out.funcs.length == m.funcs.length

private def check (m : AnfModule) :=
  match RcSound.evalRcModule 2048 (perceusCompileModule m) [.ctor refObjTag [.scalar 9]] with
  | .ok (.scalar 51,heap) => heap.cells.all (· == HeapCell.free)
  | _ => false

#guard [false,true].all fun padding =>
  let m := program 17 padding
  check m && check (promoteLocalRefs m)

end RefClosure
