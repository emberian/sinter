-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.AlphaHygiene
import Sinter.Perceus.Prune

set_option autoImplicit false
namespace WideANF
open Sinter.Perceus

def mix (h x : Nat) := (h*131 + x + 1) % 1000000007

-- A chain of small direct-call functions with bypass edges and unreachable islands.
def prune (x : Nat) : Nat :=
  let n := 37 + x%99
  let ds : List AnfFunDecl := (List.range n).map fun i =>
    let b := if i == 0 then AnfExp.ret (.var 0) else
      .ifScalar (.var 0) (.tailCall (i-(x+i)%4-1) [.var 0]) (.tailCall (i/2) [.var 0])
    {name := "dispatch", params := [(0,.owned)], body := b, nextFreshId := 1}
  let p := Prune.propose ds [n-1,n/3]
  if Prune.check p ds then
    (Prune.table p ds).foldl (fun h d => (Inline.edges d.body).foldl mix (mix h 7)) 17
  else 0

-- The head of each block is rebound on both arms. Width and the first
-- free name change with the input, including names above a word boundary.
def alpha (x : Nat) :=
  let n := 6+x%36
  let v := x%137
  let branch := fun seed => (List.range n).foldl
    (fun k i => AnfExp.letVal v (.prim .add (.var v) (.scalar (seed+i).toUInt64)) k)
    (.ret (.var v))
  let d : AnfFunDecl := {name := "shadow", params := [(v,.owned)], body := .ifScalar (.var v) (branch x) (branch (x+1))}
  let a := freshenDecl d
  if NoShadowDecl a then mix a.nextFreshId (maxVarExp a.body) else 0

def chain (x : Nat) : AnfFunDecl :=
  let n := 12+x%81
  let args := 5 + x%15
  let body := (List.range n).foldr (fun i k =>
    .letVal (args+i) (.prim .add (.var (args+i-1)) (.var ((i+x)%args))) k)
    (AnfExp.ret (.var (args+n-1)))
  {name := "pipeline", params := (List.range args).map (·,BorrowMode.owned),
    body, nextFreshId := args+n}

def liveness (x : Nat) :=
  let d := chain x
  let live := LiveInfo.build d.body
  let (_,answer) := (List.range d.nextFreshId).foldl (fun (row,h) i =>
    (row.first, mix h (if row.free.contains ((i+x)%d.params.length) then i+1 else 0)))
    (live,17)
  answer

def borrow (x : Nat) :=
  let n := 3 + x%49
  let k := AnfExp.letVal (n+2) (.prim .sub (.var 1) (.scalar 1))
    (.ret (.var (if x%3 == 0 then 1 else 0)))
  let e := (List.range n).foldr (fun i b =>
    AnfExp.letVal (2+i) (.prim .mul (.scalar (i+1).toUInt64) (.scalar x.toUInt64)) b) k
  let rc := perceusCompileDecl []
    {name := "elements", params := [(0,.owned)], body := .letVal 1 (.arrayGet 0 (.scalar 0)) e} 128
  mix (Inline.size rc.body) (if canBorrowSlot [] 0 1 e then n else 0)

def lower (x : Nat) :=
  let d := chain x
  let rc := perceusCompileDecl [d] d 256 true
  let f := lowerAnfDecl (Array.replicate 7 default) rc 512 (decls := [d])
  f.opsSlab.foldl (fun h b => mix h b.toNat) f.numRegs.toNat
end WideANF
