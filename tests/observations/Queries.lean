-- SPDX-License-Identifier: AGPL-3.0-only
set_option autoImplicit false

-- Standalone input without an optimizer import or special attributes.
namespace Queries

def compact (xs : Array Nat) : Array Nat :=
  match xs.toList with
  | [] => #[]
  | [x] => #[x]
  | x::y::ys => ((y::ys).foldl (fun p z =>
    if p.1 = z then (z,p.2) else (z,p.2.push z)) (x,#[x])).2

def question (q : Nat) :=
  let xs := (Array.range (32+q%53)).map fun i =>
    let t := i / (1+q%4)
    (t*t+2*t+q)%11
  let ys := compact xs
  ys.foldl (fun a v => (a*7+v)%16381) ys.size

def queryLoop (n : Nat) :=
  (List.range n).foldl (fun h i => (h + question (i+h))%65521) 0

end Queries

def main (args : List String) : IO Unit :=
  IO.println (Queries.queryLoop (args.headD "0").toNat!)
