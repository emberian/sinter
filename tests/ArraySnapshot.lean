-- SPDX-License-Identifier: AGPL-3.0-only
set_option autoImplicit false
namespace ArraySnapshot
structure Row where
  data : Array Nat
  bonus : Array Nat

def changed (r : Row) (v : Nat) :=
  let size := r.data.size
  let next := r.data.push v
  let extra := if v % 2 == 0 then r.bonus.size else r.data.size
  size*101 + next.size*17 + r.data.size*7 + extra + r.data[0]!

def right (r : Row) := if r.data.size == 0 then none else some r.data[0]!
def insert (r : Row) (n : Nat) : Row := {r with data := r.data.push n}

def client (r : Row) (v : Nat) :=
  let y := right r
  let s := insert r v
  match y with
  | none => r.data.size + 73
  | some k => k + r.data.size + 11*s.data.size + s.data[v%3]!

def run (n : Nat) :=
  let a := Array.replicate (3+n%17) n
  let r : Row := ⟨a,Array.replicate (1+n%9) 0⟩
  let w := changed r (n+1)
  let c := client r n
  let empty := client ⟨#[],a⟩ n
  w + c + empty + 3*r.data.size
end ArraySnapshot
