-- SPDX-License-Identifier: AGPL-3.0-only
/-! Keep the original program independent of Sinter and of any chosen schedule. -/
set_option autoImplicit false

namespace Dispatch

def price (x : Nat) :=
  (([3,2,7,1] : List Nat).zipIdx (x % 4)).foldl (fun a p => a + p.2 * p.1) 0

def joint (x : Nat) := ([x%4,x%6] : List Nat).foldl (fun s i => 10*s+i) 0

def walk : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => walk i ((s + price (s+i) + 13) % 1000003)

def run (n : Nat) := walk n 17
end Dispatch

def main (args : List String) : IO Unit :=
  IO.println (Dispatch.run (args.headD "0").toNat!)
