-- SPDX-License-Identifier: AGPL-3.0-only
-- Trace a sequence of foreign keys. Missing rows and disabled accounts
-- short-circuit at different levels of the same lookup pipeline.
def fetch (rows : Array Nat) (key : Nat) : Option Nat :=
  if key < rows.size then some rows[key]! else none

def enabled (key : Nat) : Option Nat :=
  if key%19 = 0 then none else some key

def resolve (users teams plans : Array Nat) (id : Nat) : Option Nat :=
  (fetch users id).bind fun user =>
  (enabled user).bind fun owner =>
  (fetch teams owner).bind fun team =>
  (fetch users team).bind fun manager =>
  (enabled manager).bind fun active =>
  (fetch plans active).bind fun plan =>
  (fetch teams plan).bind fun region =>
  (fetch plans region).bind fun rate =>
  some (rate + plan*3 + team*5)

partial def table (n k : Nat) (a : Array Nat) : Array Nat :=
  if a.size = n then a else table n k (a.push ((a.size*k+11)%(n+13)))

partial def query (users teams plans : Array Nat) (i : Nat) (h : UInt64) : UInt64 :=
  if i = 0 then h else
    let value := match resolve users teams plans (i%4103) with
      | some v => v+1
      | none => 0
    query users teams plans (i-1) (h*31+UInt64.ofNat value)

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  query (table 4096 103 Array.empty) (table 4096 17 Array.empty) (table 4096 79 Array.empty) n 0
