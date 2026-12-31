-- SPDX-License-Identifier: AGPL-3.0-only
import tests.observations.Producer
open Batches

def quoteBatch (n seed bump bias : Nat) : Nat :=
  let batch := shift bump (build seed n)
  charge bias batch + batch.length * 7

splice_observations quoteBatch as directQuote
#print directQuote
#print axioms directQuote_correct

def clientEntry (n : Nat) : Nat := quoteBatch n (n % 11) (n % 13) 19

-- A different client still needs to return the object itself.
def keepBatch (n seed bump : Nat) := shift bump (build seed n)

def countBatch (n seed bump : Nat) : Nat :=
  (shift bump (build seed n)).length

splice_observations countBatch as directCount within [n]
#print directCount_frame

example (n seed bump seed' bump' : Nat) :
    countBatch n seed bump = countBatch n seed' bump' :=
  directCount_frame n seed bump seed' bump'

example : quoteBatch 2 1 0 3 ≠ quoteBatch 2 5 0 3 := by decide +kernel

example (n seed bump : Nat) : countBatch n seed bump = directCount_core n :=
  congrFun (congrFun (congrFun directCount_correct n) seed) bump

def firstEntry (n : Nat) : Nat := (keepBatch 3 n 13).headD 0
def countEntry (n : Nat) : Nat := directCount_core n

def quoteLoop : Nat → Nat → Nat
  | 0, total => total
  | i+1, total =>
    let x := quoteBatch (256 + i % 17) (i % 11) (i % 13) 19
    quoteLoop i (total + x)

def benchmark (n : Nat) : Nat := quoteLoop n 0
