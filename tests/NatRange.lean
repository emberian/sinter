-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.NatRange

set_option autoImplicit false
namespace NatRangeTest
open Sinter.Core.NatRange Sinter.Perceus

def wrap (step : AnfExp) : AnfExp :=
  .dup 2 (.letVal 4 (.runtimeCall (.numeric .lt) [.scalar 0,.var 2])
    (.ifScalar (.var 4)
      (.letVal 5 (.runtimeCall (.numeric .sub) [.var 2,.scalar 1]) step)
      (.drop 2 (.ret (.var 3)))))

def enter := AnfExp.jmp 0 [.var 0,.var 1]
def back (i : Nat := 5) := AnfExp.jmp 0 [.var i,.var 7]

def step (rhs : AnfRhs) (i : Nat := 5) : AnfExp :=
  .dup 3 (.letVal 6 (.runtimeCall (.numeric .add) [.var 3,.var 5])
    (.letVal 7 rhs (back i)))

def inspect (e : AnfExp) := analyze? 0 [2,3] (wrap e) enter

def combine := AnfRhs.runtimeCall (.numeric .addMod) [.var 6,.scalar 3,.scalar 19]

#guard (inspect (step combine)).any fun p => p.limit == 18 && p.next.hi == 18
#guard (inspect (step combine 3)).isNone
#guard (inspect (step (.runtimeCall (.numeric .add) [.var 6,.scalar 1]))).isNone
#guard (inspect (step (.runtimeCall (.numeric .mod) [.var 6,.scalar 0]))).isNone
#guard (inspect (step (.runtimeCall (.numeric .mod) [.var 20,.scalar 3]))).isNone
#guard (inspect (step (.runtimeCall (.numeric .mul) [.var 6,.scalar (2^55)]))).isNone
#guard (inspect (step (.directCall 1 [.var 6]))).isNone
#guard (inspect (step (.ctorBox 0 [.var 6]))).isNone

def branch (fall : AnfExp) : AnfExp :=
  .jp 8 [6] (.letVal 7 combine (back 5))
    (.letVal 9 (.runtimeCall (.numeric .eq) [.var 3,.scalar 0])
      (.ifScalar (.var 9) (.jmp 8 [.var 5]) fall))

#guard (inspect (branch (.jmp 8 [.scalar 1]))).isSome
#guard (inspect (branch (.jmp 0 [.scalar 2,.scalar 0]))).isNone
#guard (inspect (branch (.jmp 8 [.scalar (2^62)]))).isNone

#guard (reciprocal? 17 (2^30+19)).isSome
#guard (reciprocal? 0 1).isNone
#guard (reciprocal? (2^62) (2^61)).isNone

#print axioms Reciprocal.exact
#print axioms Reciprocal.word
#print axioms reduce_once
end NatRangeTest
