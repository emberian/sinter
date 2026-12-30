/- SPDX-License-Identifier: AGPL-3.0-only -/
namespace UpfrontFixture

def mix (x y z w : UInt64) : UInt64 :=
  UInt64.xor (UInt64.add x y) (UInt64.sub z w)

def keep (x : UInt64) : UInt64 := x
def double (x : UInt64) : UInt64 := UInt64.add x x
def quadruple (x : UInt64) : UInt64 := double (double x)
def add (x y : UInt64) : UInt64 := UInt64.add x y
def sum3 (x y z : UInt64) : UInt64 := UInt64.add (add x y) z
def next (n : Nat) : Nat := Nat.succ n

inductive Steps where
  | stop
  | more (rest : Steps)

noncomputable def iterAdd (s : Steps) (x y : UInt64) : UInt64 :=
  Steps.rec (motive := fun _ => UInt64) x (fun _ acc => UInt64.add acc y) s

noncomputable def addTwice (x y : UInt64) : UInt64 :=
  iterAdd (.more (.more .stop)) x y

def countStep (_i acc : Nat) : Nat := Nat.succ acc

noncomputable def countFrom (seed n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) seed countStep n

noncomputable def countInline (seed n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) seed (fun _ acc => Nat.succ acc) n

def diff (x y : UInt64) : UInt64 := UInt64.sub x y
def product (x y : UInt64) : UInt64 := UInt64.mul x y
def band (x y : UInt64) : UInt64 := UInt64.land x y
def bor (x y : UInt64) : UInt64 := UInt64.lor x y
def bxor (x y : UInt64) : UInt64 := UInt64.xor x y
def choose (c : Nat) (x y : UInt64) : UInt64 :=
  Nat.casesOn (motive := fun _ => UInt64) c y (fun _ => x)
def branch (c : Nat) (x y : UInt64) : UInt64 := choose c x y

noncomputable def counted (seed n : Nat) : Nat := countInline seed n

def quotient (x y : UInt64) : UInt64 := UInt64.div x y

partial def forever (x : UInt64) : UInt64 := forever x
end UpfrontFixture
