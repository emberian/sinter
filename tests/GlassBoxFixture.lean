/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Elab.Contracts

namespace Probe
inductive Tree where
  | leaf
  | fork (x y : Tree)

@[sinter_zero_alloc, sinter_fip, no_pap]
def identity (x : Tree) := x

def cold (b : Bool) (x : Tree) : Tree :=
  match b with
  | false => x
  | true => .fork x x

def mirror (t : Tree) : Tree :=
  match t with
  | .leaf => .leaf
  | .fork x y => .fork y x

noncomputable def sum (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i acc => Nat.add acc i) n

def pressure (a b c d e f g h i j k l m n o p : Tree) : Tree :=
  .fork (.fork (.fork (.fork a b) (.fork c d)) (.fork (.fork e f) (.fork g h)))
        (.fork (.fork (.fork i j) (.fork k l)) (.fork (.fork m n) (.fork o p)))

def apply (f : Tree → Tree) (x : Tree) := f x
def make (x : Tree) : Tree → Tree := Tree.fork x

@[sinter_zero_alloc]
def rejected (b : Bool) (x : Tree) : Tree :=
  match b with
  | false => x
  | true => .fork x x

@[fip]
def excessive (x : Tree) := Tree.fork x x

@[sinter_no_pap]
def indirect (f : Tree → Tree) (x : Tree) := f x
end Probe
