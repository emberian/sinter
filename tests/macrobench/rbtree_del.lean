-- SPDX-License-Identifier: AGPL-3.0-only
-- Upstream Lean 4 source under Apache-2.0. See LICENSE.upstream.
/-
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich
-/

inductive Color
  | red | black

inductive Tree where
  | leaf
  | node : Color → Tree → Nat → Bool → Tree → Tree

def fold (f : Nat → Bool → σ → σ) : Tree → σ → σ
  | .leaf,           b => b
  | .node _ l k v r, b => fold f r (f k v (fold f l b))

@[inline]
def balance1 : Nat → Bool → Tree → Tree → Tree
  | kv, vv, t, .node _ (.node .red l kx vx r₁) ky vy r₂   => .node .red (.node .black l kx vx r₁) ky vy (.node .black r₂ kv vv t)
  | kv, vv, t, .node _ l₁ ky vy (.node .red l₂ kx vx r)   => .node .red (.node .black l₁ ky vy l₂) kx vx (.node .black r kv vv t)
  | kv, vv, t, .node _ l  ky vy r                         => .node .black (.node .red l ky vy r) kv vv t
  | _,  _,  _, _                                          => .leaf

@[inline]
def balance2 : Tree → Nat → Bool → Tree → Tree
  | t, kv, vv, .node _ (.node .red l kx₁ vx₁ r₁) ky vy r₂  => .node .red (.node .black t kv vv l) kx₁ vx₁ (.node .black r₁ ky vy r₂)
  | t, kv, vv, .node _ l₁ ky vy (.node .red l₂ kx₂ vx₂ r₂) => .node .red (.node .black t kv vv l₁) ky vy (.node .black l₂ kx₂ vx₂ r₂)
  | t, kv, vv, .node _ l ky vy r                           => .node .black t kv vv (.node .red l ky vy r)
  | _, _,  _,  _                                           => .leaf

def isRed : Tree → Bool
  | .node .red .. => true
  | _             => false

def ins (kx : Nat) (vx : Bool) : Tree → Tree
  | .leaf => .node .red .leaf kx vx .leaf
  | .node .red a ky vy b =>
    (if kx < ky then .node .red (ins kx vx a) ky vy b
     else if kx = ky then .node .red a kx vx b
     else .node .red a ky vy (ins kx vx b))
  | .node .black a ky vy b =>
      if kx < ky then
        (if isRed a then balance1 ky vy b (ins kx vx a)
         else .node .black (ins kx vx a) ky vy b)
      else if kx = ky then .node .black a kx vx b
      else if isRed b then balance2 a ky vy (ins kx vx b)
      else .node .black a ky vy (ins kx vx b)

def setBlack : Tree → Tree
  | .node _ l k v r   => .node .black l k v r
  | e                 => e

def insert (k : Nat) (v : Bool) (t : Tree) : Tree :=
  if isRed t then setBlack (ins k v t)
  else ins k v t

-- Deletion ported from Koka rbtree-del.kk (Microsoft, MIT), in turn
-- adapted from llrbtree's Data.Set.RBTree.delete. The flag carries a
-- black-height deficit toward the root. Insertion above uses Okasaki's
-- rotations, as in the Lean and Koka benchmarks.
inductive Del where
  | done (tree : Tree) (deficit : Bool)

inductive Minimum where
  | min (result : Del) (key : Nat) (value : Bool)

def paintRed : Tree → Tree
  | .node _ l k v r => .node .red l k v r
  | .leaf => .leaf

def isBlack : Color → Bool
  | .black => true
  | .red => false

def balanceLeft (c : Color) (l : Tree) (k : Nat) (v : Bool) (r : Tree) : Del :=
  match l with
  | .node .black .. => .done (balance1 k v r (paintRed l)) (isBlack c)
  | .node .red a x y b => .done (.node .black a x y (balance1 k v r (paintRed b))) false
  | .leaf => .done (.node .black l k v r) false

def balanceRight (c : Color) (l : Tree) (k : Nat) (v : Bool) (r : Tree) : Del :=
  match r with
  | .node .black .. => .done (balance2 l k v (paintRed r)) (isBlack c)
  | .node .red a x y b => .done (.node .black (balance2 l k v (paintRed a)) x y b) false
  | .leaf => .done (.node .black l k v r) false

def delMin : Tree → Minimum
  | .leaf => .min (.done .leaf false) 0 false
  | .node .black .leaf k v .leaf => .min (.done .leaf true) k v
  | .node .black .leaf k v r => .min (.done (setBlack r) false) k v
  | .node .red .leaf k v r => .min (.done r false) k v
  | .node c l k v r =>
    match delMin l with
    | .min (.done t true) x y => .min (balanceRight c t k v r) x y
    | .min (.done t false) x y => .min (.done (.node c t k v r) false) x y

def del (key : Nat) : Tree → Del
  | .leaf => .done .leaf false
  | .node c l k v r =>
    if key < k then
      match del key l with
      | .done t true => balanceRight c t k v r
      | .done t false => .done (.node c t k v r) false
    else if k < key then
      match del key r with
      | .done t true => balanceLeft c l k v t
      | .done t false => .done (.node c l k v t) false
    else
      match r with
      | .leaf => if isBlack c then
                   if isRed l then .done (setBlack l) false else .done l true
                 else .done l false
      | .node .. =>
        match delMin r with
        | .min (.done t true) x y => balanceLeft c l x y t
        | .min (.done t false) x y => .done (.node c l x y t) false

def delete (key : Nat) (t : Tree) : Tree :=
  match del key t with
  | .done t' _ => setBlack t'

def build (total : Nat) : Nat → Tree → Tree
  | 0, t => t
  | i+1, t =>
    let a := insert i (i % 10 = 0) t
    let b := if i % 4 = 0 then delete (i + (total-i)/5) a else a
    build total i b

@[export macro_entry] def bench (n : Nat) : Nat :=
  fold (fun k v acc => (acc * 31 + 2*k + (if v then 1 else 0)) % 1000000007) (build n n .leaf) 0
