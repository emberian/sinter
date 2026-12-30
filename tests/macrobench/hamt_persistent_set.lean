-- SPDX-License-Identifier: AGPL-3.0-only
-- Multiplication by an odd word permutes the keys. A branch uses one
-- bitmap bit per occupied slot, with subtries packed in slot order.
inductive Keys where
  | nil
  | one (k : UInt64)
  | node (bits : UInt32) (a : Array Keys)
  deriving Inhabited

def hashKey (i : Nat) := UInt64.mul (UInt64.ofNat i) 11400714819323198485

def slot (k : UInt64) (s : Nat) :=
  UInt32.shiftLeft 1 (UInt32.ofNat ((UInt64.shiftRight k (UInt64.ofNat s)).toNat % 32))

partial def popcount (x : UInt32) (c : Nat) : Nat :=
  if x = 0 then c else popcount (UInt32.land x (UInt32.sub x 1)) (c+1)

def offsetOfBit (m b : UInt32) := popcount (UInt32.land m (UInt32.sub b 1)) 0

partial def openSlot (a : Array Keys) (i endPos : Nat) (k : UInt64) : Array Keys :=
  if i = endPos then a.set! i (.one k)
  else openSlot (a.set! endPos a[endPos-1]!) i (endPos-1) k

partial def addKey (t : Keys) (k : UInt64) (s : Nat) : Keys :=
  match t with
  | .nil => .one k
  | .one old =>
    if old = k then t else addKey (.node (slot old s) #[t]) k s
  | .node m a =>
    let b := slot k s
    let i := offsetOfBit m b
    if UInt32.land m b = 0 then
      .node (UInt32.lor m b) (openSlot (a.push .nil) i a.size k)
    else .node m (a.set! i (addKey a[i]! k (s+5)))

partial def hasKey (t : Keys) (k : UInt64) (s : Nat) : Bool :=
  match t with
  | .nil => false
  | .one old => old == k
  | .node m a =>
    let b := slot k s
    if UInt32.land m b = 0 then false
    else hasKey a[offsetOfBit m b]! k (s+5)

-- Retain immutable roots across updates. Build a second set on even keys.
partial def history (a b : Keys) (i n : Nat) (roots : Array Keys) :
    Keys × Keys × Array Keys :=
  if i = n then (a, b, roots)
  else
    let next := if i % 1024 = 0 then roots.push a else roots
    history (addKey a (hashKey i) 0) (addKey b (hashKey (2*i)) 0) (i+1) n next

partial def collect (a b acc : Keys) (intersection : Bool) : Keys :=
  match a with
  | .nil => acc
  | .one k => if hasKey b k 0 == intersection then addKey acc k 0 else acc
  | .node _ xs => loop xs 0 acc
where
  loop (xs : Array Keys) (j : Nat) (t : Keys) : Keys :=
    if j = xs.size then t else loop xs (j+1) (collect xs[j]! b t intersection)

partial def checkVersions (both diff : Keys) (roots : Array Keys) (i n h : Nat) : Nat :=
  if i = n then h else
    let v := (i*79+7) % roots.size
    let k := hashKey i
    let old := hasKey roots[v]! k 0
    let x := hasKey both k 0
    let y := hasKey diff k 0
    if old != (i < v*1024) || x == y || x != (i % 2 == 0) then 0
    else checkVersions both diff roots (i+1) n
      ((h*31 + (if x then 1 else 2) + (if old then 4 else 0)) % 1000000007)

@[export macro_entry] def bench (n : Nat) : Nat :=
  let (a,b,roots) := history .nil .nil 0 n #[]
  checkVersions (collect a b .nil true) (collect a b .nil false) roots 0 n 17
