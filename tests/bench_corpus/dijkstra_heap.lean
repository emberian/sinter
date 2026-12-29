-- SPDX-License-Identifier: AGPL-3.0-only
structure Graph where
  offsets : Array Nat
  targets : Array Nat
  weights : Array Nat

-- A directed ring guarantees reachability. Add variable degree shortcuts.
partial def graph (n u k seed : Nat) (g : Graph) : Graph :=
  if u = n then g else
  if k = 3+u%5 then
    graph n (u+1) 0 seed {g with offsets := g.offsets.push g.targets.size}
  else
    let s := (seed*48271)%2147483647
    let v := if k = 0 then (u+1)%n else s%n
    graph n u (k+1) s ⟨g.offsets, g.targets.push v, g.weights.push (1+s%127)⟩

-- Keep a logical size so extractions need no buffer resizing.
structure Queue where
  items : Array (Nat × Nat)
  size : Nat

partial def bubble (a : Array (Nat × Nat)) (i : Nat) : Array (Nat × Nat) :=
  let p := (i-1)/2
  if a[i]!.1 < a[p]!.1 then bubble (a.swapIfInBounds i p) p else a

def enqueue (q : Queue) (d u : Nat) : Queue :=
  let a := if q.size = q.items.size then q.items.push (d,u) else q.items.set! q.size (d,u)
  ⟨bubble a q.size, q.size+1⟩

partial def down (a : Array (Nat × Nat)) (i n : Nat) : Array (Nat × Nat) :=
  let l := 2*i+1
  if n ≤ l then a else
    let c := if l+1 < n then (if a[l+1]!.1 < a[l]!.1 then l+1 else l) else l
    if a[c]!.1 < a[i]!.1 then down (a.swapIfInBounds c i) c n else a

partial def relax (g : Graph) (d j stop : Nat) (ds : Array Nat) (q : Queue) :
    Array Nat × Queue :=
  if j = stop then (ds,q) else
    let v := g.targets[j]!
    let cost := d + g.weights[j]!
    if cost < ds[v]! then relax g d (j+1) stop (ds.set! v cost) (enqueue q cost v)
    else relax g d (j+1) stop ds q

partial def shortest (g : Graph) (ds : Array Nat) (q : Queue) : Array Nat :=
  if q.size = 0 then ds else
    let (d,u) := q.items[0]!
    let k := q.size-1
    let rest : Queue := ⟨down (q.items.swapIfInBounds 0 k) 0 k,k⟩
    if ds[u]! < d then shortest g ds rest else
      let (next,heap) := relax g d g.offsets[u]! g.offsets[u+1]! ds rest
      shortest g next heap

partial def hashDist (ds : Array Nat) (i : Nat) (h : UInt64) : UInt64 :=
  if i = ds.size then h else hashDist ds (i+1) (h*131+UInt64.ofNat ds[i]!)

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let g := graph n 0 0 37 ⟨(Array.mkEmpty (n+1)).push 0, Array.mkEmpty (5*n), Array.mkEmpty (5*n)⟩
  let ds := (Array.replicate n (128*n)).set! 0 0
  hashDist (shortest g ds ⟨(Array.mkEmpty n).push (0,0),1⟩) 0 0
