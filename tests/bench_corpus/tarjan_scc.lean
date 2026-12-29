-- SPDX-License-Identifier: AGPL-3.0-only
-- Ring segments with chords and cross edges to earlier segments.
partial def build (n : Nat) (g : Array (Array Nat)) : Array (Array Nat) :=
  let u := g.size
  if u = n then g else
    let base := u/17*17
    let next := if u+1 = n then base else if u%17 = 16 then base else u+1
    let edges := ((Array.mkEmpty 3).push next).push (base + (u*13)%(u-base+1))
    let edges := edges.push ((u*31+17)%(u+1))
    build n (g.push edges)

structure Search where
  index : Array Nat
  low : Array Nat
  active : Array Bool
  stack : List Nat
  clock : Nat
  components : Nat
  hash : UInt64
  deriving Inhabited

partial def finish (root : Nat) (s : Search) : Search :=
  match s.stack with
  | [] => s
  | v::vs =>
    let h := s.hash*131 + UInt64.ofNat (v + 65537*s.components)
    let t := { s with active := s.active.set! v false, stack := vs, hash := h }
    if v = root then { t with components := t.components+1 } else finish root t

def lower (s : Search) (u k : Nat) : Search :=
  if k < s.low[u]! then {s with low := s.low.set! u k} else s

mutual
  partial def visit (g : Array (Array Nat)) (s : Search) (u : Nat) : Search :=
    let d := s.clock+1
    let t := edges g u 0 ⟨s.index.set! u d, s.low.set! u d, s.active.set! u true,
      u::s.stack, d, s.components, s.hash⟩
    if t.low[u]! = d then finish u t else t

  partial def edges (g : Array (Array Nat)) (u i : Nat) (s : Search) : Search :=
    if i = g[u]!.size then s else
      let v := g[u]![i]!
      let next := if s.index[v]! = 0 then
          let t := visit g s v
          lower t u t.low[v]!
        else if s.active[v]! then lower s u s.index[v]! else s
      edges g u (i+1) next
end

partial def walk (g : Array (Array Nat)) (u : Nat) (s : Search) : UInt64 :=
  if u = g.size then s.hash + UInt64.ofNat s.components else
    walk g (u+1) (if s.index[u]! = 0 then visit g s u else s)

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  walk (build n (Array.mkEmpty n)) 0
    ⟨Array.replicate n 0, Array.replicate n 0, Array.replicate n false, [],0,0,0⟩
