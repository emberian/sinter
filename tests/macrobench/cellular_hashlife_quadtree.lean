-- SPDX-License-Identifier: AGPL-3.0-only
-- Hash-consed Conway Life. A node at level k returns the central
-- square of side 2^(k-1) after one generation. Nine overlapping
-- subproblems suffice. Canonical nodes share both cells and answers.
inductive Quad where
  | cell (bit : Nat)
  | box (id : Nat) (nw ne sw se : Quad)
  deriving Inhabited

def ident : Quad → Nat
  | .cell b => b
  | .box i .. => i

def child (q : Quad) (i : Nat) : Quad :=
  match q with
  | .cell _ => q
  | .box _ a b c d => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

structure Pool where
  chains : Array (List Quad)
  memo : Array (Option Quad)
  deriving Inhabited

partial def findNode (a b c d : Nat) : List Quad → Option Quad
  | [] => none
  | q::qs =>
    if ident (child q 0) == a && ident (child q 1) == b &&
        ident (child q 2) == c && ident (child q 3) == d then some q
    else findNode a b c d qs

def joinQ (a b c d : Quad) (p : Pool) : Quad × Pool :=
  let h := (((ident a*131 + ident b)*131 + ident c)*131 + ident d) % p.chains.size
  let chain := p.chains[h]!
  match findNode (ident a) (ident b) (ident c) (ident d) chain with
  | some q => (q,p)
  | none =>
    let q := Quad.box p.memo.size a b c d
    (q,⟨p.chains.set! h (q::chain),p.memo.push none⟩)

def middle (a b c d : Quad) (p : Pool) :=
  joinQ (child a 3) (child b 2) (child c 1) (child d 0) p

def at4 (q : Quad) (x y : Nat) :=
  ident (child (child q (x/2 + y/2*2)) (x%2 + y%2*2))

def evolve (q : Quad) (x y : Nat) : Quad :=
  let row := fun j => at4 q x j + at4 q (x+1) j + at4 q (x+2) j
  let here := at4 q (x+1) (y+1)
  let count := row y + row (y+1) + row (y+2) - here
  .cell (if count = 3 then 1 else if count = 2 then here else 0)

partial def life (q : Quad) (level : Nat) (p : Pool) : Quad × Pool :=
  match p.memo[ident q]! with
  | some r => (r,p)
  | none =>
    let (r,p) := advanceQ q level p
    (r,{ p with memo := p.memo.set! (ident q) (some r) })
where
  advanceQ (t : Quad) (k : Nat) (s : Pool) : Quad × Pool :=
    if k = 2 then joinQ (evolve t 0 0) (evolve t 1 0) (evolve t 0 1) (evolve t 1 1) s
    else
      let a := child t 0
      let b := child t 1
      let c := child t 2
      let d := child t 3
      let (top,s) := joinQ (child a 1) (child b 0) (child a 3) (child b 2) s
      let (bot,s) := joinQ (child c 1) (child d 0) (child c 3) (child d 2) s
      let (l,s) := joinQ (child a 2) (child a 3) (child c 0) (child c 1) s
      let (r,s) := joinQ (child b 2) (child b 3) (child d 0) (child d 1) s
      let (m,s) := middle a b c d s
      let (aa,s) := life a (k-1) s
      let (ab,s) := life top (k-1) s
      let (ac,s) := life b (k-1) s
      let (ba,s) := life l (k-1) s
      let (bb,s) := life m (k-1) s
      let (bc,s) := life r (k-1) s
      let (ca,s) := life c (k-1) s
      let (cb,s) := life bot (k-1) s
      let (cc,s) := life d (k-1) s
      let (u,s) := middle aa ab ba bb s
      let (v,s) := middle ab ac bb bc s
      let (w,s) := middle ba bb ca cb s
      let (z,s) := middle bb bc cb cc s
      joinQ u v w z s

partial def seedQ (k seed : Nat) (p : Pool) : Quad × Pool :=
  if k = 0 then (.cell (if (seed / 65536) % 3 = 0 then 1 else 0),p)
  else
    let f := fun x => (x*48271 + x/73) % 2147483647
    let (a,p) := seedQ (k-1) (f seed) p
    let (b,p) := seedQ (k-1) (f (seed+1)) p
    let (c,p) := seedQ (k-1) (f (seed+2)) p
    let (d,p) := seedQ (k-1) (f (seed+3)) p
    joinQ a b c d p

partial def population : Quad → Nat
  | .cell b => b
  | .box _ a b c d => population a + population b + population c + population d

-- The four copies implement periodic boundaries with a half-period shift.
partial def generations (q : Quad) (p : Pool) (n : Nat) : Nat :=
  if n = 0 then population q * 1000000 + p.memo.size else
    let (big,p) := joinQ q q q q p
    let (next,p) := life big 8 p
    generations next p (n-1)

@[export macro_entry] def bench (n : Nat) : Nat :=
  let pool : Pool := ⟨Array.replicate 8192 [], #[none,none]⟩
  let (q,p) := seedQ 7 173 pool
  generations q p n
