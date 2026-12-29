-- SPDX-License-Identifier: AGPL-3.0-only
-- Children are canonical class IDs. Local rewrites merge an expression
-- with an existing class before the hash-cons table sees it.
inductive Node where
  | lit (x : Nat)
  | arg (i : Nat)
  | add (x y : Nat)
  | mul (x y : Nat)
  | sub (x y : Nat)
  | neg (x : Nat)
  | shl (x k : Nat)
  deriving Inhabited

structure Pool where
  nodes : Array Node
  buckets : Array (List Nat)

def key (t : Node) : Nat :=
  match t with
  | .lit x => 7*x
  | .arg i => 7*i+1
  | .add x y => 7*(131*x+y)+2
  | .mul x y => 7*(131*x+y)+3
  | .sub x y => 7*(131*x+y)+4
  | .neg x => 7*x+5
  | .shl x y => 7*(131*x+y)+6

def equal (a b : Node) : Bool :=
  match a,b with
  | .lit x,.lit y | .arg x,.arg y | .neg x,.neg y => x == y
  | .add x y,.add u v | .mul x y,.mul u v | .sub x y,.sub u v | .shl x y,.shl u v =>
    x == u && y == v
  | _,_ => false

partial def lookup (a : Array Node) (t : Node) (ids : List Nat) : Option Nat :=
  match ids with
  | [] => none
  | i::rest => if equal a[i]! t then some i else lookup a t rest

def intern (p : Pool) (t : Node) : Pool × Nat :=
  let k := key t % p.buckets.size
  let bucket := p.buckets[k]!
  match lookup p.nodes t bucket with
  | some i => (p,i)
  | none =>
    let i := p.nodes.size
    (⟨p.nodes.push t,p.buckets.set! k (i::bucket)⟩,i)

-- IDs 0 and 1 are the constants zero and one.
def simplify (p : Pool) (t : Node) : Pool × Nat :=
  match t with
  | .add x y =>
    if x = 0 then (p,y) else if y = 0 then (p,x) else
    if x = y then intern p (.shl x 1) else intern p (if x < y then t else .add y x)
  | .mul x y =>
    if x = 0 || y = 0 then (p,0) else if x = 1 then (p,y) else
    if y = 1 then (p,x) else intern p (if x < y then t else .mul y x)
  | .sub x y => if x = y then (p,0) else if y = 0 then (p,x) else intern p t
  | .neg x => match p.nodes[x]! with | .neg y => (p,y) | _ => intern p t
  | _ => intern p t

partial def optimize (p : Pool) (i : Nat) (h : UInt64) : UInt64 :=
  if i = 0 then h + UInt64.ofNat p.nodes.size else
    let (p,x) := intern p (.arg (i%257))
    let (p,y) := intern p (.arg (i%37))
    let (p,a) := simplify p (.add x y)
    let (p,b) := simplify p (.add y x)
    let (p,c) := simplify p (.sub a b)
    let (p,d) := simplify p (.mul a (i%3))
    let (p,e) := simplify p (.add d c)
    let (p,f) := simplify p (.neg e)
    let (p,g) := simplify p (.neg f)
    let (p,r) := simplify p (.add g g)
    optimize p (i-1) (h*131 + UInt64.ofNat r)

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let (p,_) := intern ⟨Array.empty,Array.replicate 16381 []⟩ (.lit 0)
  let (p,_) := intern p (.lit 1)
  optimize p n 1
