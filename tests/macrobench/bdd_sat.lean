-- SPDX-License-Identifier: AGPL-3.0-only
-- Ordered, reduced BDDs. Interning and the Apply cache both retain shared
-- children. IDs 0 and 1 denote the two terminals, ordered after all inputs.
inductive Bdd where
  | zero
  | one
  | node (id level : Nat) (lo hi : Bdd)
  deriving Inhabited

inductive Table where
  | empty
  | entry (x : Bdd) (prev : Table)
  deriving Inhabited

inductive Cache where
  | empty
  | entry (op a b : Nat) (result : Bdd) (prev : Cache)
  deriving Inhabited

inductive Store where
  | mk (next : Nat) (nodes : Table) (memo : Cache)
  deriving Inhabited

def ident (b : Bdd) : Nat :=
  match b with
  | .zero => 0
  | .one => 1
  | .node i .. => i

def level (b : Bdd) : Nat :=
  match b with
  | .node _ v .. => v
  | _ => 1000000

def edge (b : Bdd) (v : Nat) (high : Bool) : Bdd :=
  match b with
  | .node _ k l h => if k = v then (if high then h else l) else b
  | _ => b

partial def lookupNode (v l h : Nat) (table : Table) : Bdd :=
  match table with
  | .empty => .zero
  | .entry b prev =>
    if level b = v then
      if ident (edge b v false) = l then
        if ident (edge b v true) = h then b else lookupNode v l h prev
      else lookupNode v l h prev
    else lookupNode v l h prev

def intern (v : Nat) (l h : Bdd) (s : Store) : Bdd × Store :=
  if ident l = ident h then (l,s) else
    match s with
    | .mk n table cache =>
      let old := lookupNode v (ident l) (ident h) table
      if ident old = 0 then
        let b := Bdd.node n v l h
        (b,.mk (n+1) (.entry b table) cache)
      else (old,s)

inductive Hit where
  | miss
  | hit (b : Bdd)
  deriving Inhabited

partial def findMemo (op x y : Nat) (m : Cache) : Hit :=
  match m with
  | .empty => .miss
  | .entry o a b r t =>
    if op = o then
      if x = a then if y = b then .hit r else findMemo op x y t
      else findMemo op x y t
    else findMemo op x y t

def remember (op x y : Nat) (r : Bdd) (s : Store) : Store :=
  match s with
  | .mk n t m => .mk n t (.entry op x y r m)

-- 0 is conjunction and 1 is disjunction.
partial def applyBdd (op : Nat) (a b : Bdd) (s : Store) : Bdd × Store :=
  let x := ident a
  let y := ident b
  if x = y then (a,s)
  else if x < 2 then (if x = op then a else b, s)
  else if y < 2 then (if y = op then b else a, s)
  else
    match s with
    | .mk _ _ m =>
      match findMemo op x y m with
      | .hit r => (r,s)
      | .miss =>
        let v := if level a < level b then level a else level b
        let (l,s1) := applyBdd op (edge a v false) (edge b v false) s
        let (h,s2) := applyBdd op (edge a v true) (edge b v true) s1
        let (r,s3) := intern v l h s2
        (r,remember op x y r s3)

abbrev CNF := List (List Nat)

partial def clauseBdd (c : List Nat) (s : Store) (acc : Bdd) : Bdd × Store :=
  match c with
  | [] => (acc,s)
  | x :: xs =>
    let (lit,s1) := if x % 2 = 1 then intern (x/2) .zero .one s else intern (x/2) .one .zero s
    let (r,s2) := applyBdd 1 acc lit s1
    clauseBdd xs s2 r

partial def buildBdd (cs : CNF) (s : Store) (acc : Bdd) : Bdd × Store :=
  match cs with
  | [] => (acc,s)
  | c :: rest =>
    let (q,s1) := clauseBdd c s .zero
    let (r,s2) := applyBdd 0 acc q s1
    buildBdd rest s2 r

-- 0 means conflict, 1 satisfied, 2+2*x a unit and 3+2*x a branch.
-- Literal 2*i is negative and 2*i+1 positive. Assignment 0 is unknown.
partial def inspectClause (c : List Nat) (a : Array Nat) (choice : Nat) : Nat :=
  match c with
  | [] => choice
  | x :: xs =>
    let v := a[x/2]!
    if v = x%2+1 then 1
    else if v = 0 then
      inspectClause xs a (if choice = 0 then 2+2*x else 3+2*x)
    else inspectClause xs a choice

partial def propagate (cs : CNF) (a : Array Nat) (choice : Nat) : Nat :=
  match cs with
  | [] => choice
  | c :: rest =>
    let q := inspectClause c a 0
    if q = 1 then propagate rest a choice
    else if q%2 = 0 then q
    else propagate rest a (if choice = 1 then q else choice)

partial def dpll (cs : CNF) (a : Array Nat) : Bool :=
  let q := propagate cs a 1
  if q < 2 then decide (q = 1) else
    let x := (q-2)/2
    if dpll cs (a.set! (x/2) (x%2+1)) then true
    else if q%2 = 0 then false else dpll cs (a.set! (x/2) (2-x%2))

partial def pigeon (base n : Nat) (c : List Nat) : List Nat :=
  if n = 0 then c else pigeon base (n-1) ((2*(base+n)-1) :: c)

partial def exclusions (n i j h : Nat) (acc : CNF) : CNF :=
  if i = 0 then acc
  else if j = 0 then exclusions n (i-1) (i-1) n acc
  else if h = 0 then exclusions n i (j-1) n acc
  else exclusions n i j (h-1) ([2*(i*n+h-1),2*((j-1)*n+h-1)] :: acc)

partial def pigeons (n i : Nat) (acc : CNF) : CNF :=
  if i = 0 then acc else pigeons n (i-1) (pigeon ((i-1)*n) n [] :: acc)

def rng (n : Nat) := (n*48271) % 2147483647

-- Plant an all-true model and use three distinct variables per clause.
partial def random3 (n k seed : Nat) (acc : CNF) : CNF :=
  if k = 0 then acc else
    let a := rng seed
    let b := rng a
    let c := rng b
    let i := a % n
    let j := b % n
    let l := c % n
    if i = j then random3 n k c acc else
    if i = l then random3 n k c acc else
    if j = l then random3 n k c acc else
      let p := (a/n)%2
      let q := (b/n)%2
      let r := if p+q = 0 then 1 else (c/n)%2
      random3 n (k-1) c ([2*i+p,2*j+q,2*l+r] :: acc)

@[export macro_entry] def bench (n : Nat) : Nat :=
  let vars := n+7
  let cs := random3 vars (vars*4+3) (733*n+19) []
  let (root,s) := buildBdd cs (.mk 2 .empty .empty) .one
  let php := pigeons n (n+1) (exclusions n n n n [])
  if ident root = 0 then 0 else
    if dpll cs (Array.replicate vars 0) then
      if dpll php (Array.replicate (n*(n+1)) 0) then 0 else
        match s with
        | .mk next _ _ => 1000000 * next + ident root
    else 0
