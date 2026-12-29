-- SPDX-License-Identifier: AGPL-3.0-only
-- Lean 4 compile_bench/liasolver.lean by Marc Huisinga (Apache-2.0).
-- Solve the original sparse integer system. Use modular unit pivots to
-- bound intermediate Ints, then check the assignment over the integers.
-- A failed reconstruction is an error, never an unsatisfiability proof.
@[export macro_input] def newInput (n : Nat) : Array Nat := Array.mkEmpty n
@[export macro_push] def appendInput (a : Array Nat) (x : Nat) := a.push x

def decode (v : Nat) : Int :=
  if v % 2 = 0 then Int.ofNat (v/2) else Int.negSucc (v/2)

inductive Rows where
  | nil
  | cons (row : Array Int) (rest : Rows)
  deriving Inhabited

partial def parseRow (xs : Array Nat) (i stop : Nat) (row : Array Int) : Array Int :=
  if i = stop then row.set! 0 (decode xs[i]!)
  else parseRow xs (i+2) stop (row.set! (xs[i+1]! / 2) (decode xs[i]!))

partial def parseSystem (xs : Array Nat) (i n : Nat) : Rows :=
  if xs.size ≤ i then .nil else
    -- The term count includes the constant on the right.
    let stop := i + xs[i]! - 1
    let a := parseRow xs (i+1) stop (Array.replicate (n+1) 0)
    .cons a (parseSystem xs (stop+2) n)

def residue (x : Int) : Int := x % 1000003

partial def power (x : Int) (n : Nat) (r : Int) : Int :=
  if n = 0 then r else
    power (residue (x*x)) (n/2) (if n % 2 = 1 then residue (r*x) else r)

partial def subtractRow (a b : Array Int) (f : Int) (i : Nat) : Array Int :=
  if i = a.size then a else
    subtractRow (a.set! i (residue (a[i]! - f*b[i]!))) b f (i+1)

partial def eliminate (p : Array Int) (inv : Int) (col : Nat) (rows : Rows) : Rows :=
  match rows with
  | .nil => .nil
  | .cons a t =>
    let f := residue (a[col]! * inv)
    let b := if f = 0 then a else subtractRow a p f 0
    .cons b (eliminate p inv col t)

partial def dot (a x : Array Int) (i : Nat) (acc : Int) : Int :=
  if i = a.size then acc else dot a x (i+1) (acc + a[i]! * x[i]!)

partial def prependRows (left right : Rows) : Rows :=
  match left with
  | .nil => right
  | .cons a t => prependRows t (.cons a right)

partial def solve (col : Nat) (pending skipped : Rows) (x : Array Int) : Array Int :=
  match pending with
  | .nil => x
  | .cons p rest =>
    let pivot := residue p[col]!
    if pivot = 0 then solve col rest (.cons p skipped) x else
      let inv := power pivot 1000001 1
      let rows := eliminate p inv col (prependRows skipped rest)
      let tail := solve (col+1) rows .nil x
      let v := residue ((p[0]! - dot p tail (col+1) 0)*inv)
      tail.set! col (if v < 500002 then v else v-1000003)

partial def checkRows (rows : Rows) (x : Array Int) : Bool :=
  match rows with
  | .nil => true
  | .cons p t => if dot p x 1 0 = p[0]! then checkRows t x else false

partial def digest (x : Array Int) (i h : Nat) : Nat :=
  if i = x.size then h else digest x (i+1) ((31*h + (x[i]! + 1000003).natAbs) % 1000000007)

-- Integer Fourier–Motzkin on sparse difference constraints x[i]-x[j] ≤ w.
-- The unit coefficients make projection exact. A row keeps just the
-- strongest bound at each index. Missing edges have infinite weight.
inductive Bounds where
  | nil
  | edge (i j : Nat) (w : Int) (rest : Bounds)
  deriving Inhabited

partial def tighten (i j : Nat) (w : Int) (g : Bounds) : Bounds :=
  match g with
  | .nil => .edge i j w .nil
  | .edge a b v t =>
    if i = a then
      if j = b then .edge a b (if w < v then w else v) t
      else .edge a b v (tighten i j w t)
    else .edge a b v (tighten i j w t)

inductive Partition where
  | split (incoming outgoing other : Bounds)
  deriving Inhabited

partial def separate (k : Nat) (g l r rest : Bounds) : Partition :=
  match g with
  | .nil => .split l r rest
  | .edge i j w t =>
    if i = j then separate k t l r (.edge i j w rest)
    else if j = k then separate k t (.edge i j w l) r rest
    else if i = k then separate k t l (.edge i j w r) rest
    else separate k t l r (.edge i j w rest)

partial def crossRow (i : Nat) (u : Int) (r acc : Bounds) : Bounds :=
  match r with
  | .nil => acc
  | .edge _ j v t => crossRow i u t (tighten i j (u+v) acc)

partial def crossAll (l r acc : Bounds) : Bounds :=
  match l with
  | .nil => acc
  | .edge i _ u t => crossAll t r (crossRow i u r acc)

def project (k : Nat) (g : Bounds) : Bounds :=
  match separate k g .nil .nil .nil with
  | .split l r rest => crossAll l r rest

partial def feasible (g : Bounds) : Bool :=
  match g with
  | .nil => true
  | .edge i j w t =>
    if i = j then if w < 0 then false else feasible t else false

-- Specialize the State monad to the sparse constraint store. Count the
-- eliminated variables and keep the projected bounds for the final check.
abbrev Solver (α : Type) := Bounds → α × Bounds

def bindBounds (action : Solver α) (next : α → Solver β) (g : Bounds) : β × Bounds :=
  let (v,g') := action g
  next v g'

def pivotStep (k : Nat) (g : Bounds) : Nat × Bounds :=
  (k-1, project k g)

partial def reduceAll (n : Nat) (g : Bounds) : Nat × Bounds :=
  if n = 0 then (0,g) else
    bindBounds (pivotStep n) (fun k state =>
      let (count, final) := reduceAll k state
      (count+1,final)) g

partial def constraints (n : Nat) (x : Array Int) (g : Bounds) : Bounds :=
  if n = 0 then g else
    let d := x[n]! - x[n-1]!
    constraints (n-1) x (.edge n (n-1) (d+1) (.edge (n-1) n (-d) g))

@[export macro_entry] def bench (n : Nat) (xs : Array Nat) : Nat :=
  let dim := xs[1]! / 2
  let rows := parseSystem xs 2 dim
  let x := solve 1 rows .nil (Array.replicate (dim+1) 0)
  if checkRows rows x then
    let g := constraints n x .nil
    let (steps,sat) := reduceAll n (.edge 0 n (-x[n]!) g)
    let (_,unsat) := reduceAll n (.edge n 0 (x[n]!-1) g)
    if feasible sat then
      if feasible unsat then 0 else digest x 1 steps
    else 0
  else 0
