-- SPDX-License-Identifier: AGPL-3.0-only
-- Knuth–Bendix completion for a monoid with two involutive generators.
-- The binary product has higher precedence than every constant.
inductive Term where
  | var (i : Nat)
  | sym (k : Nat)
  | mul (l r : Term)
  deriving Inhabited

inductive Bindings where
  | failed
  | id
  | bind (i : Nat) (v : Term) (tail : Bindings)
  deriving Inhabited

inductive Rules where
  | nil
  | add (lhs rhs : Term) (tail : Rules)
  | error
  deriving Inhabited

partial def same (a b : Term) : Bool :=
  match a,b with
  | .var i,.var j | .sym i,.sym j => decide (i = j)
  | .mul x y,.mul u v => if same x u then same y v else false
  | _,_ => false

partial def occurs (i : Nat) (a : Term) : Bool :=
  match a with
  | .var j => decide (i = j)
  | .sym _ => false
  | .mul l r => if occurs i l then true else occurs i r

partial def findVar (s : Bindings) (i : Nat) : Term :=
  match s with
  | .bind j v t => if i = j then v else findVar t i
  | _ => .var i

partial def substTerm (s : Bindings) (a : Term) : Term :=
  match a with
  | .var i => findVar s i
  | .sym _ => a
  | .mul l r => .mul (substTerm s l) (substTerm s r)

-- Compose the singleton binding through older images, keeping the MGU idempotent.
partial def compose (s : Bindings) (i : Nat) (v : Term) : Bindings :=
  match s with
  | .failed => .failed
  | .id => .bind i v .id
  | .bind j w t => .bind j (substTerm (.bind i v .id) w) (compose t i v)

partial def unify (a b : Term) (s : Bindings) : Bindings :=
  match s with
  | .failed => .failed
  | _ =>
    let x := substTerm s a
    let y := substTerm s b
    if same x y then s else
      match x,y with
      | .var i,t | t,.var i => if occurs i t then .failed else compose s i t
      | .mul l r,.mul u v => unify r v (unify l u s)
      | _,_ => .failed

partial def matchVar (s : Bindings) (i : Nat) (v : Term) : Bindings :=
  match s with
  | .failed => .failed
  | .id => .bind i v .id
  | .bind j w t =>
    if i = j then if same w v then s else .failed
    else
      match matchVar t i v with
      | .failed => .failed
      | next => .bind j w next

partial def matchTerm (a b : Term) (s : Bindings) : Bindings :=
  match a,b with
  | .var i,v => matchVar s i v
  | .sym i,.sym j => if i = j then s else .failed
  | .mul x y,.mul u v => matchTerm y v (matchTerm x u s)
  | _,_ => .failed

partial def rootStep (a : Term) (rs : Rules) : Term :=
  match rs with
  | .add l r t =>
    match matchTerm l a .id with
    | .failed => rootStep a t
    | s => substTerm s r
  | _ => a

partial def normal (a : Term) (rs : Rules) : Term :=
  let b := match a with
    | .mul l r => Term.mul (normal l rs) (normal r rs)
    | _ => a
  let c := rootStep b rs
  if same b c then b else normal c rs

-- Strict lexicographic path ordering with the subterm property.
partial def greater (a b : Term) : Bool :=
  if same a b then false else
  match a,b with
  | _,.var i => occurs i a
  | .var _,_ => false
  | .sym i,.sym j => decide (j < i)
  | .sym _,.mul .. => false
  | .mul ..,.sym _ => true
  | .mul l r,.mul x y =>
    if same l b then true else if same r b then true else
    if greater l b then true else if greater r b then true else
    if greater a x then
      if greater a y then if same l x then greater r y else greater l x
      else false
    else false

partial def renameVars (a : Term) (side : Nat) : Term :=
  match a with
  | .var i => .var (2*i+side)
  | .sym _ => a
  | .mul x y => .mul (renameVars x side) (renameVars y side)

inductive Context where
  | hole
  | left (up : Context) (r : Term)
  | right (l : Term) (up : Context)
  deriving Inhabited

partial def plug (ctx : Context) (a : Term) : Term :=
  match ctx with
  | .hole => a
  | .left up r => plug up (.mul a r)
  | .right l up => plug up (.mul l a)

partial def overlaps (a rhs l r : Term) (ctx : Context) (pairs : Rules) : Rules :=
  match a with
  | .var _ => pairs
  | _ =>
    let more := match unify a l .id with
      | .failed => pairs
      | s => Rules.add (substTerm s rhs) (substTerm s (plug ctx r)) pairs
    match a with
    | .mul x y =>
      let left := overlaps x rhs l r (.left ctx y) more
      overlaps y rhs l r (.right x ctx) left
    | _ => more

partial def rowPairs (a b : Term) (rs acc : Rules) : Rules :=
  match rs with
  | .add l r t =>
    let more := overlaps a b (renameVars l 1) (renameVars r 1) .hole acc
    rowPairs a b t more
  | _ => acc

partial def critical (rs all acc : Rules) : Rules :=
  match rs with
  | .add l r t =>
    let more := rowPairs (renameVars l 0) (renameVars r 0) all acc
    critical t all more
  | _ => acc

partial def orient (pairs rs : Rules) (changed : Bool) (fuel : Nat) : Rules :=
  match pairs with
  | .error => .error
  | .nil =>
    if changed then
      if fuel = 0 then .error else orient (critical rs rs .nil) rs false (fuel-1)
    else rs
  | .add l r t =>
    let a := normal l rs
    let b := normal r rs
    if same a b then orient t rs changed fuel
    else if greater a b then orient t (.add a b rs) true fuel
    else if greater b a then orient t (.add b a rs) true fuel
    else .error

partial def count (rs : Rules) : Nat :=
  match rs with
  | .nil => 0
  | .error => 10000
  | .add _ _ t => count t + 1

def complete (n : Nat) : Nat :=
  let x := Term.var 0
  let y := Term.var 1
  let z := Term.var 2
  let a := Term.sym n
  let b := Term.sym (n+1)
  let e := Term.sym 0
  let eqs := Rules.add (.mul (.mul x y) z) (.mul x (.mul y z))
    (.add (.mul e x) x (.add (.mul x e) x (.add (.mul a a) e (.add (.mul b b) e .nil))))
  let rs := orient eqs .nil false 12
  let test := normal (.mul a (.mul (.mul a b) (.mul b a))) rs
  if same test a then count rs else 0

partial def batch (n acc : Nat) : Nat :=
  if n = 0 then acc else batch (n-1) (acc + n * complete n)

@[export macro_entry] def bench (n : Nat) : Nat := batch n 0
