-- SPDX-License-Identifier: AGPL-3.0-only
-- Algorithm W with de Bruijn variables. The persistent vector stores
-- union-find parent links and bindings to structured types.
inductive Term where
  | var (i : Nat)
  | lam (e : Term)
  | app (f x : Term)
  | pair (x y : Term)
  | bind (value body : Term)
  deriving Inhabited

inductive Ty where
  | var (i : Nat)
  | arr (s t : Ty)
  | prod (s t : Ty)
  deriving Inhabited

abbrev Store := Array Ty
abbrev Scheme := List Nat × Ty

def fresh (s : Store) : Ty × Store :=
  let x := Ty.var s.size
  (x,s.push x)

partial def prune (s : Store) (t : Ty) : Ty × Store :=
  match t with
  | .var i =>
    let u := s[i]!
    match u with
    | .var j =>
      if i = j then (u,s) else
        let (v,s') := prune s u
        (v,s'.set! i v)
    | _ => (u,s)
  | _ => (t,s)

partial def occurs (i : Nat) (s : Store) (t : Ty) : Bool :=
  match (prune s t).1 with
  | .var j => i == j
  | .arr a b | .prod a b => occurs i s a || occurs i s b

partial def unify (s : Store) (x y : Ty) : Option Store :=
  let (a,s) := prune s x
  let (b,s) := prune s y
  match a,b with
  | .var i,.var j => some (s.set! i (.var j))
  | .var i,t | t,.var i => if occurs i s t then none else some (s.set! i t)
  | .arr l r,.arr u v | .prod l r,.prod u v =>
    match unify s l u with
    | none => none
    | some s => unify s r v
  | _,_ => none

partial def memberN (i : Nat) : List Nat → Bool
  | [] => false
  | j::js => i == j || memberN i js

partial def free (s : Store) (t : Ty) (bound acc : List Nat) : List Nat :=
  match (prune s t).1 with
  | .var i => if memberN i bound || memberN i acc then acc else i::acc
  | .arr a b | .prod a b => free s b bound (free s a bound acc)

partial def contextVars (s : Store) (acc : List Nat) : List Scheme → List Nat
  | [] => acc
  | (q,t)::rest => contextVars s (free s t q acc) rest

partial def renameTy (s : Store) (ren : List (Nat × Ty)) (t : Ty) : Ty :=
  match (prune s t).1 with
  | .var i => lookup i ren
  | .arr a b => .arr (renameTy s ren a) (renameTy s ren b)
  | .prod a b => .prod (renameTy s ren a) (renameTy s ren b)
where
  lookup (i : Nat) : List (Nat × Ty) → Ty
    | [] => .var i
    | (j,v)::rest => if i = j then v else lookup i rest

partial def instantiate (s : Store) (ren : List (Nat × Ty)) (t : Ty) :
    List Nat → Ty × Store
  | [] => (renameTy s ren t,s)
  | i::is =>
    let (v,s) := fresh s
    instantiate s ((i,v)::ren) t is

partial def resolve (s : Store) (i : Nat) : List Scheme → Option (Ty × Store)
  | [] => none
  | (q,t)::rest => if i = 0 then some (instantiate s [] t q) else resolve s (i-1) rest

partial def inferW (env : List Scheme) (s : Store) (e : Term) : Option (Ty × Store) := do
  match e with
  | .var i => resolve s i env
  | .lam body =>
    let (x,s) := fresh s
    let (y,s) ← inferW (([],x)::env) s body
    return (.arr x y,s)
  | .app f x =>
    let (a,s) ← inferW env s f
    let (b,s) ← inferW env s x
    let (c,s) := fresh s
    let s ← unify s a (.arr b c)
    return (c,s)
  | .pair x y =>
    let (a,s) ← inferW env s x
    let (b,s) ← inferW env s y
    return (.prod a b,s)
  | .bind v body =>
    let (a,s) ← inferW env s v
    let q := free s a (contextVars s [] env) []
    inferW ((q,a)::env) s body

-- Each let doubles the result tree. Independent instantiation matters:
-- the final calls use the same function at two distinct argument types.
partial def tower (n : Nat) : Term :=
  let idTerm := Term.lam (.var 0)
  if n = 0 then
    .pair (.app (.var 0) idTerm) (.app (.var 0) (.pair idTerm idTerm))
  else
    let call := Term.app (.var 1) (.var 0)
    .bind (.lam (.pair call call)) (tower (n-1))

partial def sizeTy (s : Store) (t : Ty) : Nat :=
  match (prune s t).1 with
  | .var _ => 1
  | .arr a b => 2 + sizeTy s a + sizeTy s b
  | .prod a b => 3 + sizeTy s a + sizeTy s b

@[export macro_entry] def bench (n : Nat) : Nat :=
  match inferW [] #[] (.lam (.app (.var 0) (.var 0))) with
  | some _ => 0
  | none =>
    match inferW [] #[] (.bind (.lam (.var 0)) (tower n)) with
    | none => 0
    | some (t,s) => sizeTy s t
