-- SPDX-License-Identifier: AGPL-3.0-only
-- A small predicative calculus with de Bruijn indices and Nat equality.
-- The List fragment is specialized to lists of naturals.
inductive Tm where
  | sort (u : Nat)
  | var (i : Nat)
  | global (i : Nat)
  | pi (a b : Tm)
  | sigma (a b : Tm)
  | lam (a body : Tm)
  | app (f x : Tm)
  | letE (v body : Tm)
  | pair (ty x y : Tm)
  | fst (p : Tm)
  | snd (p : Tm)
  | nat | zero | succ (k : Tm)
  | list | nil | cons (x xs : Tm)
  | eq (x y : Tm) | refl (x : Tm)
  | natElim (m z step k : Tm)
  | listElim (m z step xs : Tm)
  deriving BEq, Inhabited

inductive Val where
  | sort (u : Nat)
  | free (level : Nat)
  | pi (a : Val) (body : Tm) (env : Array Val)
  | sigma (a : Val) (body : Tm) (env : Array Val)
  | lam (a : Val) (body : Tm) (env : Array Val)
  | pair (ty x y : Val)
  | nat | zero | succ (k : Val)
  | list | nil | cons (x xs : Val)
  | eq (x y : Val) | refl (x : Val)
  | app (f x : Val) | fst (p : Val) | snd (p : Val)
  | natElim (m z step k : Val)
  | listElim (m z step xs : Val)
  deriving Inhabited

abbrev Env := Array Val

namespace Val

def first : Val → Val
  | .pair _ x _ => x
  | p => .fst p

def second : Val → Val
  | .pair _ _ y => y
  | p => .snd p

end Val

mutual
  partial def eval (g e : Env) : Tm → Val
    | .sort u => .sort u
    | .var i => e[e.size-1-i]!
    | .global i => g[i]!
    | .pi a b => .pi (eval g e a) b e
    | .sigma a b => .sigma (eval g e a) b e
    | .lam a b => .lam (eval g e a) b e
    | .app f x => applyVal g (eval g e f) (eval g e x)
    | .letE v b => eval g (e.push (eval g e v)) b
    | .pair ty x y => .pair (eval g e ty) (eval g e x) (eval g e y)
    | .fst p => (eval g e p).first
    | .snd p => (eval g e p).second
    | .nat => .nat
    | .zero => .zero
    | .succ k => .succ (eval g e k)
    | .list => .list
    | .nil => .nil
    | .cons x xs => .cons (eval g e x) (eval g e xs)
    | .eq x y => .eq (eval g e x) (eval g e y)
    | .refl x => .refl (eval g e x)
    | .natElim m z s k => recNat g (eval g e m) (eval g e z) (eval g e s) (eval g e k)
    | .listElim m z s xs => recList g (eval g e m) (eval g e z) (eval g e s) (eval g e xs)

  partial def applyVal (g : Env) (f x : Val) : Val :=
    match f with
    | .lam _ b e => eval g (e.push x) b
    | _ => .app f x

  partial def recNat (g : Env) (m z s : Val) : Val → Val
    | .zero => z
    | .succ k => applyVal g (applyVal g s k) (recNat g m z s k)
    | v => .natElim m z s v

  partial def recList (g : Env) (m z s : Val) : Val → Val
    | .nil => z
    | .cons x xs => applyVal g (applyVal g (applyVal g s x) xs) (recList g m z s xs)
    | v => .listElim m z s v
end

-- Readback opens closures with fresh neutral levels. Stuck eliminators
-- keep their motive and branch data, including under binders.
partial def quoteVal (g : Env) (k : Nat) : Val → Tm
  | .free i => .var (k-1-i)
  | .sort u => .sort u
  | .pi a b e => .pi (quoteVal g k a) (quoteVal g (k+1) (eval g (e.push (.free k)) b))
  | .sigma a b e => .sigma (quoteVal g k a) (quoteVal g (k+1) (eval g (e.push (.free k)) b))
  | .lam a b e => .lam (quoteVal g k a) (quoteVal g (k+1) (eval g (e.push (.free k)) b))
  | .app f x => .app (quoteVal g k f) (quoteVal g k x)
  | .pair t x y => .pair (quoteVal g k t) (quoteVal g k x) (quoteVal g k y)
  | .fst p => .fst (quoteVal g k p)
  | .snd p => .snd (quoteVal g k p)
  | .nat => .nat
  | .zero => .zero
  | .succ i => .succ (quoteVal g k i)
  | .list => .list
  | .nil => .nil
  | .cons x xs => .cons (quoteVal g k x) (quoteVal g k xs)
  | .eq x y => .eq (quoteVal g k x) (quoteVal g k y)
  | .refl x => .refl (quoteVal g k x)
  | .natElim m z s i => .natElim (quoteVal g k m) (quoteVal g k z) (quoteVal g k s) (quoteVal g k i)
  | .listElim m z s i => .listElim (quoteVal g k m) (quoteVal g k z) (quoteVal g k s) (quoteVal g k i)

-- Split module
structure Context where
  globals : Env := #[]
  signatures : Env := #[]
  locals : Env := #[]
  types : Env := #[]

namespace Context

def value (c : Context) := eval c.globals c.locals
def readback (c : Context) := quoteVal c.globals c.locals.size

def extend (c : Context) (a : Val) : Context :=
  { c with types := c.types.push a, locals := c.locals.push (.free c.locals.size) }

def defineLocal (c : Context) (a v : Val) : Context :=
  { c with types := c.types.push a, locals := c.locals.push v }

-- Both eliminators have motives into Type 0. The step type is built with
-- semantic neutrals and quoted at the appropriate binder depth.
def stepType (c : Context) (list : Bool) (m : Val) : Val := Id.run do
  let x := Val.free c.locals.size
  let app := applyVal c.globals m
  let d := c.extend .nat
  if list then
    let xs := Val.free d.locals.size
    let f := d.extend .list
    let ih := app xs
    let target := (f.extend ih).readback (app (.cons x xs))
    return c.value (.pi .nat (.pi .list (.pi (f.readback ih) target)))
  let ih := app x
  return c.value (.pi .nat (.pi (d.readback ih) ((d.extend ih).readback (app (.succ x)))))

mutual
  partial def infer (c : Context) (t : Tm) : Option Val := do
    match t with
    | .sort u => return .sort (u+1)
    | .var i =>
      guard (i < c.types.size)
      c.types[c.types.size-1-i]?
    | .global i => c.signatures[i]?
    | .pi a b | .sigma a b =>
      let .sort u ← c.infer a | failure
      let .sort v ← (c.extend (c.value a)).infer b | failure
      return .sort (max u v)
    | .lam a body =>
      let .sort _ ← c.infer a | failure
      let d := c.extend (c.value a)
      let ty ← d.infer body
      return .pi (c.value a) (d.readback ty) c.locals
    | .app f x =>
      let .pi a b e ← c.infer f | failure
      c.check x a
      return eval c.globals (e.push (c.value x)) b
    | .letE v body => (c.defineLocal (← c.infer v) (c.value v)).infer body
    | .pair ty x y =>
      let .sort _ ← c.infer ty | failure
      let .sigma a b e := c.value ty | failure
      c.check x a
      c.check y (eval c.globals (e.push (c.value x)) b)
      return c.value ty
    | .fst p =>
      let .sigma a _ _ ← c.infer p | failure
      return a
    | .snd p =>
      let .sigma _ b e ← c.infer p | failure
      return eval c.globals (e.push (c.value p).first) b
    | .nat | .list => return .sort 0
    | .zero => return .nat
    | .succ k => c.check k .nat *> pure .nat
    | .nil => return .list
    | .cons x xs => c.check x .nat *> c.check xs .list *> pure .list
    | .eq x y => c.check x .nat *> c.check y .nat *> pure (.sort 0)
    | .refl x =>
      c.check x .nat
      return .eq (c.value x) (c.value x)
    | .natElim m z s k => c.elim false m z s k
    | .listElim m z s k => c.elim true m z s k

  partial def check (c : Context) (t : Tm) (ty : Val) : Option Unit := do
    let actual ← c.infer t
    guard (c.readback actual == c.readback ty)

  partial def elim (c : Context) (list : Bool) (m z s i : Tm) : Option Val := do
    let a := if list then Val.list else Val.nat
    c.check m (.pi a (.sort 0) c.locals)
    c.check i a
    let motive := c.value m
    c.check z (applyVal c.globals motive (if list then .nil else .zero))
    c.check s (c.stepType list motive)
    return applyVal c.globals motive (c.value i)
end

def define (c : Context) (v : Tm) : Option Context := do
  guard c.locals.isEmpty
  let a ← c.infer v
  return { c with globals := c.globals.push (c.value v), signatures := c.signatures.push a }

end Context

-- Split module
def lengthFn : Tm :=
  .lam .list (.listElim (.lam .list .nat) .zero
    (.lam .nat (.lam .list (.lam .nat (.succ (.var 0))))) (.var 0))

def reflexive : Tm :=
  .lam .nat (.natElim (.lam .nat (.eq (.var 0) (.var 0))) (.refl .zero)
    (.lam .nat (.lam (.eq (.var 0) (.var 0)) (.refl (.succ (.var 1))))) (.var 0))

def trial (c : Context) (k : Nat) : Option Nat := do
  let mut xs := Tm.nil
  let mut num := Tm.zero
  for _ in [:k] do
    xs := .cons num xs
    num := .succ num
  let sigma := Tm.sigma .nat (.eq (.var 0) (.var 0))
  let pair := Tm.letE (.app (.global 0) xs)
    (.pair sigma (.var 0) (.app (.global 1) (.var 0)))
  c.check (.fst pair) .nat
  c.check (.snd pair) (c.value (.eq num num))
  guard ((c.check (.snd pair) (c.value (.eq num (.succ num)))).isNone)
  let .refl v := c.readback (c.value (.snd pair)) | failure
  guard (v == num)
  return k

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let some c := (Context.define {} lengthFn).bind (·.define reflexive) | return 0
  let some (.sort 1) := c.infer (.pi (.sort 0) (.pi (.var 0) (.var 1))) | return 0
  let mut h : UInt64 := 1
  for i in [:n] do
    let some k := trial c (1 + i%23) | return 0
    h := h*131 + k.toUInt64
  return h
