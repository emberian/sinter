-- SPDX-License-Identifier: AGPL-3.0-only
-- Bidirectional typing of de Bruijn terms. Lambdas check against arrows,
-- annotations return to synthesis mode.
inductive Ty where
  | nat
  | arrow (a b : Ty)
  | prod (a b : Ty)
  deriving Inhabited

inductive Term where
  | var (i : Nat)
  | lit (n : Nat)
  | lam (body : Term)
  | app (f x : Term)
  | pair (a b : Term)
  | fst (p : Term)
  | ann (t : Term) (ty : Ty)
  deriving Inhabited

partial def same (a b : Ty) : Bool :=
  match a,b with
  | .nat,.nat => true
  | .arrow x y,.arrow u v | .prod x y,.prod u v => same x u && same y v
  | _,_ => false

mutual
  partial def synth (ctx : Array Ty) (e : Term) : Option Ty :=
    match e with
    | .var i => if i < ctx.size then some ctx[ctx.size-1-i]! else none
    | .lit _ => some .nat
    | .lam _ => none
    | .app f x => match synth ctx f with
      | some (.arrow a b) => if check ctx x a then some b else none
      | _ => none
    | .pair x y => match synth ctx x, synth ctx y with
      | some a,some b => some (.prod a b)
      | _,_ => none
    | .fst p => match synth ctx p with
      | some (.prod a _) => some a
      | _ => none
    | .ann t ty => if check ctx t ty then some ty else none

  partial def check (ctx : Array Ty) (t : Term) (ty : Ty) : Bool :=
    match t,ty with
    | .lam b,.arrow x y => check (ctx.push x) b y
    | .pair a b,.prod x y => check ctx a x && check ctx b y
    | _,_ => match synth ctx t with | some a => same a ty | none => false
end

-- Split module
-- Normalize by evaluation. Neutral variables are absolute levels until readback.
inductive Value where
  | free (level : Nat)
  | num (n : Nat)
  | closure (body : Term) (env : Array Value)
  | call (f x : Value)
  | pair (a b : Value)
  | fst (p : Value)
  deriving Inhabited

partial def eval (env : Array Value) (t : Term) : Value :=
  match t with
  | .var i => env[env.size-1-i]!
  | .lit n => .num n
  | .lam b => .closure b env
  | .ann e _ => eval env e
  | .app f x =>
    let a := eval env x
    match eval env f with
    | .closure b ctx => eval (ctx.push a) b
    | v => .call v a
  | .pair x y => .pair (eval env x) (eval env y)
  | .fst p => match eval env p with | .pair x _ => x | v => .fst v

partial def quoteVal (level : Nat) (v : Value) : Term :=
  match v with
  | .free i => .var (level-1-i)
  | .num n => .lit n
  | .closure b env => .lam (quoteVal (level+1) (eval (env.push (.free level)) b))
  | .call f x => .app (quoteVal level f) (quoteVal level x)
  | .pair a b => .pair (quoteVal level a) (quoteVal level b)
  | .fst p => .fst (quoteVal level p)

partial def trials (i : Nat) (h : UInt64) : UInt64 :=
  if i = 0 then h else
    let idNat := Term.ann (.lam (.var 0)) (.arrow .nat .nat)
    let inner := Term.fst (.pair (.app idNat (.lit i)) (.lit 0))
    let t := Term.lam (.pair inner (.app idNat (.var 0)))
    let ty := Ty.arrow .nat (.prod .nat .nat)
    if check Array.empty t ty then
      match quoteVal 0 (eval Array.empty t) with
      | .lam (.pair (.lit n) (.var 0)) => trials (i-1) (h*131+UInt64.ofNat n)
      | _ => 0
    else 0

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  if check Array.empty (.app (.lit n) (.lit 0)) .nat then 0 else trials n 1
