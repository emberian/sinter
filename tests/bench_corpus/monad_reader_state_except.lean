-- SPDX-License-Identifier: AGPL-3.0-only
structure Env where
  scale : Nat
  limit : Nat

structure Store where
  acc : Nat
  reads : Nat
  writes : Nat
  deriving Inhabited

inductive Err where
  | overflow (value : Nat)
  | forbidden (value : Nat)
  deriving Inhabited

inductive Expr where
  | lit (x : Nat)
  | load
  | add (a b : Expr)
  | scaled (e : Expr)
  | save (e : Expr)
  | checked (e : Expr)

abbrev Eval := ReaderT Env (ExceptT Err (StateM Store))

partial def eval : Expr → Eval Nat
  | .lit x => pure x
  | .load => do
    modify fun s => {s with reads := s.reads+1}
    return (← get).acc
  | .add a b => do return (← eval a) + (← eval b)
  | .scaled e => do return (← read).scale * (← eval e)
  | .save e => do
    let x ← eval e
    modify fun s => {s with acc := x%65521, writes := s.writes+1}
    return x
  | .checked e => do
    let x ← eval e
    if (← read).limit < x then throw (.overflow x)
    if x%17 = 0 then throw (.forbidden x)
    return x

-- ExceptT over StateM preserves writes made before an exception.
partial def runBatch (i : Nat) (s : Store) (h : UInt64) : UInt64 :=
  if i = 0 then h + UInt64.ofNat (s.reads*31 + s.writes) else
    let expr := Expr.save (.add (.checked (.save (.add (.load) (.scaled (.lit (i%193)))))) .load)
    let (result,next) := ((eval expr).run ⟨i%11+1,54000⟩).run.run s
    let value := match result with
      | .ok x => x
      | .error (.overflow x) => 3*x
      | .error (.forbidden x) => 7*x
    runBatch (i-1) next (h*131 + UInt64.ofNat value)

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  runBatch n ⟨3,0,0⟩ 0
