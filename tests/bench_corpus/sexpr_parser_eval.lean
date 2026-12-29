-- SPDX-License-Identifier: AGPL-3.0-only
-- Binary forms (+ a b), (* a b) and (let a b) with a lexical x.
inductive Term where
  | num (x : Nat)
  | var
  | add (a b : Term)
  | mul (a b : Term)
  | bind (value body : Term)
  | invalid
  deriving Inhabited

partial def spaces (b : ByteArray) (i : Nat) : Nat :=
  if i < b.size then
    if b[i]!.toNat = 32 then spaces b (i+1) else i
  else i

partial def digits (b : ByteArray) (i acc : Nat) : Term × Nat :=
  if i = b.size then (.num acc,i) else
    let c := b[i]!.toNat
    if 48 ≤ c && c ≤ 57 then digits b (i+1) (10*acc+c-48) else (.num acc,i)

partial def parse (b : ByteArray) (start : Nat) : Term × Nat :=
  let i := spaces b start
  if b.size ≤ i then (.invalid,i) else
    let c := b[i]!.toNat
    if c = 120 then (.var,i+1) else
    if 48 ≤ c && c ≤ 57 then digits b i 0 else
    if c != 40 || b.size ≤ i+1 then (.invalid,i) else
      let op := b[i+1]!.toNat
      let (a,j) := parse b (if op = 108 then i+4 else i+2)
      let (d,k) := parse b j
      let endPos := spaces b k
      if endPos < b.size && b[endPos]!.toNat = 41 then
        let term := if op = 43 then Term.add a d else if op = 42 then .mul a d
          else if op = 108 then .bind a d else .invalid
        (term,endPos+1)
      else (.invalid,endPos)

partial def eval (t : Term) (env : List Nat) : Nat :=
  match t with
  | .num n => n
  | .var => match env with | [] => 0 | v::_ => v
  | .add a b => eval a env + eval b env
  | .mul a b => eval a env * eval b env
  | .bind a b => eval b (eval a env :: env)
  | .invalid => 0

partial def batch (n : Nat) (h : UInt64) : UInt64 :=
  if n = 0 then h else
    let b := "(let (+ x 17) (+ (* x x) (let (* 3 x) (+ x 42))))".toUTF8
    let (t,j) := parse b 0
    if j = b.size then batch (n-1) (h*131 + UInt64.ofNat (eval t [n])) else 0

@[export corpus_entry] def bench (n : Nat) : UInt64 := batch n 1
