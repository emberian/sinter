-- SPDX-License-Identifier: AGPL-3.0-only
namespace Mini

abbrev ParseResult (s : String) (α : Type) := Option (α × s.Pos)
abbrev Parser (α : Type) := (s : String) → s.Pos → ParseResult s α

instance : Monad Parser where
  pure a := fun _ p => some (a,p)
  bind m k := fun s p => show Option _ from do
    let (a,q) ← m s p
    k a s q

instance : Alternative Parser where
  failure := fun _ _ => none
  orElse a b := fun s p => a s p <|> b () s p

def satisfy (test : Char → Bool) : Parser Char := fun _ p => show Option _ from do
  let c ← p.get?
  guard (test c)
  return (c, p.next!)

def many (item : Parser α) : Parser (Array α) := fun s p => Id.run do
  let mut out := #[]
  let mut pos := p
  repeat
    let some (a,q) := item s pos | break
    if q == pos then break
    out := out.push a
    pos := q
  return some (out,pos)

def sepBy (item : Parser α) (sep : Parser Unit) : Parser (Array α) :=
  (do
    let a ← item
    let rest ← many (sep *> item)
    return #[a] ++ rest) <|> pure #[]

def spaces : Parser Unit := (many (satisfy Char.isWhitespace)) *> pure ()

def symbol (token : String) : Parser Unit := fun s p => show Option _ from do
  let mut pos := p
  for c in token do
    guard (pos.get? == some c)
    pos := pos.next!
  spaces s pos

def ident : Parser String := do
  let c ← satisfy (fun c => c.isAlpha || c == 'λ')
  let cs ← many (satisfy Char.isAlphanum)
  spaces
  return String.ofList (c :: cs.toList)

inductive Expr where
  | var (id : String)
  | num (n : Nat)
  | lam (x : String) (e : Expr)
  | localDef (x : String) (v e : Expr)
  | call (f : String) (args : Array Expr)
  | bin (op : Char) (a b : Expr)
  deriving Inhabited

def numeral : Parser Expr := do
  let first ← satisfy Char.isDigit
  let rest ← many (satisfy Char.isDigit)
  spaces
  return .num (rest.foldl (fun n c => n*10+(c.toNat-48)) (first.toNat-48))

def operator : Parser (Char × Nat) := do
  let c ← satisfy (fun c => "+-*/".contains c)
  spaces
  return (c, if c == '+' || c == '-' then 1 else 2)

mutual
  partial def atom : Parser Expr := fun s p => (
    (symbol "(" *> expr 0 <* symbol ")") <|>
    (do
      symbol "fun "
      let x ← ident
      symbol "=>"
      return .lam x (← expr 0)) <|>
    (do
      symbol "let "
      let x ← ident
      symbol ":="
      let v ← expr 0
      symbol ";"
      return .localDef x v (← expr 0)) <|>
    numeral <|>
    (do
      let f ← ident
      (do
        symbol "("
        let args ← sepBy (expr 0) (symbol ",")
        symbol ")"
        return .call f args) <|> pure (.var f))) s p

  partial def expr (prec : Nat) : Parser Expr := fun s p => show Option _ from do
    let (first,q) ← atom s p
    let mut lhs := first
    let mut pos := q
    repeat
      let some ((op,power),r) := operator s pos | break
      if power < prec then break
      let (rhs,t) ← expr (power+1) s r
      lhs := .bin op lhs rhs
      pos := t
    return (lhs,pos)
end

structure Decl where
  name : String
  params : Array String
  body : Expr

def declaration : Parser Decl := do
  symbol "def "
  let name ← ident
  symbol "("
  let args ← sepBy ident (symbol ",")
  symbol ")"
  symbol ":="
  let body ← expr 0
  symbol ";"
  return ⟨name,args,body⟩

abbrev Rename := ReaderT (List (String × String)) (StateM Nat)

def fresh : Rename String := do
  let i ← get
  set (i+1)
  return "$" ++ toString i

def resolve (x : String) : Rename String := do
  return ((← read).lookup x).getD x

partial def rename (e : Expr) : Rename Expr := do
  match e with
  | .var x => return .var (← resolve x)
  | .num n => return .num n
  | .lam x b =>
    let y ← fresh
    return .lam y (← withReader ((x,y) :: ·) (rename b))
  | .localDef x v b =>
    let v' ← rename v
    let y ← fresh
    return .localDef y v' (← withReader ((x,y) :: ·) (rename b))
  | .call f args => return .call (← resolve f) (← args.mapM rename)
  | .bin op a b => return .bin op (← rename a) (← rename b)

partial def digest (h : UInt64) : Expr → UInt64
  | .var x => h*131 + hash x
  | .num v => h*17 + v.toUInt64
  | .lam x b => digest (h*31 + hash x) b
  | .localDef x v b => digest (digest (h*73 + hash x) v) b
  | .call f args => args.foldl digest (h*37 + hash f)
  | .bin op a b => digest (digest (h*53 + op.toNat.toUInt64) a) b

def source (n : Nat) : String := Id.run do
  let mut s := ""
  for i in [:n] do
    s := s ++ "def f" ++ toString i ++ "(x, y) := let z := x + " ++ toString i ++
      " * y; fun x => fold(x, z - y, fun λ => (λ + z) * x); \n"
  return s

end Mini

open Mini

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let s := source n
  let some (ds,p) := many declaration s s.startPos | return 0
  if p != s.endPos || ds.size != n then return 0
  let mut h : UInt64 := 1
  let mut next := 0
  for d in ds do
    let body := d.params.foldr Expr.lam d.body
    let (result,k) := (rename body [] next)
    next := k
    h := digest (h + hash d.name) result
  return h + next.toUInt64
