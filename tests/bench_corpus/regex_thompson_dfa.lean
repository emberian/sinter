-- SPDX-License-Identifier: AGPL-3.0-only
import Std.Data.HashMap

inductive Regex where
  | charset (cs : Array Char)
  | cat (a b : Regex)
  | alt (a b : Regex)
  | star (a : Regex)
  deriving Inhabited

abbrev Tokens := List Char
abbrev Parsed := Option (Regex × Tokens)

def charClass (input : Tokens) : Parsed := do
  let mut cs := #[]
  let mut rest := input
  repeat
    match rest with
    | ']' :: xs => return (.charset cs, xs)
    | a :: '-' :: b :: xs =>
      for i in [a.toNat:b.toNat+1] do cs := cs.push (Char.ofNat i)
      rest := xs
    | c :: xs =>
      cs := cs.push c
      rest := xs
    | [] => failure

mutual
  partial def atom : Tokens → Parsed
    | '(' :: xs => do
      let (a, ')' :: rest) ← parseAlt xs | failure
      return (a,rest)
    | '[' :: xs => charClass xs
    | '\\' :: c :: xs => some (.charset #[c], xs)
    | c :: xs => some (.charset #[c], xs)
    | [] => none

  partial def parseSeq (xs : Tokens) : Parsed := do
    let mut rest := xs
    let mut term := none
    repeat
      match rest with
      | [] | ')' :: _ | '|' :: _ => break
      | _ =>
        let (a,ys) ← atom rest
        let (b,zs) := match ys with
          | '*' :: zs => (Regex.star a, zs)
          | _ => (a,ys)
        term := some (match term with | none => b | some t => Regex.cat t b)
        rest := zs
    return (← term,rest)

  partial def parseAlt (xs : Tokens) : Parsed := do
    let (a,ys) ← parseSeq xs
    match ys with
    | '|' :: rest =>
      let (b,zs) ← parseAlt rest
      return (.alt a b,zs)
    | _ => return (a,ys)
end

structure State where
  eps : Array Nat := #[]
  edges : Array (Array Char × Nat) := #[]
  deriving Inhabited

abbrev NFA := Array State

def epsilon (g : NFA) (a b : Nat) : NFA :=
  g.modify a fun q => { q with eps := q.eps.push b }

-- Thompson fragments have caller-supplied entry and exit states.
def compileRE (r : Regex) (g : NFA) (a b : Nat) : NFA :=
  match r with
  | .charset cs => g.modify a fun q => { q with edges := q.edges.push (cs,b) }
  | .cat l h =>
    let mid := g.size
    compileRE h (compileRE l (g.push {}) a mid) mid b
  | .alt l h =>
    let i := g.size
    let g := epsilon (epsilon (g ++ #[{},{},{},{}]) a i) a (i+2)
    let g := epsilon (epsilon g (i+1) b) (i+3) b
    compileRE h (compileRE l g i (i+1)) (i+2) (i+3)
  | .star x =>
    let i := g.size
    let g := epsilon (epsilon (g ++ #[{},{}]) a i) a b
    compileRE x (epsilon (epsilon g (i+1) i) (i+1) b) i (i+1)

abbrev Subset := Array Nat

def closeSet (g : NFA) (seeds : Subset) : Subset := Id.run do
  let mut seen := Array.replicate g.size false
  let mut todo := seeds
  while !todo.isEmpty do
    let i := todo.back!
    todo := todo.pop
    if !seen[i]! then
      seen := seen.set! i true
      todo := todo ++ g[i]!.eps
  let mut sorted := #[]
  for i in [:seen.size] do
    if seen[i]! then sorted := sorted.push i
  return sorted

def advance (g : NFA) (qs : Subset) (c : Char) : Subset := Id.run do
  -- Reinsert state zero for unanchored, overlapping search.
  let mut targets := #[0]
  for q in qs do
    for (cs,j) in g[q]!.edges do
      if cs.contains c then targets := targets.push j
  return closeSet g targets

def search (g : NFA) (text : String) : UInt64 := Id.run do
  let mut cache : Std.HashMap (Subset × Char) Subset := {}
  let mut qs := closeSet g #[0]
  let mut pos := 0
  let mut h : UInt64 := 0
  for c in text do
    pos := pos + 1
    match cache.get? (qs,c) with
    | some next => qs := next
    | none =>
      let next := advance g qs c
      cache := cache.insert (qs,c) next
      qs := next
    if qs.contains 1 then h := h*65599 + pos.toUInt64
  return h

def patterns := #["(ab|ba)*c", "[a-z][a-z]*[0-9]", "(東京|京都)[駅市]",
                  "λ(x|y)*[0-9]", "[0-9][0-9]*ms", "c(a|o)f[ée]",
                  "(read|write):[a-z]*", "α(β|γ)*δ"]

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let mut text := ""
  for i in [:n] do
    text := text ++ "abbac 東京駅 λxyx7 café id" ++ toString i ++ "ms read:abc αβγδ 京都市\n"
  let mut h : UInt64 := 7
  for pat in patterns do
    let some (r,[]) := parseAlt pat.toList | return 0
    let g := compileRE r #[{},{}] 0 1
    let hits := search g text
    if hits == 0 then return 0
    h := h * 131 + hits
  return h
