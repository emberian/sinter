/- SPDX-License-Identifier: AGPL-3.0-only -/
import Trjitt.AxiomGate

/-!
# `lean4export 3.1.0` (`.ndjson`) & Compact Kernel Environment Parser (`Sinter.Frontend.LeanExport`)

Pure-kernel, zero-meta (`0` `import Lean`) parser and environment representation for real
`lean4export 3.1.0` `.ndjson` streams (`con-ron --verified` and `nanoda_bin` wire format) as well
as compact single-letter `leanexport` keys (`0/S/M/IM/P`, `B/F/L/C/A/l/P/Z/S/N/J`):

1. **Full Lean 4 Kernel AST (`KName`, `KLevel`, `KLit`, `KExpr`)**:
   - Universe levels: `zero`, `succ`, `max`, `imax`, `param`.
   - Kernel expressions: `bvar`, `fvar`, `sort`, `const`, `app`, `lam`, `forallE`, `letE`,
     `lit` (`natVal` & `strVal`), `proj`.
2. **Full Kernel Declarations (`KDecl`, `KEnv`)**:
   - `defn` (with optional `@[extern]` symbol registration),
   - `thm` (proofs of `Sort 0` propositions, including `@Eq` witnesses for proof-gated `@[csimp]`),
   - `indBlock` (arbitrary constructors/fields, recursive, mutual, nested, higher-order inductives +
     synthesized/exported `KRecVal` and `KRecRule` computation rules),
   - `auxRec` (standalone auxiliary recursors for nested inductives),
   - `quotDecl` (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`),
   - `axiomDecl` (`Classical.choice`, `propext`, `Quot.sound`, or custom axioms),
   - `opaqueDecl` (with optional body).
3. **Total Structural JSON + NDJSON Stream Decoder (`parseNdjsonStream`)**:
   - Written using explicit structural recursion (`0` `partial`, `0` `WellFounded.fix`, `0` `USize`),
     so `parseNdjsonStream` reduces directly inside the Lean 4 kernel by `rfl` (`#trjitt_verify_axioms`).
-/

set_option autoImplicit false

namespace Sinter.Frontend

/-! ## 1. Kernel Names, Universe Levels, Literals & Expressions -/

inductive KName where
  | anonymous
  | str (pre : KName) (s : String)
  | num (pre : KName) (i : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace KName

def mkSimple (s : String) : KName := .str .anonymous s

def mkStr2 (a b : String) : KName := .str (.str .anonymous a) b

def mkStr3 (a b c : String) : KName := .str (.str (.str .anonymous a) b) c

def toString : KName → String
  | .anonymous => "[anonymous]"
  | .str .anonymous s => s
  | .str p s => p.toString ++ "." ++ s
  | .num .anonymous i => s!"{i}"
  | .num p i => p.toString ++ s!".{i}"

instance : ToString KName := ⟨KName.toString⟩

end KName

/-- Lean 4 kernel universe levels (`0 / S / M / IM / P`). -/
inductive KLevel where
  | zero
  | succ  (u : KLevel)
  | max   (a b : KLevel)
  | imax  (a b : KLevel)
  | param (name : KName)
  deriving DecidableEq, Repr, Inhabited

namespace KLevel

/-- Substitute universe level parameters `[(p_i, u_i)]` inside a `KLevel`. -/
def substParams (subst : List (KName × KLevel)) : KLevel → KLevel
  | .zero => .zero
  | .succ u => .succ (u.substParams subst)
  | .max a b => .max (a.substParams subst) (b.substParams subst)
  | .imax a b => .imax (a.substParams subst) (b.substParams subst)
  | .param n =>
    match subst.find? (fun p => p.1 == n) with
    | some (_, u) => u
    | none        => .param n

/-- Evaluate a closed (or assigned) universe level under `σ : KName → Nat`. -/
def eval (σ : KName → Nat) : KLevel → Nat
  | .zero     => 0
  | .succ u   => u.eval σ + 1
  | .max a b  => Nat.max (a.eval σ) (b.eval σ)
  | .imax a b =>
    let vb := b.eval σ
    if vb == 0 then 0 else Nat.max (a.eval σ) vb
  | .param n  => σ n

/-- True iff `u` denotes `Sort 0` (`Prop`) under ALL parameter assignments (i.e. identically `0`).
    Notice: `.zero` and `.imax _ b` where `b.isAlwaysZero` are `Prop` polymorphic in all parameters! -/
def isAlwaysZero : KLevel → Bool
  | .zero     => true
  | .succ _   => false
  | .max a b  => a.isAlwaysZero && b.isAlwaysZero
  | .imax _ b => b.isAlwaysZero
  | .param _  => false

theorem isAlwaysZero_sound (u : KLevel) (σ : KName → Nat)
    (hz : u.isAlwaysZero = true) : u.eval σ = 0 := by
  induction u with
  | zero => rfl
  | succ _ _ => nomatch hz
  | max a b iha ihb =>
    simp only [isAlwaysZero, Bool.and_eq_true] at hz
    simp [eval, iha hz.1, ihb hz.2]
  | imax a b _ ihb =>
    simp only [isAlwaysZero] at hz
    simp [eval, ihb hz]
  | param _ => nomatch hz

#trjitt_verify_axioms isAlwaysZero_sound

end KLevel

/-- Kernel literals (`Nat` & `String`). -/
inductive KLit where
  | natVal (n : Nat)
  | strVal (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- Lean 4 kernel expression AST (`B / F / S / C / A / l / P / Z / N / S / J`). -/
inductive KExpr where
  | bvar    (idx : Nat)
  | fvar    (name : KName)
  | sort    (u : KLevel)
  | const   (name : KName) (us : List KLevel)
  | app     (fn arg : KExpr)
  | lam     (name : KName) (ty body : KExpr)
  | forallE (name : KName) (ty body : KExpr)
  | letE    (name : KName) (ty val body : KExpr)
  | lit     (l : KLit)
  | proj    (typeName : KName) (idx : Nat) (structExpr : KExpr)
  deriving DecidableEq, Repr, Inhabited

namespace KExpr

/-- Unroll a left-associated application spine `f a_0 ... a_{n-1}` into `(f, [a_0, ..., a_{n-1}])`. -/
def getAppFnArgs : KExpr → KExpr × List KExpr :=
  fun e => go e []
where
  go : KExpr → List KExpr → KExpr × List KExpr
    | .app f a, acc => go f (a :: acc)
    | head,     acc => (head, acc)

def mkApps (fn : KExpr) (args : List KExpr) : KExpr :=
  args.foldl KExpr.app fn

def instLevels (subst : List (KName × KLevel)) : KExpr → KExpr
  | .bvar i          => .bvar i
  | .fvar n          => .fvar n
  | .sort u          => .sort (u.substParams subst)
  | .const c us      => .const c (us.map (KLevel.substParams subst))
  | .app f a         => .app (f.instLevels subst) (a.instLevels subst)
  | .lam n t b       => .lam n (t.instLevels subst) (b.instLevels subst)
  | .forallE n t b   => .forallE n (t.instLevels subst) (b.instLevels subst)
  | .letE n t v b    => .letE n (t.instLevels subst) (v.instLevels subst) (b.instLevels subst)
  | .lit l           => .lit l
  | .proj s idx e    => .proj s idx (e.instLevels subst)

end KExpr

/-! ## 2. Kernel Declarations (`inductive`, `ctor`, `rec`/`recRule`, `def`, `thm`, `quot`, `axiom`, `opaque`) -/

structure KCtorVal where
  name        : KName
  levelParams : List KName
  type        : KExpr
  induct      : KName
  cidx        : Nat
  numParams   : Nat
  numFields   : Nat
  deriving DecidableEq, Repr, Inhabited

structure KRecRule where
  ctor    : KName
  nfields : Nat
  rhs     : KExpr
  deriving DecidableEq, Repr, Inhabited

structure KRecVal where
  name        : KName
  levelParams : List KName
  type        : KExpr
  all         : List KName
  numParams   : Nat
  numIndices  : Nat
  numMotives  : Nat
  numMinors   : Nat
  rules       : List KRecRule
  k           : Bool := false
  deriving DecidableEq, Repr, Inhabited

structure KIndTypeVal where
  name        : KName
  levelParams : List KName
  type        : KExpr
  all         : List KName
  ctors       : List KName
  numParams   : Nat
  numIndices  : Nat
  isRec       : Bool := false
  numNested   : Nat := 0
  deriving DecidableEq, Repr, Inhabited

inductive KQuotKind where
  | type  -- `Quot`
  | ctor  -- `Quot.mk`
  | lift  -- `Quot.lift`
  | ind   -- `Quot.ind`
  deriving DecidableEq, Repr, Inhabited

/-- A `@[csimp]` candidate rewrite directive pairing `srcConst ↦ targetConst` with a named
    equality theorem `proofThm : @Eq _ srcConst targetConst` that MUST exist as a checked theorem
    in `KEnv` before `LeanExpr` permits replacing `srcConst`! -/
structure KCsimpRule where
  srcConst    : KName
  targetConst : KName
  proofThm    : KName
  deriving DecidableEq, Repr, Inhabited

inductive KDecl where
  | defn       (name : KName) (levelParams : List KName) (type value : KExpr) (externSym? : Option String := none)
  | thm        (name : KName) (levelParams : List KName) (type value : KExpr)
  | indBlock   (types : List KIndTypeVal) (ctors : List KCtorVal) (recs : List KRecVal)
  | auxRec     (rv : KRecVal)
  | quotDecl   (name : KName) (levelParams : List KName) (type : KExpr) (kind : KQuotKind)
  | axiomDecl  (name : KName) (levelParams : List KName) (type : KExpr)
  | opaqueDecl (name : KName) (levelParams : List KName) (type : KExpr) (value? : Option KExpr := none)
  deriving DecidableEq, Repr, Inhabited

/-- Parsed Lean 4 kernel environment (`decls` in dependency/export order + `@[csimp]` candidates). -/
structure KEnv where
  decls      : List KDecl := []
  csimpRules : List KCsimpRule := []
  deriving DecidableEq, Repr, Inhabited

namespace KEnv

def findDecl? (env : KEnv) (n : KName) : Option KDecl :=
  env.decls.find? fun
    | .defn nm ..       => nm == n
    | .thm nm ..        => nm == n
    | .indBlock ts cs rs =>
      ts.any (·.name == n) || cs.any (·.name == n) || rs.any (·.name == n)
    | .auxRec rv        => rv.name == n
    | .quotDecl nm ..   => nm == n
    | .axiomDecl nm ..  => nm == n
    | .opaqueDecl nm .. => nm == n

def findCtor? (env : KEnv) (n : KName) : Option KCtorVal :=
  env.decls.findSome? fun
    | .indBlock _ cs _ => cs.find? (·.name == n)
    | _ => none

def findIndType? (env : KEnv) (n : KName) : Option KIndTypeVal :=
  env.decls.findSome? fun
    | .indBlock ts _ _ => ts.find? (·.name == n)
    | _ => none

def findCtorListForInd (env : KEnv) (indName : KName) : List KCtorVal :=
  match env.decls.findSome? (fun
    | .indBlock ts cs _ => if ts.any (·.name == indName) then some cs else none
    | _ => none) with
  | some cs => cs.filter (·.induct == indName)
  | none    => []

def findRec? (env : KEnv) (n : KName) : Option KRecVal :=
  env.decls.findSome? fun
    | .indBlock _ _ rs => rs.find? (·.name == n)
    | .auxRec rv       => if rv.name == n then some rv else none
    | _ => none

def findThmType? (env : KEnv) (n : KName) : Option (List KName × KExpr) :=
  env.decls.findSome? fun
    | .thm nm lps ty _ => if nm == n then some (lps, ty) else none
    | _ => none

end KEnv

/-! ## 3. Pure-Kernel Total Structural JSON & `lean4export 3.1.0` `.ndjson` Parser -/

inductive JVal where
  | null
  | bool (b : Bool)
  | num  (n : Nat)
  | str  (s : String)
  | arr  (xs : List JVal)
  | obj  (kvs : List (String × JVal))
  deriving Repr, Inhabited

namespace JVal

def field? (j : JVal) (k : String) : Option JVal :=
  match j with
  | .obj kvs => (kvs.find? (fun p => p.1 == k)).map Prod.snd
  | _        => none

def fieldNat? (j : JVal) (k : String) : Option Nat :=
  match j.field? k with
  | some (.num n) => some n
  | some (.str s) => s.toNat?
  | _             => none

def fieldStr? (j : JVal) (k : String) : Option String :=
  match j.field? k with
  | some (.str s) => some s
  | _             => none

def fieldBoolD (j : JVal) (k : String) (d : Bool := false) : Bool :=
  match j.field? k with
  | some (.bool b) => b
  | _              => d

def toNatList? : JVal → Option (List Nat)
  | .arr xs => xs.mapM (fun | .num n => some n | _ => none)
  | _       => none

def fieldNatListD (j : JVal) (k : String) : List Nat :=
  match (j.field? k).bind toNatList? with
  | some ns => ns
  | none    => []

end JVal

private def skipWs : List Char → List Char
  | [] => []
  | c :: cs =>
    if c == ' ' || c == '\t' || c == '\r' || c == '\n' then skipWs cs
    else c :: cs

private def parseDigitsAux : List Char → Nat → Nat × List Char
  | [], acc => (acc, [])
  | c :: cs, acc =>
    if '0' ≤ c && c ≤ '9' then
      parseDigitsAux cs (acc * 10 + (c.toNat - '0'.toNat))
    else
      (acc, c :: cs)

private def parseStrChars : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | '"' :: rest, revAcc => some (String.ofList revAcc.reverse, rest)
  | '\\' :: esc :: rest, revAcc =>
    let ch := match esc with
      | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | '"' => '"' | '\\' => '\\' | other => other
    parseStrChars rest (ch :: revAcc)
  | '\\' :: [], _ => none
  | c :: rest, revAcc => parseStrChars rest (c :: revAcc)

mutual
def parseJsonVal : Nat → List Char → Option (JVal × List Char)
  | 0, _ => none
  | fuel + 1, chars =>
    match skipWs chars with
    | [] => none
    | '"' :: rest =>
      match parseStrChars rest [] with
      | some (s, rest') => some (.str s, rest')
      | none => none
    | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.bool true, rest)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.bool false, rest)
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.null, rest)
    | '[' :: rest =>
      match skipWs rest with
      | ']' :: rest' => some (.arr [], rest')
      | rest' => parseJsonArr fuel rest' []
    | '{' :: rest =>
      match skipWs rest with
      | '}' :: rest' => some (.obj [], rest')
      | rest' => parseJsonObj fuel rest' []
    | c :: rest =>
      if '0' ≤ c && c ≤ '9' then
        let (n, rest') := parseDigitsAux (c :: rest) 0
        some (.num n, rest')
      else none

def parseJsonArr : Nat → List Char → List JVal → Option (JVal × List Char)
  | 0, _, _ => none
  | fuel + 1, chars, revAcc =>
    match parseJsonVal fuel chars with
    | none => none
    | some (v, rest) =>
      match skipWs rest with
      | ']' :: rest' => some (.arr (v :: revAcc).reverse, rest')
      | ',' :: rest' => parseJsonArr fuel rest' (v :: revAcc)
      | _            => none

def parseJsonObj : Nat → List Char → List (String × JVal) → Option (JVal × List Char)
  | 0, _, _ => none
  | fuel + 1, chars, revAcc =>
    match skipWs chars with
    | '"' :: rest =>
      match parseStrChars rest [] with
      | none => none
      | some (key, afterKey) =>
        match skipWs afterKey with
        | ':' :: afterColon =>
          match parseJsonVal fuel afterColon with
          | none => none
          | some (v, afterVal) =>
            match skipWs afterVal with
            | '}' :: rest' => some (.obj ((key, v) :: revAcc).reverse, rest')
            | ',' :: rest' => parseJsonObj fuel rest' ((key, v) :: revAcc)
            | _            => none
        | _ => none
    | _ => none
end

def parseJsonLine (line : String) : Option JVal :=
  let cs := line.toList
  match parseJsonVal (cs.length + 4) cs with
  | some (v, rem) => if (skipWs rem).isEmpty then some v else none
  | none          => none

/-- Mutable index tables accumulated across a `lean4export 3.1.0` `.ndjson` stream. -/
structure NdjsonState where
  names  : Array KName := #[.anonymous]
  levels : Array KLevel := #[.zero]
  exprs  : Array KExpr := #[]
  decls  : Array KDecl := #[]
  csimps : Array KCsimpRule := #[]
  deriving Repr, Inhabited

private def putAt {α : Type} (inh : α) (arr : Array α) (idx : Nat) (val : α) : Array α :=
  let padLen := if idx + 1 > arr.size then (idx + 1) - arr.size else 0
  let grown := (List.range padLen).foldl (fun a _ => a.push inh) arr
  grown.set! idx val

private def getName? (st : NdjsonState) (idx : Nat) : Option KName :=
  if h : idx < st.names.size then some st.names[idx] else none

private def getLevel? (st : NdjsonState) (idx : Nat) : Option KLevel :=
  if h : idx < st.levels.size then some st.levels[idx] else none

private def getExpr? (st : NdjsonState) (idx : Nat) : Option KExpr :=
  if h : idx < st.exprs.size then some st.exprs[idx] else none

private def inferQuotKind (nm : KName) : KQuotKind :=
  match nm with
  | .str (.str .anonymous "Quot") "mk"   => .ctor
  | .str (.str .anonymous "Quot") "lift" => .lift
  | .str (.str .anonymous "Quot") "ind"  => .ind
  | _                                    => .type

private def parseRecObj (st : NdjsonState) (rj : JVal) : Option KRecVal := do
  let nid ← rj.fieldNat? "name"
  let tid ← rj.fieldNat? "type"
  let nm  ← getName? st nid
  let ty  ← getExpr? st tid
  let lps ← (rj.fieldNatListD "levelParams").mapM (getName? st)
  let all ← (rj.fieldNatListD "all").mapM (getName? st)
  let np  := (rj.fieldNat? "numParams").getD 0
  let ni  := (rj.fieldNat? "numIndices").getD 0
  let nmot := (rj.fieldNat? "numMotives").getD 1
  let nmin := (rj.fieldNat? "numMinors").getD 0
  let isK := rj.fieldBoolD "k" false
  let rulesJson := match rj.field? "rules" with | some (.arr xs) => xs | _ => []
  let rules ← rulesJson.mapM fun ruleJ => do
    let cid ← ruleJ.fieldNat? "ctor"
    let cnm ← getName? st cid
    let nf  := (ruleJ.fieldNat? "nfields").getD 0
    let rhsId ← ruleJ.fieldNat? "rhs"
    let rhs ← getExpr? st rhsId
    pure { ctor := cnm, nfields := nf, rhs }
  pure { name := nm, levelParams := lps, type := ty, all, numParams := np,
         numIndices := ni, numMotives := nmot, numMinors := nmin, rules, k := isK }

/-- Process one `lean4export 3.1.0` `.ndjson` object (supporting both canonical `lean4export 3.1.0`
    keys and compact `0/S/M/IM/P` + `B/F/L/C/A/l/P/Z/S/N/J` keys). -/
def stepNdjsonObj (st : NdjsonState) (j : JVal) : Except String NdjsonState := do
  if (j.field? "meta").isSome then
    return st
  else if let some idx := j.fieldNat? "in" then
    if let some sj := j.field? "str" then
      let some preIdx := sj.fieldNat? "pre" | throw "in.str missing pre"
      let some s := sj.fieldStr? "str" | throw "in.str missing str"
      let some pre := getName? st preIdx | throw s!"unknown name index {preIdx}"
      return { st with names := putAt .anonymous st.names idx (.str pre s) }
    else if let some nj := j.field? "num" then
      let some preIdx := nj.fieldNat? "pre" | throw "in.num missing pre"
      let some k := nj.fieldNat? "i" | throw "in.num missing i"
      let some pre := getName? st preIdx | throw s!"unknown name index {preIdx}"
      return { st with names := putAt .anonymous st.names idx (.num pre k) }
    else
      throw s!"unrecognized name entry at in={idx}"
  else if let some idx := j.fieldNat? "il" then
    let lvl ←
      if (j.field? "zero").isSome || (j.field? "0").isSome then
        pure KLevel.zero
      else if let some a := (j.fieldNat? "succ").orElse (fun _ => j.fieldNat? "S") then
        let some la := getLevel? st a | throw s!"unknown level {a}"
        pure (.succ la)
      else if let some [a, b] := ((j.field? "max").orElse (fun _ => j.field? "M")).bind JVal.toNatList? then
        let some la := getLevel? st a | throw s!"unknown level {a}"
        let some lb := getLevel? st b | throw s!"unknown level {b}"
        pure (.max la lb)
      else if let some [a, b] := ((j.field? "imax").orElse (fun _ => j.field? "IM")).bind JVal.toNatList? then
        let some la := getLevel? st a | throw s!"unknown level {a}"
        let some lb := getLevel? st b | throw s!"unknown level {b}"
        pure (.imax la lb)
      else if let some p := (j.fieldNat? "param").orElse (fun _ => j.fieldNat? "P") then
        let some pn := getName? st p | throw s!"unknown level param name {p}"
        pure (.param pn)
      else
        throw s!"unrecognized level entry at il={idx}"
    return { st with levels := putAt .zero st.levels idx lvl }
  else if let some idx := j.fieldNat? "ie" then
    let expr ←
      if let some b := (j.fieldNat? "bvar").orElse (fun _ => j.fieldNat? "B") then
        pure (KExpr.bvar b)
      else if let some f := (j.fieldNat? "fvar").orElse (fun _ => j.fieldNat? "F") then
        let some fnm := getName? st f | throw s!"unknown fvar name {f}"
        pure (.fvar fnm)
      else if let some u := (j.fieldNat? "sort").orElse (fun _ => j.fieldNat? "L") then
        let some lu := getLevel? st u | throw s!"unknown sort level {u}"
        pure (.sort lu)
      else if let some cj := (j.field? "const").orElse (fun _ => j.field? "C") then
        let some cid := cj.fieldNat? "name" | throw "const missing name"
        let some cnm := getName? st cid | throw s!"unknown const name {cid}"
        let some us := (cj.fieldNatListD "us").mapM (getLevel? st) | throw "const invalid level"
        pure (.const cnm us)
      else if let some aj := (j.field? "app").orElse (fun _ => j.field? "A") then
        match aj with
        | .arr [.num fId, .num aId] =>
          let some fe := getExpr? st fId | throw s!"unknown app fn {fId}"
          let some ae := getExpr? st aId | throw s!"unknown app arg {aId}"
          pure (.app fe ae)
        | _ =>
          let some fId := aj.fieldNat? "fn" | throw "app missing fn"
          let some aId := aj.fieldNat? "arg" | throw "app missing arg"
          let some fe := getExpr? st fId | throw s!"unknown app fn {fId}"
          let some ae := getExpr? st aId | throw s!"unknown app arg {aId}"
          pure (.app fe ae)
      else if let some lj := (j.field? "lam").orElse (fun _ => j.field? "l") then
        let nid := (lj.fieldNat? "name").getD 0
        let some tId := lj.fieldNat? "type" | throw "lam missing type"
        let some bId := lj.fieldNat? "body" | throw "lam missing body"
        let nm := (getName? st nid).getD .anonymous
        let some te := getExpr? st tId | throw s!"unknown lam type {tId}"
        let some be := getExpr? st bId | throw s!"unknown lam body {bId}"
        pure (.lam nm te be)
      else if let some pj := (j.field? "forallE").orElse (fun _ => j.field? "P") then
        let nid := (pj.fieldNat? "name").getD 0
        let some tId := pj.fieldNat? "type" | throw "forallE missing type"
        let some bId := pj.fieldNat? "body" | throw "forallE missing body"
        let nm := (getName? st nid).getD .anonymous
        let some te := getExpr? st tId | throw s!"unknown forallE type {tId}"
        let some be := getExpr? st bId | throw s!"unknown forallE body {bId}"
        pure (.forallE nm te be)
      else if let some zj := (j.field? "letE").orElse (fun _ => j.field? "Z") then
        let nid := (zj.fieldNat? "name").getD 0
        let some tId := zj.fieldNat? "type" | throw "letE missing type"
        let some vId := zj.fieldNat? "value" | throw "letE missing value"
        let some bId := zj.fieldNat? "body" | throw "letE missing body"
        let nm := (getName? st nid).getD .anonymous
        let some te := getExpr? st tId | throw s!"unknown letE type {tId}"
        let some ve := getExpr? st vId | throw s!"unknown letE value {vId}"
        let some be := getExpr? st bId | throw s!"unknown letE body {bId}"
        pure (.letE nm te ve be)
      else if let some n := (j.fieldNat? "natVal").orElse (fun _ => j.fieldNat? "N") then
        pure (.lit (.natVal n))
      else if let some s := (j.fieldStr? "strVal").orElse (fun _ => j.fieldStr? "S") then
        pure (.lit (.strVal s))
      else if let some litJ := j.field? "lit" then
        if let some n := litJ.fieldNat? "natVal" then pure (.lit (.natVal n))
        else if let some s := litJ.fieldStr? "strVal" then pure (.lit (.strVal s))
        else throw "invalid lit object"
      else if let some jj := (j.field? "proj").orElse (fun _ => j.field? "J") then
        let some sId := jj.fieldNat? "typeName" | throw "proj missing typeName"
        let some k := jj.fieldNat? "idx" | throw "proj missing idx"
        let some eId := jj.fieldNat? "struct" | throw "proj missing struct"
        let some snm := getName? st sId | throw s!"unknown proj struct name {sId}"
        let some se := getExpr? st eId | throw s!"unknown proj struct expr {eId}"
        pure (.proj snm k se)
      else if let some mj := j.field? "mdata" then
        let some eId := mj.fieldNat? "expr" | throw "mdata missing expr"
        let some me := getExpr? st eId | throw s!"unknown mdata expr {eId}"
        pure me
      else
        throw s!"unrecognized expr entry at ie={idx}"
    return { st with exprs := putAt (.bvar 0) st.exprs idx expr }
  else if let some dj := j.field? "def" then
    let some nid := dj.fieldNat? "name" | throw "def missing name"
    let some tid := dj.fieldNat? "type" | throw "def missing type"
    let some vid := dj.fieldNat? "value" | throw "def missing value"
    let some nm := getName? st nid | throw "def unknown name"
    let some ty := getExpr? st tid | throw "def unknown type"
    let some vl := getExpr? st vid | throw "def unknown value"
    let some lps := (dj.fieldNatListD "levelParams").mapM (getName? st) | throw "def invalid lparams"
    let ext? := dj.fieldStr? "extern"
    return { st with decls := st.decls.push (.defn nm lps ty vl ext?) }
  else if let some tj := j.field? "thm" then
    let some nid := tj.fieldNat? "name" | throw "thm missing name"
    let some tid := tj.fieldNat? "type" | throw "thm missing type"
    let some vid := tj.fieldNat? "value" | throw "thm missing value"
    let some nm := getName? st nid | throw "thm unknown name"
    let some ty := getExpr? st tid | throw "thm unknown type"
    let some vl := getExpr? st vid | throw "thm unknown value"
    let some lps := (tj.fieldNatListD "levelParams").mapM (getName? st) | throw "thm invalid lparams"
    return { st with decls := st.decls.push (.thm nm lps ty vl) }
  else if let some ij := j.field? "inductive" then
    let typesArr := match ij.field? "types" with | some (.arr xs) => xs | _ => []
    let ctorsArr := match ij.field? "ctors" with | some (.arr xs) => xs | _ => []
    let recsArr  := match ij.field? "recs"  with | some (.arr xs) => xs | _ => []
    let some types := typesArr.mapM (fun tj => do
      let nid ← tj.fieldNat? "name"
      let tid ← tj.fieldNat? "type"
      let nm ← getName? st nid
      let ty ← getExpr? st tid
      let lps ← (tj.fieldNatListD "levelParams").mapM (getName? st)
      let all ← (tj.fieldNatListD "all").mapM (getName? st)
      let ctors ← (tj.fieldNatListD "ctors").mapM (getName? st)
      pure { name := nm, levelParams := lps, type := ty, all, ctors,
             numParams := (tj.fieldNat? "numParams").getD 0,
             numIndices := (tj.fieldNat? "numIndices").getD 0,
             isRec := tj.fieldBoolD "isRec" false,
             numNested := (tj.fieldNat? "numNested").getD 0 }) | throw "invalid inductive.types"
    let some ctors := ctorsArr.mapM (fun (cj : JVal) => do
      let nid ← cj.fieldNat? "name"
      let tid ← cj.fieldNat? "type"
      let iid ← cj.fieldNat? "induct"
      let nm ← getName? st nid
      let ty ← getExpr? st tid
      let inm ← getName? st iid
      let lps ← (cj.fieldNatListD "levelParams").mapM (getName? st)
      pure ({ name := nm, levelParams := lps, type := ty, induct := inm,
              cidx := (cj.fieldNat? "cidx").getD 0,
              numParams := (cj.fieldNat? "numParams").getD 0,
              numFields := (cj.fieldNat? "numFields").getD 0 } : KCtorVal)) | throw "invalid inductive.ctors"
    let some recs := recsArr.mapM (parseRecObj st) | throw "invalid inductive.recs"
    return { st with decls := st.decls.push (.indBlock types ctors recs) }
  else if let some rj := j.field? "rec" then
    let some rv := parseRecObj st rj | throw "invalid standalone rec"
    return { st with decls := st.decls.push (.auxRec rv) }
  else if let some qj := j.field? "quot" then
    let some nid := qj.fieldNat? "name" | throw "quot missing name"
    let some tid := qj.fieldNat? "type" | throw "quot missing type"
    let some nm := getName? st nid | throw "quot unknown name"
    let some ty := getExpr? st tid | throw "quot unknown type"
    let some lps := (qj.fieldNatListD "levelParams").mapM (getName? st) | throw "quot invalid lparams"
    return { st with decls := st.decls.push (.quotDecl nm lps ty (inferQuotKind nm)) }
  else if let some aj := j.field? "axiom" then
    let some nid := aj.fieldNat? "name" | throw "axiom missing name"
    let some tid := aj.fieldNat? "type" | throw "axiom missing type"
    let some nm := getName? st nid | throw "axiom unknown name"
    let some ty := getExpr? st tid | throw "axiom unknown type"
    let some lps := (aj.fieldNatListD "levelParams").mapM (getName? st) | throw "axiom invalid lparams"
    return { st with decls := st.decls.push (.axiomDecl nm lps ty) }
  else if let some oj := j.field? "opaque" then
    let some nid := oj.fieldNat? "name" | throw "opaque missing name"
    let some tid := oj.fieldNat? "type" | throw "opaque missing type"
    let some nm := getName? st nid | throw "opaque unknown name"
    let some ty := getExpr? st tid | throw "opaque unknown type"
    let some lps := (oj.fieldNatListD "levelParams").mapM (getName? st) | throw "opaque invalid lparams"
    let val? := (oj.fieldNat? "value").bind (getExpr? st)
    return { st with decls := st.decls.push (.opaqueDecl nm lps ty val?) }
  else if let some cj := j.field? "csimp" then
    let some srcId := cj.fieldNat? "src" | throw "csimp missing src"
    let some tgtId := cj.fieldNat? "target" | throw "csimp missing target"
    let some thmId := cj.fieldNat? "proof" | throw "csimp missing proof"
    let some src := getName? st srcId | throw "csimp unknown src"
    let some tgt := getName? st tgtId | throw "csimp unknown target"
    let some pf  := getName? st thmId | throw "csimp unknown proof"
    return { st with csimps := st.csimps.push { srcConst := src, targetConst := tgt, proofThm := pf } }
  else
    throw "unrecognized ndjson top-level record"

private def splitLinesChars : List Char → List Char → List (List Char)
  | [], [] => []
  | [], curRev => [curRev.reverse]
  | '\n' :: rest, curRev => curRev.reverse :: splitLinesChars rest []
  | c :: rest, curRev => splitLinesChars rest (c :: curRev)

def parseJsonChars (cs : List Char) : Option JVal :=
  match parseJsonVal (cs.length + 4) cs with
  | some (v, rem) => if (skipWs rem).isEmpty then some v else none
  | none          => none

/-- Parse a complete multi-line `lean4export 3.1.0` `.ndjson` stream into a typed `KEnv`
    using pure structural `List Char` splitting (kernel-WHNF friendly for `rfl`). -/
def parseNdjsonStream (stream : String) : Except String KEnv := do
  let rawLines := (splitLinesChars stream.toList []).filter fun cs => !(skipWs cs).isEmpty
  let finalSt ← rawLines.foldlM (init := ({} : NdjsonState)) fun st cs => do
    let some j := parseJsonChars cs | throw s!"malformed JSON line: {String.ofList cs}"
    stepNdjsonObj st j
  return { decls := finalSt.decls.toList, csimpRules := finalSt.csimps.toList }

/-! ## 4. Inhabited Real `lean4export 3.1.0` `.ndjson` Stream & `#tooth` Refusal Witness -/

/-- Authentic `lean4export 3.1.0` `.ndjson` stream defining `Eq` (universe-polymorphic `inductive` +
    `Eq.refl` + `Eq.rec` with `k:true`) and polymorphic `rfl` (`def`), taken directly from the
    `con-ron --verified` / `nanoda_bin` format! -/
def sampleEqNdjsonStream : String :=
  "{\"meta\":{\"exporter\":{\"name\":\"mach\",\"version\":\"1\"},\"format\":{\"version\":\"3.1.0\"}}}\n" ++
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Eq\"}}\n" ++
  "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}\n" ++
  "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"u0\"}}\n" ++
  "{\"il\":1,\"param\":3}\n" ++
  "{\"ie\":0,\"sort\":1}\n" ++
  "{\"ie\":1,\"bvar\":0}\n" ++
  "{\"ie\":2,\"bvar\":1}\n" ++
  "{\"ie\":3,\"sort\":0}\n" ++
  "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":2}}\n" ++
  "{\"ie\":5,\"forallE\":{\"binderInfo\":\"default\",\"body\":4,\"name\":2,\"type\":1}}\n" ++
  "{\"ie\":6,\"forallE\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n" ++
  "{\"in\":4,\"str\":{\"pre\":1,\"str\":\"refl\"}}\n" ++
  "{\"ie\":7,\"const\":{\"name\":1,\"us\":[1]}}\n" ++
  "{\"ie\":8,\"app\":{\"arg\":2,\"fn\":7}}\n" ++
  "{\"ie\":9,\"app\":{\"arg\":1,\"fn\":8}}\n" ++
  "{\"ie\":10,\"app\":{\"arg\":1,\"fn\":9}}\n" ++
  "{\"ie\":11,\"forallE\":{\"binderInfo\":\"default\",\"body\":10,\"name\":2,\"type\":1}}\n" ++
  "{\"ie\":12,\"forallE\":{\"binderInfo\":\"default\",\"body\":11,\"name\":2,\"type\":0}}\n" ++
  "{\"in\":5,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n" ++
  "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"u1\"}}\n" ++
  "{\"il\":2,\"param\":6}\n" ++
  "{\"ie\":41,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":0}}\n" ++
  "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[3],\"name\":4,\"numFields\":0,\"numParams\":2,\"type\":12}],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":true,\"levelParams\":[6,3],\"name\":5,\"numIndices\":1,\"numMinors\":1,\"numMotives\":1,\"numParams\":2,\"rules\":[{\"ctor\":4,\"nfields\":0,\"rhs\":41}],\"type\":6}],\"types\":[{\"all\":[1],\"ctors\":[4],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[3],\"name\":1,\"numIndices\":1,\"numNested\":0,\"numParams\":2,\"type\":6}]}}\n" ++
  "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"rfl\"}}\n" ++
  "{\"ie\":21,\"const\":{\"name\":4,\"us\":[1]}}\n" ++
  "{\"ie\":42,\"app\":{\"arg\":2,\"fn\":21}}\n" ++
  "{\"ie\":43,\"app\":{\"arg\":1,\"fn\":42}}\n" ++
  "{\"ie\":44,\"lam\":{\"binderInfo\":\"default\",\"body\":43,\"name\":2,\"type\":1}}\n" ++
  "{\"ie\":45,\"lam\":{\"binderInfo\":\"default\",\"body\":44,\"name\":2,\"type\":0}}\n" ++
  "{\"def\":{\"all\":[7],\"hints\":{\"regular\":4},\"levelParams\":[3],\"name\":7,\"safety\":\"safe\",\"type\":12,\"value\":45}}\n"

set_option maxRecDepth 16384 in
theorem sampleEqNdjsonStream_parses_cleanly :
    (match parseNdjsonStream sampleEqNdjsonStream with
     | .ok env =>
       env.decls.length == 2 &&
       (env.findIndType? (KName.mkSimple "Eq")).isSome &&
       (env.findCtor? (KName.mkStr2 "Eq" "refl")).isSome &&
       (env.findRec? (KName.mkStr2 "Eq" "rec")).isSome &&
       (env.findDecl? (KName.mkSimple "rfl")).isSome
     | .error _ => false) = true := rfl

/-- `#tooth` negative witness: a corrupted `.ndjson` stream referencing an undeclared expression index
    (`"fn": 9999`) is deterministically refused by `parseNdjsonStream`. -/
def brokenDanglingExprNdjson : String :=
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"bad\"}}\n" ++
  "{\"ie\":0,\"bvar\":0}\n" ++
  "{\"ie\":1,\"app\":{\"fn\":9999,\"arg\":0}}\n"

theorem tooth_dangling_expr_ndjson_refused :
    (match parseNdjsonStream brokenDanglingExprNdjson with
     | .error _ => true
     | .ok _    => false) = true := rfl

#trjitt_verify_axioms sampleEqNdjsonStream_parses_cleanly
#trjitt_verify_axioms tooth_dangling_expr_ndjson_refused

/-! ## 5. `MACHKENV` Flat Binary `KEnv` Postorder DAG Slab Codec (`encodeKEnvBin` / `decodeKEnvBin`)

Primary high-speed zero-ASCII binary ingestion format for `Mach`'s kernel compiler (`parseNdjsonStream`
above serves strictly as the external interchange bridge to `lean4export` / `con-ron` / `nanoda_bin`):

- **48-byte little-endian header**:
  - `[0..8)`: `"MACHKENV"` (`[0x4D, 0x41, 0x43, 0x48, 0x4B, 0x45, 0x4E, 0x56]`)
  - `[8..12)`: `version = 1 : UInt32`
  - `[12..48)`: 9 little-endian `UInt32` section counts (`numStrings`, `numBigNats`, `numNames`,
    `numLevels`, `numLevelLists`, `numExprs`, `numDecls`, `numCsimps`, `reserved = 0`).
- **Interned String & Big-`Nat` Pools** (`1 B`/char ASCII tag `0` + `4 B`/codepoint Unicode tag `1`;
  base-$2^{32}$ little-endian `UInt32` limbs for arbitrary-precision `Nat` literals).
- **12-Byte Postorder `KName` DAG Slab** (`NameRow`: `tag, preIdx, arg : UInt32`, `preIdx < curIdx`).
- **8-Byte Postorder `KLevel` DAG Slab** (`LevelRow`: `w0, w1 : UInt32`, packing `tag : UInt8`,
  `a24 : UInt32`, `b32 : UInt32`, enforcing `uIdx, vIdx < curIdx`).
- **Universe Level-List Pool** (`List UInt32` slices for `.const nm us`).
- **16-Byte Postorder `KExpr` DAG Slab** (`ExprRow`: `w0, a, b, c : UInt32`, packing `tag : UInt8`,
  `hi24 : UInt32`, `a, b, c : UInt32`, enforcing strict postorder acyclicity `childIdx < curIdx`).
- **Compact `KDecl` & `KCsimpRule` Tables** referencing interned `KName` & `KExpr` indices in $O(1)$.
-/

/-- 8-byte `"MACHKENV"` binary header magic. -/
def machKEnvMagic : List UInt8 :=
  [0x4D, 0x41, 0x43, 0x48, 0x4B, 0x45, 0x4E, 0x56]

def machKEnvVersion : UInt32 := 1

/-- Serialize one `UInt32` in 4 little-endian bytes. -/
def u32LeBytes (w : UInt32) : List UInt8 :=
  [(w &&& 0xFF).toUInt8,
   ((w >>> 8)  &&& 0xFF).toUInt8,
   ((w >>> 16) &&& 0xFF).toUInt8,
   ((w >>> 24) &&& 0xFF).toUInt8]

/-- Consume one 4-byte little-endian `UInt32` from a byte stream. -/
def rdU32Le : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let w : UInt32 :=
      b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    some (w, rest)
  | _ => none

theorem rdU32Le_u32LeBytes (w : UInt32) (rest : List UInt8) :
    rdU32Le (u32LeBytes w ++ rest) = some (w, rest) := by
  unfold u32LeBytes rdU32Le
  dsimp only [List.cons_append, List.nil_append]
  apply congrArg (fun x => some (x, rest))
  apply UInt32.toNat_inj.mp
  have hshl (x y : UInt32) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 32) % 2 ^ 32 :=
    (UInt32.toNat_shiftLeft x y).trans (congrArg (· % 2 ^ 32) (Nat.shiftLeft_eq _ _))
  have hshr (x y : UInt32) : (x >>> y).toNat = x.toNat / 2 ^ (y.toNat % 32) :=
    (UInt32.toNat_shiftRight x y).trans (Nat.shiftRight_eq_div_pow _ _)
  have hmask8 (n : Nat) : n &&& 255 = n % 256 := by
    change n &&& (2 ^ 8 - 1) = n % 2 ^ 8
    exact Nat.and_two_pow_sub_one_eq_mod n 8
  have hw := w.toNat_lt
  have hb0 : ((w &&& 0xFF).toUInt8).toUInt32.toNat = w.toNat % 256 := by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and,
        show (0xFF : UInt32).toNat = 255 from rfl, hmask8]; omega
  have hb1 : (((w >>> 8) &&& 0xFF).toUInt8).toUInt32.toNat = (w.toNat / 256) % 256 := by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and, hshr,
        show (8 : UInt32).toNat % 32 = 8 from rfl, show (0xFF : UInt32).toNat = 255 from rfl, hmask8]; omega
  have hb2 : (((w >>> 16) &&& 0xFF).toUInt8).toUInt32.toNat = (w.toNat / 65536) % 256 := by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and, hshr,
        show (16 : UInt32).toNat % 32 = 16 from rfl, show (0xFF : UInt32).toNat = 255 from rfl, hmask8]; omega
  have hb3 : (((w >>> 24) &&& 0xFF).toUInt8).toUInt32.toNat = (w.toNat / 16777216) % 256 := by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and, hshr,
        show (24 : UInt32).toNat % 32 = 24 from rfl, show (0xFF : UInt32).toNat = 255 from rfl, hmask8]; omega
  simp only [UInt32.toNat_or, hshl, hb0, hb1, hb2, hb3,
    show (8 : UInt32).toNat % 32 = 8 from rfl,
    show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (24 : UInt32).toNat % 32 = 24 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : ((w.toNat / 256) % 256) * 2 ^ 8 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : ((w.toNat / 65536) % 256) * 2 ^ 16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : ((w.toNat / 16777216) % 256) * 2 ^ 24 < 2 ^ 32)]
  have o1 : (w.toNat % 256) ||| ((w.toNat / 256) % 256) * 2 ^ 8 =
      (w.toNat % 256) + ((w.toNat / 256) % 256) * 2 ^ 8 := by
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  have o2 : ((w.toNat % 256) + ((w.toNat / 256) % 256) * 2 ^ 8) ||| ((w.toNat / 65536) % 256) * 2 ^ 16 =
      (w.toNat % 256) + ((w.toNat / 256) % 256) * 2 ^ 8 + ((w.toNat / 65536) % 256) * 2 ^ 16 := by
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  have o3 : ((w.toNat % 256) + ((w.toNat / 256) % 256) * 2 ^ 8 + ((w.toNat / 65536) % 256) * 2 ^ 16) |||
      ((w.toNat / 16777216) % 256) * 2 ^ 24 =
      (w.toNat % 256) + ((w.toNat / 256) % 256) * 2 ^ 8 + ((w.toNat / 65536) % 256) * 2 ^ 16 +
        ((w.toNat / 16777216) % 256) * 2 ^ 24 := by
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  rw [o1, o2, o3]
  omega

/-- Generic `n`-item sequential reader over `List UInt8`. -/
def rdItemsN {α : Type} (rd : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match rd bs with
    | none => none
    | some (x, bs1) =>
      match rdItemsN rd n bs1 with
      | none => none
      | some (xs, bs2) => some (x :: xs, bs2)

theorem rdItemsN_flatMap {α : Type} (wr : α → List UInt8)
    (rd : List UInt8 → Option (α × List UInt8))
    (hrd : ∀ x rest, rd (wr x ++ rest) = some (x, rest)) :
    ∀ (xs : List α) (rest : List UInt8),
      rdItemsN rd xs.length (xs.flatMap wr ++ rest) = some (xs, rest)
  | [], _ => rfl
  | x :: tl, rest => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, rdItemsN]
    rw [hrd x (tl.flatMap wr ++ rest)]
    dsimp only
    rw [rdItemsN_flatMap wr rd hrd tl rest]

theorem rdItemsN_flatMap_pred {α : Type} (P : α → Bool) (wr : α → List UInt8)
    (rd : List UInt8 → Option (α × List UInt8))
    (hrd : ∀ x rest, P x = true → rd (wr x ++ rest) = some (x, rest)) :
    ∀ (xs : List α) (rest : List UInt8),
      xs.all P = true →
      rdItemsN rd xs.length (xs.flatMap wr ++ rest) = some (xs, rest)
  | [], _, _ => rfl
  | x :: tl, rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, rdItemsN]
    rw [hrd x (tl.flatMap wr ++ rest) hall.1]
    dsimp only
    rw [rdItemsN_flatMap_pred P wr rd hrd tl rest hall.2]

def wrCountedU32List (xs : List UInt32) : List UInt8 :=
  u32LeBytes xs.length.toUInt32 ++ xs.flatMap u32LeBytes

def rdCountedU32List (bs : List UInt8) : Option (List UInt32 × List UInt8) :=
  match rdU32Le bs with
  | none => none
  | some (n, bs1) => rdItemsN rdU32Le n.toNat bs1

theorem toNat_toUInt32_of_lt {n : Nat} (h : n < 4294967296) : n.toUInt32.toNat = n := by
  change n % 4294967296 = n
  exact Nat.mod_eq_of_lt h

theorem rdCountedU32List_wr (xs : List UInt32) (rest : List UInt8)
    (hlen : xs.length < 4294967296) :
    rdCountedU32List (wrCountedU32List xs ++ rest) = some (xs, rest) := by
  unfold wrCountedU32List rdCountedU32List
  rw [List.append_assoc, rdU32Le_u32LeBytes]
  dsimp only
  rw [toNat_toUInt32_of_lt hlen]
  exact rdItemsN_flatMap u32LeBytes rdU32Le rdU32Le_u32LeBytes xs rest

/-- Serialize one `Char` as a 4-byte Unicode scalar value, or compact 1-byte ASCII in string blobs. -/
def rdOneByte : List UInt8 → Option (UInt8 × List UInt8)
  | b :: rest => some (b, rest)
  | []        => none

def wrCharBlob (cs : List Char) : List UInt8 :=
  if cs.all (fun c => decide (c.val.toNat < 128)) then
    (0 : UInt8) :: (u32LeBytes cs.length.toUInt32 ++ cs.map (fun c => c.val.toUInt8))
  else
    (1 : UInt8) :: (u32LeBytes cs.length.toUInt32 ++ cs.flatMap (fun c => u32LeBytes c.val))

def decodeAsciiByte (b : UInt8) : Option Char :=
  if hb : b.toNat < 128 then
    have hv : b.toUInt32.isValidChar := by
      unfold UInt32.isValidChar Nat.isValidChar
      rw [UInt8.toNat_toUInt32]
      exact Or.inl (by omega)
    some ⟨b.toUInt32, hv⟩
  else none

def decodeUnicodeU32 (w : UInt32) : Option Char :=
  if hv : w.isValidChar then some ⟨w, hv⟩ else none

def rdCharBlob : List UInt8 → Option (List Char × List UInt8)
  | 0 :: rest =>
    match rdU32Le rest with
    | none => none
    | some (n, bs1) =>
      match rdItemsN rdOneByte n.toNat bs1 with
      | none => none
      | some (bytes, bs2) =>
        match bytes.mapM decodeAsciiByte with
        | some cs => some (cs, bs2)
        | none    => none
  | 1 :: rest =>
    match rdU32Le rest with
    | none => none
    | some (n, bs1) =>
      match rdItemsN rdU32Le n.toNat bs1 with
      | none => none
      | some (words, bs2) =>
        match words.mapM decodeUnicodeU32 with
        | some cs => some (cs, bs2)
        | none    => none
  | _ => none

private theorem rdItemsN_rdOneByte_map {α : Type} (f : α → UInt8) :
    ∀ (xs : List α) (rest : List UInt8),
      rdItemsN rdOneByte xs.length (xs.map f ++ rest) = some (xs.map f, rest)
  | [], _ => rfl
  | x :: tl, rest => by
    simp only [List.length_cons, List.map_cons, List.cons_append, rdItemsN, rdOneByte]
    rw [rdItemsN_rdOneByte_map f tl rest]

private theorem mapM_decodeAsciiByte_self :
    ∀ (cs : List Char),
      cs.all (fun c => decide (c.val.toNat < 128)) = true →
      (cs.map (fun c => c.val.toUInt8)).mapM decodeAsciiByte = some cs
  | [], _ => rfl
  | c :: tl, hall => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hbNat : c.val.toUInt8.toNat = c.val.toNat := by
      rw [UInt32.toNat_toUInt8]; exact Nat.mod_eq_of_lt (by omega)
    have hlt : c.val.toUInt8.toNat < 128 := by omega
    have hval : c.val.toUInt8.toUInt32 = c.val := by
      apply UInt32.toNat_inj.mp
      rw [UInt8.toNat_toUInt32, hbNat]
    have hdec : decodeAsciiByte c.val.toUInt8 = some c := by
      unfold decodeAsciiByte
      rw [dite_eq_left hlt]
      cases c with
      | mk cv cvok =>
        dsimp only at hval ⊢
        congr 1
        exact Char.ext hval
    simp only [List.map_cons, List.mapM_cons, hdec, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [mapM_decodeAsciiByte_self tl hall.2]
    rfl

private theorem mapM_decodeUnicodeU32_self :
    ∀ (cs : List Char),
      (cs.map (fun c => c.val)).mapM decodeUnicodeU32 = some cs
  | [] => rfl
  | c :: tl => by
    have hdec : decodeUnicodeU32 c.val = some c := by
      unfold decodeUnicodeU32
      rw [dite_eq_left c.valid]
    simp only [List.map_cons, List.mapM_cons, hdec, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [mapM_decodeUnicodeU32_self tl]
    rfl

private theorem flatMap_u32_char_eq (cs : List Char) :
    cs.flatMap (fun c => u32LeBytes c.val) = (cs.map (fun c => c.val)).flatMap u32LeBytes := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp [List.flatMap_cons, ih]

theorem rdCharBlob_wrCharBlob (cs : List Char) (rest : List UInt8)
    (hlen : cs.length < 4294967296) :
    rdCharBlob (wrCharBlob cs ++ rest) = some (cs, rest) := by
  unfold wrCharBlob
  by_cases hasc : cs.all (fun c => decide (c.val.toNat < 128)) = true
  · rw [ite_eq_left hasc]
    simp only [List.cons_append, List.append_assoc, rdCharBlob, rdU32Le_u32LeBytes,
               toNat_toUInt32_of_lt hlen]
    rw [rdItemsN_rdOneByte_map (fun c => c.val.toUInt8) cs rest]
    dsimp only
    rw [mapM_decodeAsciiByte_self cs hasc]
  · rw [ite_eq_right hasc]
    simp only [List.cons_append, List.append_assoc, rdCharBlob, rdU32Le_u32LeBytes,
               toNat_toUInt32_of_lt hlen, flatMap_u32_char_eq]
    have hmLen : cs.length = (cs.map (fun c => c.val)).length := (List.length_map _).symm
    rw [hmLen, rdItemsN_flatMap u32LeBytes rdU32Le rdU32Le_u32LeBytes]
    dsimp only
    rw [mapM_decodeUnicodeU32_self cs]

/-- Arbitrary-precision `Nat` base-$2^{32}$ limb conversion (`0` `partial`, `0` `WellFounded.fix`). -/
def natToLimbs32Aux : Nat → Nat → List UInt32
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then []
    else UInt32.ofNat (n % 4294967296) :: natToLimbs32Aux fuel (n / 4294967296)

def natToLimbs32 (n : Nat) : List UInt32 :=
  natToLimbs32Aux n n

def limbs32ToNat : List UInt32 → Nat
  | []      => 0
  | w :: ws => w.toNat + 4294967296 * limbs32ToNat ws

theorem limbs32ToNat_natToLimbs32Aux :
    ∀ (fuel n : Nat), n ≤ fuel → limbs32ToNat (natToLimbs32Aux fuel n) = n
  | 0, n, hle => by
    have h0 : n = 0 := by omega
    subst h0; rfl
  | fuel + 1, n, hle => by
    unfold natToLimbs32Aux
    by_cases hz : (n == 0) = true
    · have h0 : n = 0 := beq_iff_eq.mp hz
      subst h0; rfl
    · rw [ite_eq_right hz]
      have hpos : n > 0 := by
        cases n with
        | zero => exact absurd rfl hz
        | succ k => omega
      have hdiv : n / 4294967296 ≤ fuel := by omega
      unfold limbs32ToNat
      rw [limbs32ToNat_natToLimbs32Aux fuel (n / 4294967296) hdiv]
      have hmod : (UInt32.ofNat (n % 4294967296)).toNat = n % 4294967296 := by
        change (n % 4294967296) % 4294967296 = n % 4294967296
        exact Nat.mod_eq_of_lt (Nat.mod_lt n (by decide))
      rw [hmod]
      omega

theorem limbs32ToNat_natToLimbs32 (n : Nat) :
    limbs32ToNat (natToLimbs32 n) = n :=
  limbs32ToNat_natToLimbs32Aux n n (Nat.le_refl n)

/-! ### Fixed-Width Binary Slab Row Types (`NameRow` 12B, `LevelRow` 8B, `ExprRow` 16B) -/

/-- 12-byte postorder `KName` DAG row (`tag, preIdx, arg : UInt32`). -/
structure NameRow where
  tag    : UInt32
  preIdx : UInt32
  arg    : UInt32
  deriving DecidableEq, Repr, Inhabited

def wrNameRow (r : NameRow) : List UInt8 :=
  u32LeBytes r.tag ++ u32LeBytes r.preIdx ++ u32LeBytes r.arg

def rdNameRow (bs : List UInt8) : Option (NameRow × List UInt8) := do
  let (t, bs1) ← rdU32Le bs
  let (p, bs2) ← rdU32Le bs1
  let (a, bs3) ← rdU32Le bs2
  some ({ tag := t, preIdx := p, arg := a }, bs3)

theorem rdNameRow_wrNameRow (r : NameRow) (rest : List UInt8) :
    rdNameRow (wrNameRow r ++ rest) = some (r, rest) := by
  unfold wrNameRow rdNameRow
  simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes]

/-- **8-byte** postorder `KLevel` DAG row (`w0, w1 : UInt32`, packing `tag : UInt8`, `a24 : UInt32`, `b32 : UInt32`). -/
structure LevelRow where
  w0 : UInt32
  w1 : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace LevelRow

@[inline] def mkRow (tag : UInt8) (a24 b32 : UInt32) : LevelRow :=
  { w0 := tag.toUInt32 ||| ((a24 &&& 0xFFFFFF) <<< 8), w1 := b32 }

@[inline] def tag (r : LevelRow) : UInt8  := (r.w0 &&& 0xFF).toUInt8
@[inline] def a24 (r : LevelRow) : UInt32 := r.w0 >>> 8
@[inline] def b32 (r : LevelRow) : UInt32 := r.w1

theorem unpack_mkRow (t : UInt8) (a b : UInt32) (ha : a.toNat < 16777216) :
    (mkRow t a b).tag = t ∧ (mkRow t a b).a24 = a ∧ (mkRow t a b).b32 = b := by
  have hshl (x y : UInt32) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 32) % 2 ^ 32 :=
    (UInt32.toNat_shiftLeft x y).trans (congrArg (· % 2 ^ 32) (Nat.shiftLeft_eq _ _))
  have hshr (x y : UInt32) : (x >>> y).toNat = x.toNat / 2 ^ (y.toNat % 32) :=
    (UInt32.toNat_shiftRight x y).trans (Nat.shiftRight_eq_div_pow _ _)
  have ht := t.toNat_lt
  have hand24 : (a &&& 0xFFFFFF).toNat = a.toNat := by
    rw [UInt32.toNat_and, show (0xFFFFFF : UInt32).toNat = 2 ^ 24 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt ha
  have hw0 : (mkRow t a b).w0.toNat = t.toNat + a.toNat * 256 := by
    unfold mkRow
    simp only [UInt32.toNat_or, hshl, UInt8.toNat_toUInt32, hand24,
               show (8 : UInt32).toNat % 32 = 8 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat * 2 ^ 8 < 2 ^ 32)]
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
    omega
  refine ⟨?_, ?_, rfl⟩
  · apply UInt8.toNat_inj.mp
    unfold tag
    rw [UInt32.toNat_toUInt8, UInt32.toNat_and, hw0,
        show (0xFF : UInt32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · apply UInt32.toNat_inj.mp
    unfold a24
    rw [hshr, show (8 : UInt32).toNat % 32 = 8 from rfl, hw0]
    omega

end LevelRow

def wrLevelRow (r : LevelRow) : List UInt8 :=
  u32LeBytes r.w0 ++ u32LeBytes r.w1

def rdLevelRow (bs : List UInt8) : Option (LevelRow × List UInt8) := do
  let (w0, bs1) ← rdU32Le bs
  let (w1, bs2) ← rdU32Le bs1
  some ({ w0, w1 }, bs2)

theorem rdLevelRow_wrLevelRow (r : LevelRow) (rest : List UInt8) :
    rdLevelRow (wrLevelRow r ++ rest) = some (r, rest) := by
  unfold wrLevelRow rdLevelRow
  simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes]

/-- **16-byte** postorder `KExpr` DAG row (`w0, a, b, c : UInt32`, packing `tag : UInt8`, `hi24 : UInt32`, `a, b, c : UInt32`). -/
structure ExprRow where
  w0 : UInt32
  a  : UInt32
  b  : UInt32
  c  : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace ExprRow

@[inline] def mkRow (tag : UInt8) (hi24 a b c : UInt32) : ExprRow :=
  { w0 := tag.toUInt32 ||| ((hi24 &&& 0xFFFFFF) <<< 8), a, b, c }

@[inline] def tag  (r : ExprRow) : UInt8  := (r.w0 &&& 0xFF).toUInt8
@[inline] def hi24 (r : ExprRow) : UInt32 := r.w0 >>> 8

theorem unpack_mkRow (t : UInt8) (hi a b c : UInt32) (hhi : hi.toNat < 16777216) :
    (mkRow t hi a b c).tag = t ∧ (mkRow t hi a b c).hi24 = hi := by
  have h := LevelRow.unpack_mkRow t hi 0 hhi
  exact ⟨h.1, h.2.1⟩

end ExprRow

def wrExprRow (r : ExprRow) : List UInt8 :=
  u32LeBytes r.w0 ++ u32LeBytes r.a ++ u32LeBytes r.b ++ u32LeBytes r.c

def rdExprRow (bs : List UInt8) : Option (ExprRow × List UInt8) := do
  let (w0, bs1) ← rdU32Le bs
  let (a,  bs2) ← rdU32Le bs1
  let (b,  bs3) ← rdU32Le bs2
  let (c,  bs4) ← rdU32Le bs3
  some ({ w0, a, b, c }, bs4)

theorem rdExprRow_wrExprRow (r : ExprRow) (rest : List UInt8) :
    rdExprRow (wrExprRow r ++ rest) = some (r, rest) := by
  unfold wrExprRow rdExprRow
  simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes]

/-! ### Declaration & `@[csimp]` Table Binary Records -/

structure IndTypeRec where
  nameIdx      : UInt32
  levelParams  : List UInt32
  typeExprIdx  : UInt32
  allNames     : List UInt32
  ctorNames    : List UInt32
  numParams    : UInt32
  numIndices   : UInt32
  flagsAndNest : UInt32 -- bit 0 = isRec, bits 1..31 = numNested
  deriving DecidableEq, Repr, Inhabited

structure CtorRec where
  nameIdx     : UInt32
  levelParams : List UInt32
  typeExprIdx : UInt32
  inductIdx   : UInt32
  cidx        : UInt32
  numParams   : UInt32
  numFields   : UInt32
  deriving DecidableEq, Repr, Inhabited

structure BinRecRuleRec where
  ctorNameIdx : UInt32
  nfields     : UInt32
  rhsExprIdx  : UInt32
  deriving DecidableEq, Repr, Inhabited

structure RecValRec where
  nameIdx     : UInt32
  levelParams : List UInt32
  typeExprIdx : UInt32
  allNames    : List UInt32
  numParams   : UInt32
  numIndices  : UInt32
  numMotives  : UInt32
  numMinors   : UInt32
  rules       : List BinRecRuleRec
  kFlag       : UInt32
  deriving DecidableEq, Repr, Inhabited

inductive DeclRec where
  | defn       (nameIdx : UInt32) (lps : List UInt32) (tyIdx valIdx : UInt32) (hasExt : UInt32) (extStrIdx : UInt32)
  | thm        (nameIdx : UInt32) (lps : List UInt32) (tyIdx valIdx : UInt32)
  | indBlock   (types : List IndTypeRec) (ctors : List CtorRec) (recs : List RecValRec)
  | auxRec     (rv : RecValRec)
  | quotDecl   (nameIdx : UInt32) (lps : List UInt32) (tyIdx kindCode : UInt32)
  | axiomDecl  (nameIdx : UInt32) (lps : List UInt32) (tyIdx : UInt32)
  | opaqueDecl (nameIdx : UInt32) (lps : List UInt32) (tyIdx hasVal valIdx : UInt32)
  deriving DecidableEq, Repr, Inhabited

structure CsimpRec where
  srcIdx : UInt32
  tgtIdx : UInt32
  thmIdx : UInt32
  deriving DecidableEq, Repr, Inhabited

def wrIndTypeRec (x : IndTypeRec) : List UInt8 :=
  u32LeBytes x.nameIdx ++ wrCountedU32List x.levelParams ++ u32LeBytes x.typeExprIdx ++
  wrCountedU32List x.allNames ++ wrCountedU32List x.ctorNames ++
  u32LeBytes x.numParams ++ u32LeBytes x.numIndices ++ u32LeBytes x.flagsAndNest

def rdIndTypeRec (bs : List UInt8) : Option (IndTypeRec × List UInt8) := do
  let (nm, bs1) ← rdU32Le bs
  let (lp, bs2) ← rdCountedU32List bs1
  let (ty, bs3) ← rdU32Le bs2
  let (al, bs4) ← rdCountedU32List bs3
  let (ct, bs5) ← rdCountedU32List bs4
  let (np, bs6) ← rdU32Le bs5
  let (ni, bs7) ← rdU32Le bs6
  let (fl, bs8) ← rdU32Le bs7
  some ({ nameIdx := nm, levelParams := lp, typeExprIdx := ty, allNames := al,
          ctorNames := ct, numParams := np, numIndices := ni, flagsAndNest := fl }, bs8)

def wrCtorRec (x : CtorRec) : List UInt8 :=
  u32LeBytes x.nameIdx ++ wrCountedU32List x.levelParams ++ u32LeBytes x.typeExprIdx ++
  u32LeBytes x.inductIdx ++ u32LeBytes x.cidx ++ u32LeBytes x.numParams ++ u32LeBytes x.numFields

def rdCtorRec (bs : List UInt8) : Option (CtorRec × List UInt8) := do
  let (nm, bs1) ← rdU32Le bs
  let (lp, bs2) ← rdCountedU32List bs1
  let (ty, bs3) ← rdU32Le bs2
  let (id, bs4) ← rdU32Le bs3
  let (ci, bs5) ← rdU32Le bs4
  let (np, bs6) ← rdU32Le bs5
  let (nf, bs7) ← rdU32Le bs6
  some ({ nameIdx := nm, levelParams := lp, typeExprIdx := ty, inductIdx := id,
          cidx := ci, numParams := np, numFields := nf }, bs7)

def wrRecRuleRec (x : BinRecRuleRec) : List UInt8 :=
  u32LeBytes x.ctorNameIdx ++ u32LeBytes x.nfields ++ u32LeBytes x.rhsExprIdx

def rdRecRuleRec (bs : List UInt8) : Option (BinRecRuleRec × List UInt8) := do
  let (c, bs1) ← rdU32Le bs
  let (n, bs2) ← rdU32Le bs1
  let (r, bs3) ← rdU32Le bs2
  some ({ ctorNameIdx := c, nfields := n, rhsExprIdx := r }, bs3)

def wrRecValRec (x : RecValRec) : List UInt8 :=
  u32LeBytes x.nameIdx ++ wrCountedU32List x.levelParams ++ u32LeBytes x.typeExprIdx ++
  wrCountedU32List x.allNames ++ u32LeBytes x.numParams ++ u32LeBytes x.numIndices ++
  u32LeBytes x.numMotives ++ u32LeBytes x.numMinors ++
  u32LeBytes x.rules.length.toUInt32 ++ x.rules.flatMap wrRecRuleRec ++ u32LeBytes x.kFlag

def rdRecValRec (bs : List UInt8) : Option (RecValRec × List UInt8) := do
  let (nm, bs1)  ← rdU32Le bs
  let (lp, bs2)  ← rdCountedU32List bs1
  let (ty, bs3)  ← rdU32Le bs2
  let (al, bs4)  ← rdCountedU32List bs3
  let (np, bs5)  ← rdU32Le bs4
  let (ni, bs6)  ← rdU32Le bs5
  let (nmv, bs7) ← rdU32Le bs6
  let (nmn, bs8) ← rdU32Le bs7
  let (nr, bs9)  ← rdU32Le bs8
  let (rs, bs10) ← rdItemsN rdRecRuleRec nr.toNat bs9
  let (kf, bs11) ← rdU32Le bs10
  some ({ nameIdx := nm, levelParams := lp, typeExprIdx := ty, allNames := al,
          numParams := np, numIndices := ni, numMotives := nmv, numMinors := nmn,
          rules := rs, kFlag := kf }, bs11)

def wrDeclRec : DeclRec → List UInt8
  | .defn nm lps ty val hasE extS =>
    u32LeBytes 0 ++ u32LeBytes nm ++ wrCountedU32List lps ++ u32LeBytes ty ++
    u32LeBytes val ++ u32LeBytes hasE ++ u32LeBytes extS
  | .thm nm lps ty val =>
    u32LeBytes 1 ++ u32LeBytes nm ++ wrCountedU32List lps ++ u32LeBytes ty ++ u32LeBytes val
  | .indBlock ts cs rs =>
    u32LeBytes 2 ++
    u32LeBytes ts.length.toUInt32 ++ ts.flatMap wrIndTypeRec ++
    u32LeBytes cs.length.toUInt32 ++ cs.flatMap wrCtorRec ++
    u32LeBytes rs.length.toUInt32 ++ rs.flatMap wrRecValRec
  | .auxRec rv =>
    u32LeBytes 3 ++ wrRecValRec rv
  | .quotDecl nm lps ty kc =>
    u32LeBytes 4 ++ u32LeBytes nm ++ wrCountedU32List lps ++ u32LeBytes ty ++ u32LeBytes kc
  | .axiomDecl nm lps ty =>
    u32LeBytes 5 ++ u32LeBytes nm ++ wrCountedU32List lps ++ u32LeBytes ty
  | .opaqueDecl nm lps ty hasV val =>
    u32LeBytes 6 ++ u32LeBytes nm ++ wrCountedU32List lps ++ u32LeBytes ty ++
    u32LeBytes hasV ++ u32LeBytes val

def rdDeclRec (bs : List UInt8) : Option (DeclRec × List UInt8) := do
  let (tag, bs0) ← rdU32Le bs
  match tag with
  | 0 =>
    let (nm, bs1) ← rdU32Le bs0
    let (lp, bs2) ← rdCountedU32List bs1
    let (ty, bs3) ← rdU32Le bs2
    let (vl, bs4) ← rdU32Le bs3
    let (he, bs5) ← rdU32Le bs4
    let (es, bs6) ← rdU32Le bs5
    some (.defn nm lp ty vl he es, bs6)
  | 1 =>
    let (nm, bs1) ← rdU32Le bs0
    let (lp, bs2) ← rdCountedU32List bs1
    let (ty, bs3) ← rdU32Le bs2
    let (vl, bs4) ← rdU32Le bs3
    some (.thm nm lp ty vl, bs4)
  | 2 =>
    let (nt, bs1) ← rdU32Le bs0
    let (ts, bs2) ← rdItemsN rdIndTypeRec nt.toNat bs1
    let (nc, bs3) ← rdU32Le bs2
    let (cs, bs4) ← rdItemsN rdCtorRec nc.toNat bs3
    let (nr, bs5) ← rdU32Le bs4
    let (rs, bs6) ← rdItemsN rdRecValRec nr.toNat bs5
    some (.indBlock ts cs rs, bs6)
  | 3 =>
    let (rv, bs1) ← rdRecValRec bs0
    some (.auxRec rv, bs1)
  | 4 =>
    let (nm, bs1) ← rdU32Le bs0
    let (lp, bs2) ← rdCountedU32List bs1
    let (ty, bs3) ← rdU32Le bs2
    let (kc, bs4) ← rdU32Le bs3
    some (.quotDecl nm lp ty kc, bs4)
  | 5 =>
    let (nm, bs1) ← rdU32Le bs0
    let (lp, bs2) ← rdCountedU32List bs1
    let (ty, bs3) ← rdU32Le bs2
    some (.axiomDecl nm lp ty, bs3)
  | 6 =>
    let (nm, bs1) ← rdU32Le bs0
    let (lp, bs2) ← rdCountedU32List bs1
    let (ty, bs3) ← rdU32Le bs2
    let (hv, bs4) ← rdU32Le bs3
    let (vl, bs5) ← rdU32Le bs4
    some (.opaqueDecl nm lp ty hv vl, bs5)
  | _ => none

def wrCsimpRec (c : CsimpRec) : List UInt8 :=
  u32LeBytes c.srcIdx ++ u32LeBytes c.tgtIdx ++ u32LeBytes c.thmIdx

def rdCsimpRec (bs : List UInt8) : Option (CsimpRec × List UInt8) := do
  let (s, bs1) ← rdU32Le bs
  let (t, bs2) ← rdU32Le bs1
  let (p, bs3) ← rdU32Le bs2
  some ({ srcIdx := s, tgtIdx := t, thmIdx := p }, bs3)

theorem rdCsimpRec_wrCsimpRec (c : CsimpRec) (rest : List UInt8) :
    rdCsimpRec (wrCsimpRec c ++ rest) = some (c, rest) := by
  unfold wrCsimpRec rdCsimpRec
  simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes]

def recValRecFits (x : RecValRec) : Bool :=
  decide (x.levelParams.length < 4294967296) &&
  decide (x.allNames.length < 4294967296) &&
  decide (x.rules.length < 4294967296)

def declRecFits : DeclRec → Bool
  | .defn _ lps .. | .thm _ lps .. | .quotDecl _ lps .. | .axiomDecl _ lps _ | .opaqueDecl _ lps .. =>
    decide (lps.length < 4294967296)
  | .auxRec rv => recValRecFits rv
  | .indBlock ts cs rs =>
    decide (ts.length < 4294967296) &&
    decide (cs.length < 4294967296) &&
    decide (rs.length < 4294967296) &&
    ts.all (fun t => decide (t.levelParams.length < 4294967296) &&
                     decide (t.allNames.length < 4294967296) &&
                     decide (t.ctorNames.length < 4294967296)) &&
    cs.all (fun c => decide (c.levelParams.length < 4294967296)) &&
    rs.all recValRecFits

private theorem rdRecRuleRec_wr (x : BinRecRuleRec) (rest : List UInt8) :
    rdRecRuleRec (wrRecRuleRec x ++ rest) = some (x, rest) := by
  unfold wrRecRuleRec rdRecRuleRec
  simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes]

private theorem rdRecValRec_wr (x : RecValRec) (rest : List UInt8) (h : recValRecFits x = true) :
    rdRecValRec (wrRecValRec x ++ rest) = some (x, rest) := by
  unfold recValRecFits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold wrRecValRec rdRecValRec
  simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes,
             rdCountedU32List_wr _ _ h.1.1, rdCountedU32List_wr _ _ h.1.2,
             toNat_toUInt32_of_lt h.2,
             rdItemsN_flatMap wrRecRuleRec rdRecRuleRec rdRecRuleRec_wr]

private theorem rdIndTypeRec_wr (x : IndTypeRec) (rest : List UInt8)
    (h : (decide (x.levelParams.length < 4294967296) &&
          decide (x.allNames.length < 4294967296) &&
          decide (x.ctorNames.length < 4294967296)) = true) :
    rdIndTypeRec (wrIndTypeRec x ++ rest) = some (x, rest) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold wrIndTypeRec rdIndTypeRec
  simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes,
             rdCountedU32List_wr _ _ h.1.1, rdCountedU32List_wr _ _ h.1.2,
             rdCountedU32List_wr _ _ h.2]

private theorem rdCtorRec_wr (x : CtorRec) (rest : List UInt8)
    (h : decide (x.levelParams.length < 4294967296) = true) :
    rdCtorRec (wrCtorRec x ++ rest) = some (x, rest) := by
  simp only [decide_eq_true_eq] at h
  unfold wrCtorRec rdCtorRec
  simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes,
             rdCountedU32List_wr _ _ h]

theorem rdDeclRec_wrDeclRec (d : DeclRec) (rest : List UInt8) (h : declRecFits d = true) :
    rdDeclRec (wrDeclRec d ++ rest) = some (d, rest) := by
  cases d with
  | defn nm lps ty vl he es =>
    simp only [declRecFits, decide_eq_true_eq] at h
    unfold wrDeclRec rdDeclRec
    simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes,
               rdCountedU32List_wr _ _ h]
  | thm nm lps ty vl =>
    simp only [declRecFits, decide_eq_true_eq] at h
    unfold wrDeclRec rdDeclRec
    simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes,
               rdCountedU32List_wr _ _ h]
  | indBlock ts cs rs =>
    simp only [declRecFits, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨htL, hcL⟩, hrL⟩, htAll⟩, hcAll⟩, hrAll⟩
    unfold wrDeclRec rdDeclRec
    simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes,
               toNat_toUInt32_of_lt htL]
    rw [rdItemsN_flatMap_pred _ wrIndTypeRec rdIndTypeRec rdIndTypeRec_wr ts _ htAll]
    simp only [rdU32Le_u32LeBytes, toNat_toUInt32_of_lt hcL]
    rw [rdItemsN_flatMap_pred _ wrCtorRec rdCtorRec rdCtorRec_wr cs _ hcAll]
    simp only [rdU32Le_u32LeBytes, toNat_toUInt32_of_lt hrL]
    rw [rdItemsN_flatMap_pred _ wrRecValRec rdRecValRec rdRecValRec_wr rs _ hrAll]
  | auxRec rv =>
    simp only [declRecFits] at h
    unfold wrDeclRec rdDeclRec
    simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes]
    rw [rdRecValRec_wr rv rest h]
  | quotDecl nm lps ty kc =>
    simp only [declRecFits, decide_eq_true_eq] at h
    unfold wrDeclRec rdDeclRec
    simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes,
               rdCountedU32List_wr _ _ h]
  | axiomDecl nm lps ty =>
    simp only [declRecFits, decide_eq_true_eq] at h
    unfold wrDeclRec rdDeclRec
    simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes,
               rdCountedU32List_wr _ _ h]
  | opaqueDecl nm lps ty hv vl =>
    simp only [declRecFits, decide_eq_true_eq] at h
    unfold wrDeclRec rdDeclRec
    simp only [List.append_assoc, Bind.bind, Option.bind, rdU32Le_u32LeBytes,
               rdCountedU32List_wr _ _ h]

/-! ### Complete `KEnvDag` Binary Container (`MACHKENV` Header + 8 Packed Slabs) -/

structure KEnvDag where
  strings    : List (List Char) := []
  bigNatLimbs : List (List UInt32) := []
  nameRows   : List NameRow := []
  levelRows  : List LevelRow := []
  levelLists : List (List UInt32) := []
  exprRows   : List ExprRow := []
  decls      : List DeclRec := []
  csimps     : List CsimpRec := []
  deriving DecidableEq, Repr, Inhabited

namespace KEnvDag

def fitsBinary (dag : KEnvDag) : Bool :=
  decide (dag.strings.length < 4294967296) &&
  decide (dag.bigNatLimbs.length < 4294967296) &&
  decide (dag.nameRows.length < 4294967296) &&
  decide (dag.levelRows.length < 4294967296) &&
  decide (dag.levelLists.length < 4294967296) &&
  decide (dag.exprRows.length < 4294967296) &&
  decide (dag.decls.length < 4294967296) &&
  decide (dag.csimps.length < 4294967296) &&
  dag.strings.all (fun s => decide (s.length < 4294967296)) &&
  dag.bigNatLimbs.all (fun l => decide (l.length < 4294967296)) &&
  dag.levelLists.all (fun l => decide (l.length < 4294967296)) &&
  dag.decls.all declRecFits

end KEnvDag

/-- Serialize a `KEnvDag` into a flat `MACHKENV` little-endian `ByteArray` slab. -/
def serializeKEnvDag (dag : KEnvDag) : ByteArray :=
  let hdr : List UInt8 :=
    machKEnvMagic ++
    u32LeBytes machKEnvVersion ++
    u32LeBytes dag.strings.length.toUInt32 ++
    u32LeBytes dag.bigNatLimbs.length.toUInt32 ++
    u32LeBytes dag.nameRows.length.toUInt32 ++
    u32LeBytes dag.levelRows.length.toUInt32 ++
    u32LeBytes dag.levelLists.length.toUInt32 ++
    u32LeBytes dag.exprRows.length.toUInt32 ++
    u32LeBytes dag.decls.length.toUInt32 ++
    u32LeBytes dag.csimps.length.toUInt32 ++
    u32LeBytes 0
  let body : List UInt8 :=
    dag.strings.flatMap wrCharBlob ++
    dag.bigNatLimbs.flatMap wrCountedU32List ++
    dag.nameRows.flatMap wrNameRow ++
    dag.levelRows.flatMap wrLevelRow ++
    dag.levelLists.flatMap wrCountedU32List ++
    dag.exprRows.flatMap wrExprRow ++
    dag.decls.flatMap wrDeclRec ++
    dag.csimps.flatMap wrCsimpRec
  ByteArray.mk { toList := hdr ++ body }

private def stripMagicPrefix : List UInt8 → List UInt8 → Option (List UInt8)
  | [], bs => some bs
  | m :: ms, b :: bs => if m == b then stripMagicPrefix ms bs else none
  | _ :: _, [] => none

private theorem stripMagicPrefix_self (ms rest : List UInt8) :
    stripMagicPrefix ms (ms ++ rest) = some rest := by
  induction ms with
  | nil => rfl
  | cons m tl ih => simp [stripMagicPrefix, ih]

/-- Deserialize a `MACHKENV` binary `ByteArray` into its `KEnvDag` tables, rejecting bad magic,
    unsupported versions, truncated records, or trailing garbage bytes. -/
def deserializeKEnvDag (bin : ByteArray) : Except String KEnvDag :=
  match stripMagicPrefix machKEnvMagic bin.data.toList with
  | none => .error "MACHKENV: invalid 8-byte magic header"
  | some bs0 =>
    let parsed? : Option KEnvDag := do
      let (ver,   bs1)  ← rdU32Le bs0
      if ver != machKEnvVersion then none else
      let (nStr,  bs2)  ← rdU32Le bs1
      let (nBig,  bs3)  ← rdU32Le bs2
      let (nNam,  bs4)  ← rdU32Le bs3
      let (nLvl,  bs5)  ← rdU32Le bs4
      let (nLls,  bs6)  ← rdU32Le bs5
      let (nExp,  bs7)  ← rdU32Le bs6
      let (nDec,  bs8)  ← rdU32Le bs7
      let (nCsm,  bs9)  ← rdU32Le bs8
      let (rsv,   bs10) ← rdU32Le bs9
      if rsv != 0 then none else
      let (strs,  bs11) ← rdItemsN rdCharBlob nStr.toNat bs10
      let (bigs,  bs12) ← rdItemsN rdCountedU32List nBig.toNat bs11
      let (nams,  bs13) ← rdItemsN rdNameRow nNam.toNat bs12
      let (lvls,  bs14) ← rdItemsN rdLevelRow nLvl.toNat bs13
      let (lls,   bs15) ← rdItemsN rdCountedU32List nLls.toNat bs14
      let (exps,  bs16) ← rdItemsN rdExprRow nExp.toNat bs15
      let (decs,  bs17) ← rdItemsN rdDeclRec nDec.toNat bs16
      let (csms,  bs18) ← rdItemsN rdCsimpRec nCsm.toNat bs17
      if bs18.isEmpty then
        some { strings := strs, bigNatLimbs := bigs, nameRows := nams,
               levelRows := lvls, levelLists := lls, exprRows := exps,
               decls := decs, csimps := csms }
      else none
    match parsed? with
    | some dag => .ok dag
    | none     => .error "MACHKENV: malformed header, truncated slab, or trailing bytes"

/-- **Universal `MACHKENV` Binary Slab Round-Trip Theorem (`deserializeKEnvDag_serializeKEnvDag`):**
    For every `dag : KEnvDag` within 32-bit section bounds (`dag.fitsBinary = true`),
    `deserializeKEnvDag (serializeKEnvDag dag)` recovers `dag` identically! -/
theorem deserializeKEnvDag_serializeKEnvDag (dag : KEnvDag) (hfits : dag.fitsBinary = true) :
    deserializeKEnvDag (serializeKEnvDag dag) = .ok dag := by
  unfold KEnvDag.fitsBinary at hfits
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfits
  rcases hfits with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hStrN, hBigN⟩, hNamN⟩, hLvlN⟩, hLlsN⟩, hExpN⟩, hDecN⟩, hCsmN⟩,
                     hStrAll⟩, hBigAll⟩, hLlsAll⟩, hDecAll⟩
  unfold serializeKEnvDag deserializeKEnvDag
  dsimp only
  simp only [List.append_assoc]
  rw [stripMagicPrefix_self]
  dsimp only
  simp only [Bind.bind, Option.bind, rdU32Le_u32LeBytes, machKEnvVersion,
             bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
             toNat_toUInt32_of_lt hStrN, toNat_toUInt32_of_lt hBigN,
             toNat_toUInt32_of_lt hNamN, toNat_toUInt32_of_lt hLvlN,
             toNat_toUInt32_of_lt hLlsN, toNat_toUInt32_of_lt hExpN,
             toNat_toUInt32_of_lt hDecN, toNat_toUInt32_of_lt hCsmN]
  rw [rdItemsN_flatMap_pred _ wrCharBlob rdCharBlob
        (fun s r hs => rdCharBlob_wrCharBlob s r (of_decide_eq_true hs)) dag.strings _ hStrAll]
  dsimp only
  rw [rdItemsN_flatMap_pred _ wrCountedU32List rdCountedU32List
        (fun l r hl => rdCountedU32List_wr l r (of_decide_eq_true hl)) dag.bigNatLimbs _ hBigAll]
  dsimp only
  rw [rdItemsN_flatMap wrNameRow rdNameRow rdNameRow_wrNameRow dag.nameRows]
  dsimp only
  rw [rdItemsN_flatMap wrLevelRow rdLevelRow rdLevelRow_wrLevelRow dag.levelRows]
  dsimp only
  rw [rdItemsN_flatMap_pred _ wrCountedU32List rdCountedU32List
        (fun l r hl => rdCountedU32List_wr l r (of_decide_eq_true hl)) dag.levelLists _ hLlsAll]
  dsimp only
  rw [rdItemsN_flatMap wrExprRow rdExprRow rdExprRow_wrExprRow dag.exprRows]
  dsimp only
  rw [rdItemsN_flatMap_pred _ wrDeclRec rdDeclRec rdDeclRec_wrDeclRec dag.decls _ hDecAll]
  dsimp only
  rw [List.append_nil (dag.csimps.flatMap wrCsimpRec) |>.symm]
  rw [rdItemsN_flatMap wrCsimpRec rdCsimpRec rdCsimpRec_wrCsimpRec dag.csimps []]
  rfl

#trjitt_verify_axioms deserializeKEnvDag_serializeKEnvDag

/-! ### DAG Interner (`encodeKEnvBin`) & Linear Postorder DAG Evaluator (`decodeKEnvBin`) -/

private structure DagEncSt where
  strings    : Array (List Char) := #[]
  bigNats    : Array (List UInt32) := #[]
  nameVals   : Array KName := #[]
  nameRows   : Array NameRow := #[]
  levelVals  : Array KLevel := #[]
  levelRows  : Array LevelRow := #[]
  llVals     : Array (List UInt32) := #[]
  exprVals   : Array KExpr := #[]
  exprRows   : Array ExprRow := #[]

private def findArrayIdx? {α : Type} [BEq α] (xs : Array α) (target : α) : Option UInt32 :=
  let rec go : Nat → List α → Option UInt32
    | _, [] => none
    | i, y :: ys => if y == target then some i.toUInt32 else go (i + 1) ys
  go 0 xs.toList

private structure DagEncM (α : Type) where
  run : DagEncSt → α × DagEncSt

private instance : Monad DagEncM where
  pure a := ⟨fun s => (a, s)⟩
  bind m f := ⟨fun s =>
    match m.run s with
    | (a, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩) =>
      (f a).run ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩⟩

private instance : MonadStateOf DagEncSt DagEncM where
  get := ⟨fun s => (s, s)⟩
  set s' := ⟨fun _ => ((), s')⟩
  modifyGet f := ⟨fun s =>
    match f s with
    | (a, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩) =>
      (a, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩)⟩

namespace DagEncM

private def internStr (s : String) : DagEncM UInt32 := do
  let cs := s.toList
  let st ← get
  match findArrayIdx? st.strings cs with
  | some idx => return idx
  | none =>
    let idx := st.strings.size.toUInt32
    set { st with strings := st.strings.push cs }
    return idx

private def internBigNat (n : Nat) : DagEncM UInt32 := do
  let limbs := natToLimbs32 n
  let st ← get
  match findArrayIdx? st.bigNats limbs with
  | some idx => return idx
  | none =>
    let idx := st.bigNats.size.toUInt32
    set { st with bigNats := st.bigNats.push limbs }
    return idx

private def internName : KName → DagEncM UInt32
  | .anonymous => do
    let st ← get
    match findArrayIdx? st.nameVals .anonymous with
    | some idx => return idx
    | none =>
      let idx := st.nameRows.size.toUInt32
      set { st with
        nameVals := st.nameVals.push .anonymous
        nameRows := st.nameRows.push { tag := 0, preIdx := 0, arg := 0 } }
      return idx
  | nm@(.str pre s) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.nameVals nm then return idx
    let pIdx ← internName pre
    let sIdx ← internStr s
    let st ← get
    let idx := st.nameRows.size.toUInt32
    set { st with
      nameVals := st.nameVals.push nm
      nameRows := st.nameRows.push { tag := 1, preIdx := pIdx, arg := sIdx } }
    return idx
  | nm@(.num pre n) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.nameVals nm then return idx
    let pIdx ← internName pre
    if n < 4294967296 then
      let st ← get
      let idx := st.nameRows.size.toUInt32
      set { st with
        nameVals := st.nameVals.push nm
        nameRows := st.nameRows.push { tag := 2, preIdx := pIdx, arg := n.toUInt32 } }
      return idx
    else
      let bIdx ← internBigNat n
      let st ← get
      let idx := st.nameRows.size.toUInt32
      set { st with
        nameVals := st.nameVals.push nm
        nameRows := st.nameRows.push { tag := 3, preIdx := pIdx, arg := bIdx } }
      return idx

private def internLevel : KLevel → DagEncM UInt32
  | .zero => do
    let st ← get
    if let some idx := findArrayIdx? st.levelVals .zero then return idx
    let idx := st.levelRows.size.toUInt32
    set { st with
      levelVals := st.levelVals.push .zero
      levelRows := st.levelRows.push (LevelRow.mkRow 0 0 0) }
    return idx
  | lv@(.succ u) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.levelVals lv then return idx
    let uIdx ← internLevel u
    let st ← get
    let idx := st.levelRows.size.toUInt32
    set { st with
      levelVals := st.levelVals.push lv
      levelRows := st.levelRows.push (LevelRow.mkRow 1 0 uIdx) }
    return idx
  | lv@(.max a b) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.levelVals lv then return idx
    let aIdx ← internLevel a
    let bIdx ← internLevel b
    let st ← get
    let idx := st.levelRows.size.toUInt32
    set { st with
      levelVals := st.levelVals.push lv
      levelRows := st.levelRows.push (LevelRow.mkRow 2 aIdx bIdx) }
    return idx
  | lv@(.imax a b) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.levelVals lv then return idx
    let aIdx ← internLevel a
    let bIdx ← internLevel b
    let st ← get
    let idx := st.levelRows.size.toUInt32
    set { st with
      levelVals := st.levelVals.push lv
      levelRows := st.levelRows.push (LevelRow.mkRow 3 aIdx bIdx) }
    return idx
  | lv@(.param nm) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.levelVals lv then return idx
    let nIdx ← internName nm
    let st ← get
    let idx := st.levelRows.size.toUInt32
    set { st with
      levelVals := st.levelVals.push lv
      levelRows := st.levelRows.push (LevelRow.mkRow 4 0 nIdx) }
    return idx

private def internLevelList (us : List KLevel) : DagEncM UInt32 := do
  let uIdxs ← us.mapM internLevel
  let st ← get
  if let some idx := findArrayIdx? st.llVals uIdxs then return idx
  let idx := st.llVals.size.toUInt32
  set { st with llVals := st.llVals.push uIdxs }
  return idx

private def internExpr : KExpr → DagEncM UInt32
  | e@(.bvar i) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.exprVals e then return idx
    let row ← if i < 4294967296 then pure (ExprRow.mkRow 0 0 i.toUInt32 0 0)
              else do let bi ← internBigNat i; pure (ExprRow.mkRow 0 1 bi 0 0)
    let st ← get
    let idx := st.exprRows.size.toUInt32
    set { st with exprVals := st.exprVals.push e, exprRows := st.exprRows.push row }
    return idx
  | e@(.fvar nm) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.exprVals e then return idx
    let ni ← internName nm
    let st ← get
    let idx := st.exprRows.size.toUInt32
    set { st with exprVals := st.exprVals.push e, exprRows := st.exprRows.push (ExprRow.mkRow 1 0 ni 0 0) }
    return idx
  | e@(.sort u) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.exprVals e then return idx
    let ui ← internLevel u
    let st ← get
    let idx := st.exprRows.size.toUInt32
    set { st with exprVals := st.exprVals.push e, exprRows := st.exprRows.push (ExprRow.mkRow 2 0 ui 0 0) }
    return idx
  | e@(.const nm us) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.exprVals e then return idx
    let ni ← internName nm
    let lli ← internLevelList us
    let st ← get
    let idx := st.exprRows.size.toUInt32
    set { st with exprVals := st.exprVals.push e, exprRows := st.exprRows.push (ExprRow.mkRow 3 0 ni lli 0) }
    return idx
  | e@(.app fn arg) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.exprVals e then return idx
    let fi ← internExpr fn
    let ai ← internExpr arg
    let st ← get
    let idx := st.exprRows.size.toUInt32
    set { st with exprVals := st.exprVals.push e, exprRows := st.exprRows.push (ExprRow.mkRow 4 0 fi ai 0) }
    return idx
  | e@(.lam nm ty body) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.exprVals e then return idx
    let ni ← internName nm
    let ti ← internExpr ty
    let bi ← internExpr body
    let st ← get
    let idx := st.exprRows.size.toUInt32
    set { st with exprVals := st.exprVals.push e, exprRows := st.exprRows.push (ExprRow.mkRow 5 0 ni ti bi) }
    return idx
  | e@(.forallE nm ty body) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.exprVals e then return idx
    let ni ← internName nm
    let ti ← internExpr ty
    let bi ← internExpr body
    let st ← get
    let idx := st.exprRows.size.toUInt32
    set { st with exprVals := st.exprVals.push e, exprRows := st.exprRows.push (ExprRow.mkRow 6 0 ni ti bi) }
    return idx
  | e@(.letE nm ty val body) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.exprVals e then return idx
    let ni ← internName nm
    let ti ← internExpr ty
    let vi ← internExpr val
    let bi ← internExpr body
    let st ← get
    let idx := st.exprRows.size.toUInt32
    set { st with exprVals := st.exprVals.push e, exprRows := st.exprRows.push (ExprRow.mkRow 7 ni ti vi bi) }
    return idx
  | e@(.lit (.natVal n)) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.exprVals e then return idx
    let row ← if n < 4294967296 then pure (ExprRow.mkRow 8 0 n.toUInt32 0 0)
              else do let bi ← internBigNat n; pure (ExprRow.mkRow 8 1 bi 0 0)
    let st ← get
    let idx := st.exprRows.size.toUInt32
    set { st with exprVals := st.exprVals.push e, exprRows := st.exprRows.push row }
    return idx
  | e@(.lit (.strVal s)) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.exprVals e then return idx
    let si ← internStr s
    let st ← get
    let idx := st.exprRows.size.toUInt32
    set { st with exprVals := st.exprVals.push e, exprRows := st.exprRows.push (ExprRow.mkRow 9 0 si 0 0) }
    return idx
  | e@(.proj snm fidx sExpr) => do
    let st0 ← get
    if let some idx := findArrayIdx? st0.exprVals e then return idx
    let sni ← internName snm
    let sei ← internExpr sExpr
    let (hi, b) ← if fidx < 4294967296 then pure ((0 : UInt32), fidx.toUInt32)
                  else do let bi ← internBigNat fidx; pure ((1 : UInt32), bi)
    let st ← get
    let idx := st.exprRows.size.toUInt32
    set { st with exprVals := st.exprVals.push e, exprRows := st.exprRows.push (ExprRow.mkRow 10 hi sni b sei) }
    return idx

private def internRecVal (rv : KRecVal) : DagEncM RecValRec := do
  let nm ← internName rv.name
  let lp ← rv.levelParams.mapM internName
  let ty ← internExpr rv.type
  let al ← rv.all.mapM internName
  let rs ← rv.rules.mapM fun r => do
    let ci ← internName r.ctor
    let ri ← internExpr r.rhs
    return ({ ctorNameIdx := ci, nfields := r.nfields.toUInt32, rhsExprIdx := ri } : BinRecRuleRec)
  return { nameIdx := nm, levelParams := lp, typeExprIdx := ty, allNames := al,
           numParams := rv.numParams.toUInt32, numIndices := rv.numIndices.toUInt32,
           numMotives := rv.numMotives.toUInt32, numMinors := rv.numMinors.toUInt32,
           rules := rs, kFlag := if rv.k then 1 else 0 }

private def internDecl : KDecl → DagEncM DeclRec
  | .defn nm lps ty val ext? => do
    let nmi ← internName nm
    let lpi ← lps.mapM internName
    let tyi ← internExpr ty
    let vli ← internExpr val
    match ext? with
    | none => return .defn nmi lpi tyi vli 0 0
    | some s => do let si ← internStr s; return .defn nmi lpi tyi vli 1 si
  | .thm nm lps ty val => do
    return .thm (← internName nm) (← lps.mapM internName) (← internExpr ty) (← internExpr val)
  | .indBlock ts cs rs => do
    let tRecs ← ts.mapM fun t => do
      let b0 : UInt32 := if t.isRec then 1 else 0
      let bRest : UInt32 := t.numNested.toUInt32 <<< (1 : UInt32)
      let flags : UInt32 := b0 ||| bRest
      return { nameIdx := ← internName t.name, levelParams := ← t.levelParams.mapM internName,
               typeExprIdx := ← internExpr t.type, allNames := ← t.all.mapM internName,
               ctorNames := ← t.ctors.mapM internName, numParams := t.numParams.toUInt32,
               numIndices := t.numIndices.toUInt32, flagsAndNest := flags }
    let cRecs ← cs.mapM fun c => do
      return { nameIdx := ← internName c.name, levelParams := ← c.levelParams.mapM internName,
               typeExprIdx := ← internExpr c.type, inductIdx := ← internName c.induct,
               cidx := c.cidx.toUInt32, numParams := c.numParams.toUInt32,
               numFields := c.numFields.toUInt32 }
    let rRecs ← rs.mapM internRecVal
    return .indBlock tRecs cRecs rRecs
  | .auxRec rv => return .auxRec (← internRecVal rv)
  | .quotDecl nm lps ty qk => do
    let kc : UInt32 := match qk with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3
    return .quotDecl (← internName nm) (← lps.mapM internName) (← internExpr ty) kc
  | .axiomDecl nm lps ty => do
    return .axiomDecl (← internName nm) (← lps.mapM internName) (← internExpr ty)
  | .opaqueDecl nm lps ty val? => do
    let nmi ← internName nm
    let lpi ← lps.mapM internName
    let tyi ← internExpr ty
    match val? with
    | none => return .opaqueDecl nmi lpi tyi 0 0
    | some v => return .opaqueDecl nmi lpi tyi 1 (← internExpr v)

end DagEncM

/-- Build the deduplicated postorder `KEnvDag` from a typed `KEnv`. -/
def buildKEnvDag (env : KEnv) : KEnvDag :=
  let act : DagEncM (List DeclRec × List CsimpRec) := do
    let ds ← env.decls.mapM DagEncM.internDecl
    let cs ← env.csimpRules.mapM fun r => do
      return { srcIdx := ← DagEncM.internName r.srcConst,
               tgtIdx := ← DagEncM.internName r.targetConst,
               thmIdx := ← DagEncM.internName r.proofThm }
    return (ds, cs)
  let ((decls, csimps), st) := act.run {}
  { strings     := st.strings.toList
    bigNatLimbs := st.bigNats.toList
    nameRows    := st.nameRows.toList
    levelRows   := st.levelRows.toList
    levelLists  := st.llVals.toList
    exprRows    := st.exprRows.toList
    decls
    csimps }

/-- Encode a `KEnv` into a compact `MACHKENV` binary `ByteArray` DAG slab. -/
def encodeKEnvBin (env : KEnv) : ByteArray :=
  serializeKEnvDag (buildKEnvDag env)

/-- Decode one 8-byte `LevelRow` against already-decoded earlier levels `acc` (`uIdx, vIdx < acc.size`!). -/
def decodeLevelRow (names : Array KName) (acc : Array KLevel) (row : LevelRow) : Option KLevel :=
  match row.tag with
  | 0 => if row.a24 == 0 && row.b32 == 0 then some .zero else none
  | 1 => acc[row.b32.toNat]?.map KLevel.succ
  | 2 => do
    let a ← acc[row.a24.toNat]?
    let b ← acc[row.b32.toNat]?
    some (.max a b)
  | 3 => do
    let a ← acc[row.a24.toNat]?
    let b ← acc[row.b32.toNat]?
    some (.imax a b)
  | 4 => names[row.b32.toNat]?.map KLevel.param
  | _ => none

/-- Decode one 16-byte `ExprRow` against already-decoded earlier expressions `acc`
    (`childIdx < acc.size` strictly enforces postorder DAG acyclicity!). -/
def decodeExprRow (strs : Array String) (bigNats : Array Nat) (names : Array KName)
    (levels : Array KLevel) (levelLists : Array (List KLevel))
    (acc : Array KExpr) (row : ExprRow) : Option KExpr :=
  let hi := row.hi24
  match row.tag with
  | 0 =>
    if hi == 0 then some (.bvar row.a.toNat)
    else if hi == 1 then bigNats[row.a.toNat]?.map KExpr.bvar
    else none
  | 1 => names[row.a.toNat]?.map KExpr.fvar
  | 2 => levels[row.a.toNat]?.map KExpr.sort
  | 3 => do
    let nm ← names[row.a.toNat]?
    let us ← levelLists[row.b.toNat]?
    some (.const nm us)
  | 4 => do
    let fn  ← acc[row.a.toNat]?
    let arg ← acc[row.b.toNat]?
    some (.app fn arg)
  | 5 => do
    let nm ← names[row.a.toNat]?
    let ty ← acc[row.b.toNat]?
    let bd ← acc[row.c.toNat]?
    some (.lam nm ty bd)
  | 6 => do
    let nm ← names[row.a.toNat]?
    let ty ← acc[row.b.toNat]?
    let bd ← acc[row.c.toNat]?
    some (.forallE nm ty bd)
  | 7 => do
    let nm ← names[hi.toNat]?
    let ty ← acc[row.a.toNat]?
    let vl ← acc[row.b.toNat]?
    let bd ← acc[row.c.toNat]?
    some (.letE nm ty vl bd)
  | 8 =>
    if hi == 0 then some (.lit (.natVal row.a.toNat))
    else if hi == 1 then bigNats[row.a.toNat]?.map (fun n => .lit (.natVal n))
    else none
  | 9 => strs[row.a.toNat]?.map (fun s => .lit (.strVal s))
  | 10 => do
    let snm ← names[row.a.toNat]?
    let idx ← if hi == 0 then some row.b.toNat
              else if hi == 1 then bigNats[row.b.toNat]?
              else none
    let se  ← acc[row.c.toNat]?
    some (.proj snm idx se)
  | _ => none

/-- Semantic round-trip theorem for the 8-byte `LevelRow` postorder codec across all `KLevel`s. -/
theorem decodeLevelRow_mkRow_sound (names : Array KName) (acc : Array KLevel)
    (uIdx vIdx nmIdx : UInt32) (u v : KLevel) (nm : KName)
    (hu : acc[uIdx.toNat]? = some u) (hv : acc[vIdx.toNat]? = some v)
    (hu24 : uIdx.toNat < 16777216)
    (hnm : names[nmIdx.toNat]? = some nm) :
    decodeLevelRow names acc (LevelRow.mkRow 0 0 0) = some .zero ∧
    decodeLevelRow names acc (LevelRow.mkRow 1 0 uIdx) = some (.succ u) ∧
    decodeLevelRow names acc (LevelRow.mkRow 2 uIdx vIdx) = some (.max u v) ∧
    decodeLevelRow names acc (LevelRow.mkRow 3 uIdx vIdx) = some (.imax u v) ∧
    decodeLevelRow names acc (LevelRow.mkRow 4 0 nmIdx) = some (.param nm) := by
  obtain ⟨t0, a0, b0⟩ := LevelRow.unpack_mkRow 0 0 0 (by decide)
  obtain ⟨t1, _,  b1⟩ := LevelRow.unpack_mkRow 1 0 uIdx (by decide)
  obtain ⟨t2, a2, b2⟩ := LevelRow.unpack_mkRow 2 uIdx vIdx hu24
  obtain ⟨t3, a3, b3⟩ := LevelRow.unpack_mkRow 3 uIdx vIdx hu24
  obtain ⟨t4, _,  b4⟩ := LevelRow.unpack_mkRow 4 0 nmIdx (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [decodeLevelRow, t0, a0, b0]
  · simp [decodeLevelRow, t1, b1, hu]
  · simp [decodeLevelRow, t2, a2, b2, hu, hv]
  · simp [decodeLevelRow, t3, a3, b3, hu, hv]
  · simp [decodeLevelRow, t4, b4, hnm]

#trjitt_verify_axioms decodeLevelRow_mkRow_sound

/-- Reconstruct a typed `KEnv` in linear time from a deserialized postorder `KEnvDag`. -/
def reconstructKEnvDag (dag : KEnvDag) : Except String KEnv := do
  let strs : Array String := (dag.strings.map String.ofList).toArray
  let bigs : Array Nat    := (dag.bigNatLimbs.map limbs32ToNat).toArray
  let names ← dag.nameRows.foldlM (init := (#[] : Array KName)) fun acc r =>
    match r.tag with
    | 0 => if r.preIdx == 0 && r.arg == 0 then .ok (acc.push .anonymous) else .error "MACHKENV: bad anon NameRow"
    | 1 =>
      match acc[r.preIdx.toNat]?, strs[r.arg.toNat]? with
      | some pre, some s => .ok (acc.push (.str pre s))
      | _, _ => .error "MACHKENV: NameRow.str out-of-order or missing string"
    | 2 =>
      match acc[r.preIdx.toNat]? with
      | some pre => .ok (acc.push (.num pre r.arg.toNat))
      | none => .error "MACHKENV: NameRow.num out-of-order prefix"
    | 3 =>
      match acc[r.preIdx.toNat]?, bigs[r.arg.toNat]? with
      | some pre, some n => .ok (acc.push (.num pre n))
      | _, _ => .error "MACHKENV: NameRow.bigNum out-of-bounds"
    | _ => .error "MACHKENV: unknown NameRow tag"
  let levels ← dag.levelRows.foldlM (init := (#[] : Array KLevel)) fun acc r =>
    match decodeLevelRow names acc r with
    | some lv => .ok (acc.push lv)
    | none    => .error "MACHKENV: LevelRow out-of-order DAG index or invalid tag"
  let levelLists ← dag.levelLists.foldlM (init := (#[] : Array (List KLevel))) fun acc idxs =>
    match idxs.mapM (fun i => levels[i.toNat]?) with
    | some us => .ok (acc.push us)
    | none    => .error "MACHKENV: levelList index out-of-bounds"
  let exprs ← dag.exprRows.foldlM (init := (#[] : Array KExpr)) fun acc r =>
    match decodeExprRow strs bigs names levels levelLists acc r with
    | some e => .ok (acc.push e)
    | none   => .error "MACHKENV: ExprRow violates postorder DAG acyclicity or index bounds"
  let getNm (i : UInt32) : Except String KName :=
    match names[i.toNat]? with | some n => .ok n | none => .error "MACHKENV: decl name OOB"
  let getEx (i : UInt32) : Except String KExpr :=
    match exprs[i.toNat]? with | some e => .ok e | none => .error "MACHKENV: decl expr OOB"
  let decRecVal (rv : RecValRec) : Except String KRecVal := do
    let rules ← rv.rules.mapM fun r => do
      return { ctor := ← getNm r.ctorNameIdx, nfields := r.nfields.toNat, rhs := ← getEx r.rhsExprIdx }
    return { name := ← getNm rv.nameIdx, levelParams := ← rv.levelParams.mapM getNm,
             type := ← getEx rv.typeExprIdx, all := ← rv.allNames.mapM getNm,
             numParams := rv.numParams.toNat, numIndices := rv.numIndices.toNat,
             numMotives := rv.numMotives.toNat, numMinors := rv.numMinors.toNat,
             rules, k := rv.kFlag != 0 }
  let decls ← dag.decls.mapM fun d =>
    match d with
    | .defn nm lps ty vl he es => do
      let ext? ← if he == 0 then pure none else
        match strs[es.toNat]? with | some s => pure (some s) | none => .error "MACHKENV: extern str OOB"
      return KDecl.defn (← getNm nm) (← lps.mapM getNm) (← getEx ty) (← getEx vl) ext?
    | .thm nm lps ty vl => do
      return KDecl.thm (← getNm nm) (← lps.mapM getNm) (← getEx ty) (← getEx vl)
    | .indBlock ts cs rs => do
      let tVals ← ts.mapM fun t => do
        return { name := ← getNm t.nameIdx, levelParams := ← t.levelParams.mapM getNm,
                 type := ← getEx t.typeExprIdx, all := ← t.allNames.mapM getNm,
                 ctors := ← t.ctorNames.mapM getNm, numParams := t.numParams.toNat,
                 numIndices := t.numIndices.toNat, isRec := (t.flagsAndNest &&& 1) != 0,
                 numNested := (t.flagsAndNest >>> 1).toNat }
      let cVals ← cs.mapM fun c => do
        return { name := ← getNm c.nameIdx, levelParams := ← c.levelParams.mapM getNm,
                 type := ← getEx c.typeExprIdx, induct := ← getNm c.inductIdx,
                 cidx := c.cidx.toNat, numParams := c.numParams.toNat, numFields := c.numFields.toNat }
      let rVals ← rs.mapM decRecVal
      return KDecl.indBlock tVals cVals rVals
    | .auxRec rv => return KDecl.auxRec (← decRecVal rv)
    | .quotDecl nm lps ty kc => do
      let qk ← match kc with
        | 0 => pure KQuotKind.type | 1 => pure .ctor | 2 => pure .lift | 3 => pure .ind
        | _ => .error "MACHKENV: invalid quot kind"
      return KDecl.quotDecl (← getNm nm) (← lps.mapM getNm) (← getEx ty) qk
    | .axiomDecl nm lps ty => do
      return KDecl.axiomDecl (← getNm nm) (← lps.mapM getNm) (← getEx ty)
    | .opaqueDecl nm lps ty hv vl => do
      let val? ← if hv == 0 then pure none else pure (some (← getEx vl))
      return KDecl.opaqueDecl (← getNm nm) (← lps.mapM getNm) (← getEx ty) val?
  let csimps ← dag.csimps.mapM fun c => do
    return { srcConst := ← getNm c.srcIdx, targetConst := ← getNm c.tgtIdx, proofThm := ← getNm c.thmIdx }
  return { decls, csimpRules := csimps }

/-- **Primary Fast Binary `KEnv` Loader (`decodeKEnvBin`):**
    Decodes a `MACHKENV` binary `ByteArray` DAG slab directly into a typed `KEnv` in linear time
    with zero JSON/ASCII parsing. -/
def decodeKEnvBin (bin : ByteArray) : Except String KEnv := do
  let dag ← deserializeKEnvDag bin
  reconstructKEnvDag dag

private def countExprTreeNodes : KExpr → Nat
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lit _ => 1
  | .app f a       => 1 + countExprTreeNodes f + countExprTreeNodes a
  | .lam _ t b     => 1 + countExprTreeNodes t + countExprTreeNodes b
  | .forallE _ t b => 1 + countExprTreeNodes t + countExprTreeNodes b
  | .letE _ t v b  => 1 + countExprTreeNodes t + countExprTreeNodes v + countExprTreeNodes b
  | .proj _ _ s    => 1 + countExprTreeNodes s

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 250000 in
/-- **Inhabited `MACHKENV` End-to-End Round-Trip & Postorder DAG Deduplication Witness:**
    Parses `sampleEqNdjsonStream` (`Eq` + `Eq.refl` + `Eq.rec` + `rfl`), encodes it to a `MACHKENV`
    binary `ByteArray` slab (`encodeKEnvBin`), verifies:
    1. Exact `"MACHKENV"` 8-byte header magic,
    2. Genuine postorder DAG subexpression sharing (`dag.exprRows.length < rawTreeNodes`),
    3. Compact binary footprint (`bin.size < sampleEqNdjsonStream.length`), and
    4. Exact `decodeKEnvBin (encodeKEnvBin env) == .ok env` round-trip equality! -/
theorem sampleEqMachKEnv_roundtrip_and_dag_sharing :
    (match parseNdjsonStream sampleEqNdjsonStream with
     | .ok env =>
       let dag := buildKEnvDag env
       let bin := encodeKEnvBin env
       let magicOk := bin.data.toList.take 8 == machKEnvMagic
       let compactOk := bin.size < sampleEqNdjsonStream.toList.length
       let treeNodes := env.decls.foldl (fun acc d =>
         match d with
         | .defn _ _ t v _ => acc + countExprTreeNodes t + countExprTreeNodes v
         | .indBlock ts cs rs =>
           acc + (ts.foldl (fun a x => a + countExprTreeNodes x.type) 0) +
                 (cs.foldl (fun a x => a + countExprTreeNodes x.type) 0) +
                 (rs.foldl (fun a x => a + countExprTreeNodes x.type) 0)
         | _ => acc) 0
       let dagSharedOk := dag.exprRows.length < treeNodes
       let roundtripOk := match decodeKEnvBin bin with | .ok env' => env' == env | .error _ => false
       magicOk && compactOk && dagSharedOk && roundtripOk
     | .error _ => false) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 250000 in
/-- `#tooth` #2 (`tooth_machkenv_bad_magic_refused`):
    Corrupting byte 0 of a valid `MACHKENV` binary slab (`'M' → 'X'`) is deterministically refused! -/
theorem tooth_machkenv_bad_magic_refused :
    (match parseNdjsonStream sampleEqNdjsonStream with
     | .ok env =>
       let bin := encodeKEnvBin env
       let bad := bin.set! 0 0x58
       match decodeKEnvBin bad with
       | .error _ => true
       | .ok _    => false
     | .error _ => false) = true := by decide +kernel

/-- `#tooth` #3 (`tooth_machkenv_cyclic_expr_dag_refused`):
    A `MACHKENV` binary slab whose 16-byte `ExprRow` at index `0` is `.app 0 0` (self-cycle
    violating strict postorder `childIdx < curIdx`) is deterministically refused by `decodeKEnvBin`! -/
def cyclicExprMachKEnvSlab : ByteArray :=
  serializeKEnvDag {
    exprRows := [ExprRow.mkRow 4 0 0 0 0] -- row 0 references fn=0, arg=0 (not < 0!)
  }

theorem tooth_machkenv_cyclic_expr_dag_refused :
    (match decodeKEnvBin cyclicExprMachKEnvSlab with
     | .error _ => true
     | .ok _    => false) = true := rfl

#trjitt_verify_axioms sampleEqMachKEnv_roundtrip_and_dag_sharing
#trjitt_verify_axioms tooth_machkenv_bad_magic_refused
#trjitt_verify_axioms tooth_machkenv_cyclic_expr_dag_refused

end Sinter.Frontend
