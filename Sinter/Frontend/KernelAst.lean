/- SPDX-License-Identifier: AGPL-3.0-only -/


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

/-- Pure implementations exported by Init for early string primitives.
These are also dependencies of the lazy loader. The operational eraser
checks the source and implementation telescopes before choosing a body. -/
def stringImplementation? : KName → Option KName
  | .str (.str (.str .anonymous "String") "Internal") op =>
    if ["isPrefixOf","posOf","offsetOfPos","foldl","any","isEmpty","pushn"].contains op then
      some (.mkStr3 "String" "Internal" (op ++ "Impl"))
    else if ["get","atEnd","next","extract"].contains op then
      some (.str (.mkStr3 "String" "Pos" "Raw") op)
    else none
  | _ => none

/-- Extra dependencies of the eraser shared by the two lazy decoders. -/
def loweringDependency? (n : KName) : Option KName :=
  if n == .mkStr3 "Std" "HashMap" "instForInProdOfMonad" then
    some (.mkStr3 "Std" "HashMap" "toArray")
  else if n == .mkStr2 "List" "mergeSort" then
    some (.str (.mkStr3 "List" "MergeSort" "Internal") "mergeSortTR₂")
  else n.stringImplementation?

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

end Sinter.Frontend
