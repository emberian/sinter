/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.TypedCore

/-!
# Open values and computational conversion of exported Lean terms

The source is a checked export with the standard Init constants. As in
`CicErasureSim`, typing and validity of the input declarations are upstream.
`CicDefEq` presents the computational fragment we use, independently of
the machine, its fuel, or its readback. A failed comparison is inconclusive.
-/

set_option autoImplicit false
namespace Sinter.Jit
open Frontend

namespace Term

def nat (x : Nat) : KExpr := .lit (.natVal x)
def bool (x : Bool) : KExpr :=
  .const (.mkStr2 "Bool" (if x then "true" else "false")) []

def andThen (x y : KExpr) : KExpr := .app (.app (.const (.mkStr2 "Bool" "and") []) x) y

/-- `rec` takes the major last, `casesOn` immediately after the motive. -/
inductive Elim where
  | recBool | casesBool

def cases (kind : Elim) (u : KLevel) (m x f t : KExpr) : KExpr :=
  match kind with
  | .recBool => .app (.app (.app (.app (.const (.mkStr2 "Bool" "rec") [u]) m) f) t) x
  | .casesBool => .app (.app (.app (.app (.const (.mkStr2 "Bool" "casesOn") [u]) m) x) f) t

inductive Prim where
  | add | sub | mul | div | mod | beq | ble
  deriving DecidableEq

def Prim.head : Prim → KExpr
  | .add => .const (.mkStr2 "Nat" "add") []
  | .sub => .const (.mkStr2 "Nat" "sub") []
  | .mul => .const (.mkStr2 "Nat" "mul") []
  | .div => .const (.mkStr2 "Nat" "div") []
  | .mod => .const (.mkStr2 "Nat" "mod") []
  | .beq => .const (.mkStr2 "Nat" "beq") []
  | .ble => .const (.mkStr2 "Nat" "ble") []

def bin (op : Prim) (x y : KExpr) : KExpr := .app (.app op.head x) y

def nil (u : KLevel) (a : KExpr) : KExpr := .app (.const (.mkStr2 "List" "nil") [u]) a
def cons (u : KLevel) (a x xs : KExpr) : KExpr :=
  .app (.app (.app (.const (.mkStr2 "List" "cons") [u]) a) x) xs
def append (u : KLevel) (a xs ys : KExpr) : KExpr :=
  .app (.app (.app (.const (.mkStr2 "List" "append") [u]) a) xs) ys
def all (u : KLevel) (a xs p : KExpr) : KExpr :=
  .app (.app (.app (.const (.mkStr2 "List" "all") [u]) a) xs) p

def succ (x : KExpr) := KExpr.app (.const (.mkStr2 "Nat" "succ") []) x
def natElim (u : KLevel) (m z s x : KExpr) : KExpr :=
  .app (.app (.app (.app (.const (.mkStr2 "Nat" "rec") [u]) m) z) s) x
def listLen (u : KLevel) (a xs : KExpr) : KExpr :=
  .app (.app (.const (.mkStr2 "List" "length") [u]) a) xs
def listMap (u v : KLevel) (a b f xs : KExpr) : KExpr :=
  .app (.app (.app (.app (.const (.mkStr2 "List" "map") [u,v]) a) b) f) xs
def listFold (u v : KLevel) (a b f z xs : KExpr) : KExpr :=
  .app (.app (.app (.app (.app (.const (.mkStr2 "List" "foldl") [u,v]) a) b) f) z) xs

/-- In an exported recursor the major follows all indices. We keep the
original partial application so readback retains even the erased arguments. -/
structure RecHead where
  decl : KRecVal
  levels : List KLevel
  args : List KExpr

def recHead? (env : KEnv) (f : KExpr) : Option RecHead := do
  let (.const name us, args) := f.getAppFnArgs | none
  let r ← env.findRec? name
  guard (us.length == r.levelParams.length)
  guard (args.length == r.numParams + r.numMotives + r.numMinors + r.numIndices)
  return ⟨r, us, args⟩

/-- Exported iota rule. Substitute the universes and supply the parameters,
motives, minors and logical fields. Neither indices nor the major itself
are arguments to the rule body. -/
def iota? (env : KEnv) (head : RecHead) (major : KExpr) : Option KExpr := do
  let (.const ctor us, args) := major.getAppFnArgs | none
  let cv ← env.findCtor? ctor
  let r := head.decl
  let rule ← r.rules.find? (·.ctor == ctor)
  guard (r.all.contains cv.induct && us.length == cv.levelParams.length)
  guard (cv.numFields == rule.nfields && args.length == cv.numParams + cv.numFields)
  let rhs := rule.rhs.instLevels (r.levelParams.zip head.levels)
  let pre := head.args.take (r.numParams + r.numMotives + r.numMinors)
  return KExpr.mkApps rhs (pre ++ args.drop cv.numParams)

end Term

open Term

/-- Equational closure of beta, zeta, transparent delta, structure projection,
iota, literal computation and the defining equations of the list operations.
The Init names refer to their standard declarations, never executable overrides.
The two list parameters can be convertible without being syntactically identical. -/
inductive CicDefEq (env : KEnv) : KExpr → KExpr → Prop where
  | refl {x} : CicDefEq env x x
  | symm {x y} : CicDefEq env x y → CicDefEq env y x
  | trans {x y z} : CicDefEq env x y → CicDefEq env y z → CicDefEq env x z
  | app {f g x y} : CicDefEq env f g → CicDefEq env x y → CicDefEq env (.app f x) (.app g y)
  | proj {s i x y} : CicDefEq env x y → CicDefEq env (.proj s i x) (.proj s i y)
  | beta {n a b x} : CicDefEq env (.app (.lam n a b) x) (substBVar0 0 x b)
  | zeta {n a v b} : CicDefEq env (.letE n a v b) (substBVar0 0 v b)
  | delta {c us ps ty b} : env.findDecl? c = some (.defn c ps ty b none) →
      ps.length = us.length →
      CicDefEq env (.const c us) (b.instLevels (ps.zip us))
  | field {s i x y} : TypedCore.normalizeProj? env s i x = some y →
      CicDefEq env (.proj s i x) y
  | iota {f head x y} : recHead? env f = some head → iota? env head x = some y →
      CicDefEq env (.app f x) y
  | recFalse {u m f t} : CicDefEq env (cases .recBool u m (bool false) f t) f
  | recTrue {u m f t} : CicDefEq env (cases .recBool u m (bool true) f t) t
  | unfoldCases {u m x f t} : CicDefEq env (cases .casesBool u m x f t) (cases .recBool u m x f t)
  | boolAnd {x y} : CicDefEq env (andThen x y)
      (cases .recBool (.succ .zero)
        (.lam .anonymous (.const (.mkSimple "Bool") []) (.const (.mkSimple "Bool") []))
        x (bool false) y)
  | zero : CicDefEq env (.const (.mkStr2 "Nat" "zero") []) (nat 0)
  | succLit {n} : CicDefEq env (succ (nat n)) (nat (n+1))
  | natBase {u m z s} : CicDefEq env (natElim u m z s (nat 0)) z
  | natStep {u m z s i} : CicDefEq env (natElim u m z s (succ i))
      (.app (.app s i) (natElim u m z s i))
  | addZero {x} : CicDefEq env (bin .add x (nat 0)) x
  | sub {x y} : CicDefEq env (bin .sub (nat x) (nat y)) (nat (x - y))
  | mul {x y} : CicDefEq env (bin .mul (nat x) (nat y)) (nat (x * y))
  | div {x y} : CicDefEq env (bin .div (nat x) (nat y)) (nat (x / y))
  | mod {x y} : CicDefEq env (bin .mod (nat x) (nat y)) (nat (x % y))
  | lenNil {u a b} : CicDefEq env (listLen u a (nil u b)) (nat 0)
  | lenCons {u a b x xs} :
      CicDefEq env (listLen u a (cons u b x xs)) (succ (listLen u a xs))
  | mapNil {u v a b c f} : CicDefEq env (listMap u v a b f (nil u c)) (nil v b)
  | mapCons {u v a b c f x xs} : CicDefEq env (listMap u v a b f (cons u c x xs))
      (cons v b (.app f x) (listMap u v a b f xs))
  | foldNil {u v a b c f z} : CicDefEq env (listFold u v a b f z (nil v c)) z
  | foldCons {u v a b c f z x xs} : CicDefEq env (listFold u v a b f z (cons v c x xs))
      (listFold u v a b f (.app (.app f z) x) xs)
  | add {x y} : CicDefEq env (bin .add (nat x) (nat y)) (nat (x + y))
  | beq {x y} : CicDefEq env (bin .beq (nat x) (nat y)) (bool (Nat.beq x y))
  | ble {x y} : CicDefEq env (bin .ble (nat x) (nat y)) (bool (Nat.ble x y))
  | appendNil {u a b ys} : CicDefEq env (append u a (nil u b) ys) ys
  | appendCons {u a b x xs ys} :
      CicDefEq env (append u a (cons u b x xs) ys) (cons u b x (append u a xs ys))
  | allNil {u a b p} : CicDefEq env (all u a (nil u b) p) (bool true)
  | allCons {u a b x xs p} :
      CicDefEq env (all u a (cons u b x xs) p) (andThen (.app p x) (all u a xs p))

namespace CicDefEq

variable {env : KEnv} {x y z : KExpr}

theorem andFalse : CicDefEq env (andThen (bool false) y) (bool false) :=
  .trans .boolAnd .recFalse

theorem andTrue : CicDefEq env (andThen (bool true) y) y :=
  .trans .boolAnd .recTrue

theorem binary {f x' y'} (hx : CicDefEq env x x') (hy : CicDefEq env y y') :
    CicDefEq env (.app (.app f x) y) (.app (.app f x') y') :=
  .app (.app .refl hx) hy

end CicDefEq

/-- KExpr carries the full kernel free-variable identifier as a KName. -/
inductive Head where
  | fvar (id : KName)
  | blocked (term : KExpr)

/-- A suspended elimination keeps its entire context, including implicit
arguments, motive, both alternatives and unevaluated short-circuit operands. -/
inductive Frame where
  | app (arg : KExpr)
  | proj (owner : KName) (index : Nat)
  | cases (kind : Elim) (u : KLevel) (motive onFalse onTrue : KExpr)
  | recursor (fn : KExpr)
  | andThen (rhs : KExpr)
  | left (op : Prim) (rhs : KExpr)
  | right (op : Prim) (lhs : KExpr)
  | append (u : KLevel) (a ys : KExpr)
  | all (u : KLevel) (a p : KExpr)

def Frame.plug (frame : Frame) (e : KExpr) : KExpr :=
  match frame with
  | .app x => .app e x
  | .proj s i => .proj s i e
  | .cases k u m f t => Term.cases k u m e f t
  | .recursor f => .app f e
  | .andThen y => Term.andThen e y
  | .left op y => bin op e y
  | .right op x => bin op x e
  | .append u a ys => Term.append u a e ys
  | .all u a p => Term.all u a e p

/-- Snoc spine. Extending a neutral never walks its previous frames. -/
inductive Neutral where
  | head (h : Head)
  | push (spine : Neutral) (frame : Frame)

def Neutral.read : Neutral → KExpr
  | .head (.fvar n) => .fvar n
  | .head (.blocked e) => e
  | .push sp frame => frame.plug sp.read

/-- A Nat retains arbitrary precision through scalar promotion. Fields and
closure bodies are suspended in source syntax. A beta step uses capture-avoiding
substitution, so free variables in a captured argument retain their identity. -/
inductive ConcreteVal where
  | scalar (b : Bool)
  | nat (n : Nat)
  | ctor (tag : Nat) (name : KName) (levels : List KLevel) (args : List KExpr)
  | closure (name : KName) (domain body : KExpr)

abbrev NbeVal := Sum ConcreteVal Neutral

def reifyNbe : NbeVal → KExpr
  | .inl (.scalar b) => bool b
  | .inl (.nat n) => nat n
  | .inl (.ctor _ c us args) => KExpr.mkApps (.const c us) args
  | .inl (.closure n a b) => .lam n a b
  | .inr n => n.read

def suspend (v : NbeVal) (frame : Frame) : NbeVal :=
  match v with
  | .inr n => .inr (.push n frame)
  | .inl c => .inr (.push (.head (.blocked (reifyNbe (.inl c)))) frame)

theorem reify_suspend (v : NbeVal) (frame : Frame) :
    reifyNbe (suspend v frame) = frame.plug (reifyNbe v) := by cases v <;> rfl

end Sinter.Jit
