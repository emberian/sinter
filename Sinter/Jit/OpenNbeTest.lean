/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Jit.OpenNbe
import Lean.Elab.Command

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Sinter.Jit.OpenNbeTest
open Frontend Term OpenNbe NatPrefix

local macro "#tooth " name:ident " : " prop:term : command =>
  `(theorem $name : $prop := by decide +kernel)

def idName (i : Nat) : KName := .num (.mkSimple "suffix") i
def tailVar (i : Nat) : Neutral := .head (.fvar (idName i))
def x : KExpr := .fvar (idName 0)
def y : KExpr := .fvar (idName 1)
def norm (e : KExpr) := reifyNbe (openNbe {} 32 e)

#tooth true_keeps_neutral : norm (andThen (bool true) x) = x
#tooth false_kills_neutral :
  norm (andThen (bool false) x) = bool false ∧
  norm (andThen (bool false) x) ≠ bool true
#tooth neutral_is_not_false : norm (andThen x (bool false)) ≠ bool false
#tooth shadowed_name : openNbeEq {} 8 x y = false
#tooth bigNat : norm (bin .add (nat 18446744073709551616) (nat 7)) = nat 18446744073709551623
#tooth right_neutral : norm (bin .add (bin .add (nat 4) (nat 5)) x) = bin .add (nat 9) x
#tooth left_neutral : norm (bin .add x (bin .add (nat 4) (nat 5))) = bin .add x (nat 9)
#tooth capture : norm (.app (.lam .anonymous ty (.lam .anonymous ty (.bvar 1))) (.bvar 0)) =
  .lam .anonymous ty (.bvar 1)
#tooth zero_fuel : reifyNbe (openNbe {} 0 (andThen (bool true) x)) = andThen (bool true) x

def boolMotive : KExpr := .lam .anonymous (.const (.mkSimple "Bool") []) ty
def branch (scrut : KExpr) := cases .casesBool (.succ .zero) boolMotive scrut (nat 4) (nat 8)

#tooth arms : norm (branch (bool false)) = nat 4 ∧ norm (branch (bool true)) = nat 8
#tooth dropped_arm :
  norm (branch x) = branch x ∧
  norm (branch x) ≠ cases .casesBool (.succ .zero) boolMotive x (nat 4) (nat 4) ∧
  norm (branch x) ≠ nat 4
#tooth rec_major_last :
  norm (cases .recBool (.succ .zero) boolMotive x (nat 4) (nat 8)) =
    cases .recBool (.succ .zero) boolMotive x (nat 4) (nat 8)

def hasSpine : NbeVal → Bool
  | .inr (.push (.push (.push (.head (.fvar _)) (.app _)) (.proj ..)) (.left .add _)) => true
  | _ => false

#tooth nested_spine :
  hasSpine (openNbe {} 20 (bin .add (.proj (.mkSimple "Box") 0 (.app x y)) (nat 2))) = true

def box := KName.mkSimple "Box"
def mkBox := KName.mkStr2 "Box" "mk"
def boxType := KExpr.const box []
def boxRec : KRecVal :=
  let sort := KExpr.sort (.param (.mkSimple "u"))
  let motive := KExpr.forallE .anonymous boxType sort
  let minor := KExpr.forallE .anonymous ty (.app (.bvar 1) (.app (.const mkBox []) (.bvar 0)))
  let rhs := KExpr.lam .anonymous motive (.lam .anonymous minor
    (.lam .anonymous ty (.app (.bvar 1) (.bvar 0))))
  { name := .mkStr2 "Box" "rec", levelParams := [.mkSimple "u"],
    type := .forallE .anonymous motive (.forallE .anonymous minor
      (.forallE .anonymous boxType (.app (.bvar 2) (.bvar 0)))),
    all := [box], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
    rules := [⟨mkBox, 1, rhs⟩] }

def boxEnv : KEnv := { decls := [.indBlock
  [{ name := box, levelParams := [], type := .sort (.succ .zero), all := [box],
     ctors := [mkBox], numParams := 0, numIndices := 0 }]
  [{ name := mkBox, levelParams := [], type := .forallE .anonymous ty (.const box []),
     induct := box, cidx := 0, numParams := 0, numFields := 1 }] [boxRec]] }
def boxed := KExpr.app (.const mkBox []) x

#tooth projection : reifyNbe (openNbe boxEnv 8 (.proj box 0 boxed)) = x ∧
  reifyNbe (openNbe boxEnv 8 (.proj box 1 boxed)) = .proj box 1 boxed

def unbox (major : KExpr) : KExpr :=
  .app (.app (.app (.const boxRec.name [.succ .zero]) (.lam .anonymous boxType ty))
    (.lam .anonymous ty (.bvar 0))) major

def onMajor : NbeVal → Bool
  | .inr (.push (.head (.fvar _)) (.recursor _)) => true
  | _ => false

#tooth exported_iota : reifyNbe (openNbe boxEnv 16 (unbox boxed)) = x
#tooth exported_stuck :
  onMajor (openNbe boxEnv 16 (unbox y)) = true ∧
  reifyNbe (openNbe boxEnv 16 (unbox y)) = unbox y

def aliasEnv : KEnv := { decls := [
  .defn (.mkSimple "plusOne") [] (.forallE .anonymous ty ty)
    (.lam .anonymous ty (bin .add (.bvar 0) (nat 1)))] }

#tooth beta_delta_zeta : reifyNbe (openNbe aliasEnv 12
  (.letE .anonymous ty (nat 6) (.app (.const (.mkSimple "plusOne") []) (.bvar 0)))) = nat 7

def partialRecEnv : KEnv :=
  let f := KExpr.app (.app (.const boxRec.name [.succ .zero]) (.lam .anonymous boxType ty))
    (.lam .anonymous ty (.bvar 0))
  { decls := .defn (.mkSimple "unpack") [] (.forallE .anonymous boxType ty) f none :: boxEnv.decls }

#tooth exposed_rec : reifyNbe (openNbe partialRecEnv 24
  (.app (.const (.mkSimple "unpack") []) boxed)) = x

def nbin (op : String) (a b : KExpr) := KExpr.app (.app (.const (.mkStr2 "Nat" op) []) a) b
def succN (e : KExpr) := KExpr.app (.const (.mkStr2 "Nat" "succ") []) e
def natRec (e : KExpr) :=
  KExpr.mkApps (.const (.mkStr2 "Nat" "rec") [.succ .zero])
    [.lam .anonymous ty ty, x, .lam .anonymous ty (.lam .anonymous ty (bin .add (.bvar 0) (nat 0))), e]
def mapN (xs : KExpr) :=
  KExpr.mkApps (.const (.mkStr2 "List" "map") [.zero,.zero])
    [ty, ty, .const (.mkStr2 "Nat" "succ") [], xs]
def lenN (xs : KExpr) := KExpr.mkApps (.const (.mkStr2 "List" "length") [.zero]) [ty, xs]
def sumN (xs : KExpr) :=
  KExpr.mkApps (.const (.mkStr2 "List" "foldl") [.zero,.zero])
    [ty, ty, Prim.add.head, nat 0, xs]

#tooth natOps :
  norm (nbin "sub" (nat 5) (nat 8)) = nat 0 ∧
  norm (nbin "mul" (nat (2^64)) (nat 7)) = nat (2^64 * 7) ∧
  norm (nbin "div" (nat 37) (nat 5)) = nat 7 ∧
  norm (nbin "mod" (nat 37) (nat 5)) = nat 2 ∧
  norm (nbin "div" (nat 37) (nat 0)) = nat 0 ∧
  norm (nbin "mod" (nat 37) (nat 0)) = nat 37
#tooth natNeutral : norm (nbin "sub" x (nat 9)) = nbin "sub" x (nat 9)
#tooth recNat : norm (natRec (nat 3)) = x ∧ norm (natRec y) = natRec y
#tooth iteratedNat : norm (natRec (nat 40)) = x
#tooth mapped : norm (mapN (cons .zero ty (nat 5) x)) =
  cons .zero ty (succN (nat 5)) (mapN x)
#tooth mappedLength : norm (lenN (mapN (quoteList [4,5,6]))) = nat 3
#tooth folded : norm (sumN (mapN (quoteList [4,5,6]))) = nat 18
#tooth openLength : norm (lenN (cons .zero ty (nat 5) x)) = succN (lenN x)
#tooth deepProjection : reifyNbe (openNbe boxEnv 20
  (.proj box 0 (.app (.lam .anonymous ty (.app (.const mkBox []) (.bvar 0))) x))) = x

def rhs (lo i : Nat) : KExpr := all .zero ty (.fvar (idName i)) (predicate lo)
def eqTwo := KExpr.lam .anonymous ty (bin .beq (.bvar 0) (nat 2))
def general (xs : List Nat) := all .zero ty (append .zero ty (quoteList xs) x) eqTwo

-- Lambda predicates exercise the generic closure path, outside the specialization.
#tooth general_all : norm (general [2,2,2]) = all .zero ty x eqTwo
#tooth false_in_middle : norm (general [2,3,2]) = bool false
#tooth open_predicate :
  norm (all .zero ty (cons .zero ty (nat 4) x) y) = andThen (.app y (nat 4)) (all .zero ty x y)
#tooth different_suffix : openNbeEq {} 8 (source [4,5,6] 1 (tailVar 0)) (rhs 1 1) = false
#tooth unequal_tails :
  (checkDefEq {} 8 (append .zero ty (quoteList [4,5,6]) x)
    (append .zero ty (quoteList [4,5,6]) y)).isSome = false
#tooth unequal_sums :
  (checkDefEq {} 8 (bin .add x (nat 0)) (bin .add x (nat 1))).isSome = false
#tooth unequal_levels :
  (checkDefEq {} 8 (.const box [.param (idName 0)]) (.const box [.param (idName 1)])).isSome = false

def namedTable : KName := .mkSimple "table"
def tableEnv : KEnv := {decls := [.defn namedTable [] (.app (.const (.mkSimple "List") [.zero]) ty)
  (quoteList [4,5,6,7,8,9]) none]}
def tableQuery := all .zero ty (append .zero ty (.const namedTable []) x) (predicate 1)

-- Too little fuel for the generic loop. A successful query requires staging.
#tooth staged_table :
  (NatPrefix.elaborated? tableEnv 4 tableQuery).isSome = true ∧
  (checkDefEq tableEnv 4 tableQuery (rhs 1 0)).isSome = true ∧
  (checkDefEq tableEnv 4 tableQuery (rhs 1 1)).isSome = false

#tooth specialized_failure : norm (source [9,8,0,7] 1 (tailVar 0)) = bool false

def checkPrefix64 : List Nat := List.range' 1 64

theorem check64 (suffix : List Nat) :
    (checkPrefix64 ++ suffix).all (Nat.ble 1) = suffix.all (Nat.ble 1) := rfl

#tooth prefix_eq : openNbeEq {} 80 (source checkPrefix64 1 (tailVar 42)) (rhs 1 42) = true

theorem symbolic64 (env : KEnv) (id : KName) :
    CicDefEq env (source checkPrefix64 1 (.head (.fvar id)))
      (all .zero ty (.fvar id) (predicate 1)) :=
  run_sound env 1 (.head (.fvar id)) checkPrefix64

/-! Replay representative open conversions in Lean's own type checker.
These checks exercise the correspondence with Init's declarations. The
proof of `openNbe_defEq_sound` does not depend on this testing oracle. -/

private def toName : KName → Lean.Name
  | .anonymous => .anonymous
  | .str p s => .str (toName p) s
  | .num p i => .num (toName p) i

private def toLevel : KLevel → Lean.Level
  | .zero => .zero
  | .succ u => .succ (toLevel u)
  | .max u v => .max (toLevel u) (toLevel v)
  | .imax u v => .imax (toLevel u) (toLevel v)
  | .param n => .param (toName n)

private def toExpr : KExpr → Lean.Expr
  | .fvar id => .fvar ⟨toName id⟩
  | .bvar i => .bvar i
  | .lit (.natVal n) => .lit (.natVal n)
  | .lit (.strVal s) => .lit (.strVal s)
  | .sort u => .sort (toLevel u)
  | .const c us => .const (toName c) (us.map toLevel)
  | .proj s i e => .proj (toName s) i (toExpr e)
  | .app f a => .app (toExpr f) (toExpr a)
  | .lam n a b => .lam (toName n) (toExpr a) (toExpr b) .default
  | .forallE n a b => .forallE (toName n) (toExpr a) (toExpr b) .default
  | .letE n a v b => .letE (toName n) (toExpr a) (toExpr v) (toExpr b) false

private def kernelCheck (domain e expected : KExpr) (answer : Bool := true) :
    Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  let ctx := Lean.LocalContext.mkLocalDecl {} ⟨toName (idName 0)⟩ `suffix (toExpr domain)
  let a := toExpr e
  let b := toExpr expected
  let .ok _ := Lean.Kernel.check env ctx a | throwError "ill-typed source {a}"
  let .ok _ := Lean.Kernel.check env ctx b | throwError "ill-typed readback {b}"
  let .ok result := Lean.Kernel.isDefEq env ctx a b | throwError "kernel conversion failed"
  unless result == answer do throwError "unexpected kernel conversion {a} vs {b}"

run_cmd do
  let boolTy := KExpr.const (.mkSimple "Bool") []
  let listTy := KExpr.app (.const (.mkSimple "List") [.zero]) ty
  for e in [general [2,2,2], general [2,3], source checkPrefix64 1 (tailVar 0),
            source checkPrefix64 2 (tailVar 0)] do
    kernelCheck listTy e (norm e)
  for e in [andThen (bool false) x, andThen (bool true) x, branch x, branch (bool true)] do
    kernelCheck boolTy e (norm e)
  kernelCheck boolTy (andThen (bool false) x) (bool true) false
  kernelCheck boolTy (branch x) (cases .casesBool (.succ .zero) boolMotive x (nat 4) (nat 4)) false
  for e in [natRec (nat 3), nbin "sub" (nat 5) (nat 8), nbin "mul" (nat 50) (nat 7),
            nbin "div" (nat 37) (nat 0), nbin "mod" (nat 37) (nat 0)] do
    kernelCheck ty e (norm e)
  for e in [mapN (cons .zero ty (nat 5) x), lenN (cons .zero ty (nat 5) x),
            sumN (mapN (quoteList [4,5,6]))] do
    kernelCheck listTy e (norm e)
  kernelCheck ty (bin .add x (bin .add (nat 2) (nat 4))) (bin .add x (nat 6))

/-! A tree-walking WHNF reference for exactly the benchmark grammar.
It exposes just the demanded constructor of append and short-circuits
Bool.and. Both paths share a prebuilt prefix and the same final comparison. -/
def whnf : Nat → KExpr → KExpr
  | 0, e => e
  | k+1, e =>
    match e with
    | .app (.app (.app (.const (.str (.str .anonymous "List") "all") [u]) a) xs) p =>
      match whnf k xs with
      | .app (.const (.str (.str .anonymous "List") "nil") _) _ => bool true
      | .app (.app (.app (.const (.str (.str .anonymous "List") "cons") _) _) x) tail =>
        whnf k (andThen (.app p x) (all u a tail p))
      | ys => all u a ys p
    | .app (.app (.app (.const (.str (.str .anonymous "List") "append") [u]) a) xs) ys =>
      match xs with
      | .app (.const (.str (.str .anonymous "List") "nil") _) _ => ys
      | .app (.app (.app (.const (.str (.str .anonymous "List") "cons") _) _) x) tail =>
        cons u a x (append u a tail ys)
      | _ => e
    | .app (.app (.const (.str (.str .anonymous "Bool") "and") []) l) r =>
      match whnf k l with
      | .const (.str (.str .anonymous "Bool") "false") [] => bool false
      | .const (.str (.str .anonymous "Bool") "true") [] => whnf k r
      | b => andThen b r
    | .app (.app (.const (.str (.str .anonymous "Nat") "ble") []) (.lit (.natVal a))) (.lit (.natVal b)) =>
      bool (Nat.ble a b)
    | _ => e

def input (xs : KExpr) (lo i : Nat) : KExpr :=
  all .zero ty (append .zero ty xs (.fvar (idName i))) (predicate lo)

private def loop (mode lo : Nat) (xs : KExpr) (data : List Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i+1, acc =>
    let out :=
      if mode == 0 then whnf 160 (input xs lo i)
      else if mode == 1 then reifyNbe (run lo (tailVar i) data)
      else if mode == 2 then reifyNbe (openNbe {} 80 (input xs lo i))
      else reifyNbe (evalCore {} 80 (input xs lo i)).val
    if out == rhs lo i then loop mode lo xs data i (acc + i + 1)
    else if out == bool false then loop mode lo xs data i acc
    else 1

/-- Standalone Sinter entry. Vary the fvar every iteration. Mode 0 walks
syntax, 1 reuses a compiled prefix, 2 includes decoding on every call,
and 3 checks the generic evaluator with staging disabled. -/
def nativeBench (mode rounds lo : Nat) : Nat :=
  let xs := quoteList checkPrefix64
  if mode == 1 then
    match compile? xs with
    | some plan => loop mode lo xs plan.data rounds 0
    | none => 0
  else loop mode lo xs [] rounds 0

#tooth tree_success : whnf 16 (input (quoteList [2,3,4]) 1 7) = rhs 1 7
#tooth tree_failure : whnf 16 (input (quoteList [2,3,4]) 3 7) = bool false

end Sinter.Jit.OpenNbeTest
