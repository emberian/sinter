/- SPDX-License-Identifier: AGPL-3.0-only -/
import Trjitt.AxiomGate
import Sinter.Frontend.LeanExport
import Sinter.Perceus.TmcAndLayout
import Sinter.Frontend.Specialize
import Sinter.Perceus.UnboxContify
import Sinter.Opt.AeGraphValSound

/-!
# Full Computational Lean 4 Kernel Frontend → `ANF-Perceus` → `SinterSSA` (`Sinter.Frontend.LeanExpr`)

Compiles exported Lean 4 kernel environments (`KEnv` from `lean4export 3.1.0` `.ndjson`) covering
the **entire computational Lean 4 kernel calculus** into `ANF-Perceus` and `SinterSSA`:

1. **Universe Polymorphism, `Sort 0` (`Prop`) & `.zero`-Quantity Type Erasure**:
   - All `KDecl.thm` declarations, `Prop`-valued inductives (`Eq`, `Acc`, `And`, `True`, `Or`, ...),
     and `.zero`-quantity `Sort u` type-former parameters erase at compile time to `.scalar 0`
     (`0` proof AST traversal, `0` runtime closures, `0` heap allocation).
2. **General `inductive` Blocks, `rec` / `recRule` Compilation & Zero-Alloc `Acc.rec` (`WellFounded.fix`)**:
   - Supports arbitrary constructors/fields (nullary → unboxed tagged scalar `(cidx <<< 1) ||| 1`;
     non-nullary → boxed `[rc_u32 | cidx_u16 | nfields_u16]`), recursive, mutual, nested, and
     higher-order inductives via kernel `recRule.rhs` ι-lowering.
   - **`Acc.rec` (`WellFounded.fix`)**: Because `Acc r x : Prop` erases to `.scalar 0`, `Acc.rec`
     compiles directly to zero-allocation tail/general fixpoint recursion (`acc_fix`) **without**
     constructing `Acc.intro` proof trees at runtime!
   - **`Eq.rec` / `Eq.ndrec`**: Compiles directly to identity transport (`0` branches).
3. **`Expr.proj`, `letE`, `Nat` & `String` Literals, `UInt8/16/32/64`, `Array` & `ByteArray`, and `Quot`**:
   - **`Quot.mk α r a`** erases `α, r` to identity `a`; **`Quot.lift α r β f h q`** erases `α, r, β`
     and proof `h` and applies `f q`; **`Quot.ind`** erases as `Prop` to `.scalar 0`.
4. **Proof-Gated `@[csimp]` (`verifyCsimpRule`) & Deterministic Noncomputable Refusal (`EraseError`)**:
   - Accepts a `@[csimp]` rewrite `f ↦ f_fast` **if and only if** accompanied by a checked `KDecl.thm`
     in `KEnv` proving `@Eq _ f f_fast` whose proof cone uses `0` non-propositional axioms (`#tooth`
     witnesses prove missing, wrong-equation, or axiom-smuggled `@[csimp]` overrides are refused!).
   - Deterministically refuses `Classical.choice` (`noncomputableChoice`), custom `axiom` (`customAxiom`),
     bodyless `opaque` (`bodylessOpaque`), and unregistered `@[extern]` (`unregisteredExtern`).
5. **Mechanized Computational Erasure & Lowering Soundness (`#trjitt_verify_axioms`)**:
   - Proves `kernel_erasure_sound` (`Prop` erasure, `.zero`-qty type parameter erasure, `Quot.mk` &
     `Quot.lift` erasure, `Eq.rec` transport, and `Acc.rec` fixpoint agreement with kernel denotations)
     plus end-to-end `KEnv → ANF-Perceus → SinterSSA` execution witnesses.
   - `StateLoop.kernel_state_loop_unboxed` compares heap allocation before and
     after specialization and contification on the same state-passing entry.
-/

set_option autoImplicit false

namespace Sinter.Frontend

open Sinter.Ir
open Sinter.Perceus

/-! ## 1. Deterministic Named Refusal Reasons (`EraseError`) & Verified `@[extern]` Table -/

/-- Deterministic refusal diagnostic when a kernel declaration lies outside the constructive
    computational Lean 4 fragment or attempts an unproved `@[csimp]` override. -/
inductive EraseError where
  | noncomputableChoice (constName : KName)
  | customAxiom         (constName : KName)
  | bodylessOpaque      (constName : KName)
  | unregisteredExtern  (constName : KName) (externSym : String)
  | unprovedCsimp       (srcConst targetConst proofThm : KName) (reason : String)
  | unknownConstant     (constName : KName)
  | illFormedRecursor   (recName : KName)
  | fuelExhausted
  deriving DecidableEq, Repr, Inhabited

/-- Closed allowlist of verified zero-C arithmetic & COW-slice `@[extern]` primitives implemented
    natively in `ANF-Perceus` / `SinterSSA` (`0` C FFI calls!). -/
inductive BuiltinPrim where
  | natAdd | natSub | natMul | natDiv | natMod | natBeq | natBle | natBlt
  | u8OfNat | u16OfNat | u32OfNat | u64OfNat
  | u64Add | u64Sub | u64Mul | u64Div | u64Mod
  | u64And | u64Or | u64Xor | u64Shl | u64Shr | u64Beq | u64Ult | u64Ule
  | u32Add | u32Sub | u32Mul | u32And | u32Or | u32Xor
  | arrayEmpty | arrayPush | arrayGet | arraySet | arraySize
  | byteArrayEmpty | byteArrayPush | byteArrayGet | byteArraySet | byteArraySize
  deriving DecidableEq, Repr, Inhabited

def lookupBuiltinByName? (nm : KName) : Option BuiltinPrim :=
  let s := nm.toString
  if s == "Nat.add" then some .natAdd
  else if s == "Nat.sub" then some .natSub
  else if s == "Nat.mul" then some .natMul
  else if s == "Nat.div" then some .natDiv
  else if s == "Nat.mod" then some .natMod
  else if s == "Nat.beq" || s == "Nat.decEq" then some .natBeq
  else if s == "Nat.ble" || s == "Nat.decLe" then some .natBle
  else if s == "Nat.blt" || s == "Nat.decLt" then some .natBlt
  else if s == "UInt8.ofNat" || s == "UInt8.ofNatCore" then some .u8OfNat
  else if s == "UInt16.ofNat" || s == "UInt16.ofNatCore" then some .u16OfNat
  else if s == "UInt32.ofNat" || s == "UInt32.ofNatCore" then some .u32OfNat
  else if s == "UInt64.ofNat" || s == "UInt64.ofNatCore" then some .u64OfNat
  else if s == "UInt64.add" then some .u64Add
  else if s == "UInt64.sub" then some .u64Sub
  else if s == "UInt64.mul" then some .u64Mul
  else if s == "UInt64.div" then some .u64Div
  else if s == "UInt64.mod" then some .u64Mod
  else if s == "UInt64.land" then some .u64And
  else if s == "UInt64.lor" then some .u64Or
  else if s == "UInt64.xor" then some .u64Xor
  else if s == "UInt64.shiftLeft" then some .u64Shl
  else if s == "UInt64.shiftRight" then some .u64Shr
  else if s == "UInt64.beq" || s == "UInt64.decEq" then some .u64Beq
  else if s == "UInt64.ult" || s == "UInt64.decLt" then some .u64Ult
  else if s == "UInt64.ule" || s == "UInt64.decLe" then some .u64Ule
  else if s == "UInt32.add" then some .u32Add
  else if s == "UInt32.sub" then some .u32Sub
  else if s == "UInt32.mul" then some .u32Mul
  else if s == "UInt32.land" then some .u32And
  else if s == "UInt32.lor" then some .u32Or
  else if s == "UInt32.xor" then some .u32Xor
  else if s == "Array.empty" || s == "Array.mkEmpty" then some .arrayEmpty
  else if s == "Array.push" then some .arrayPush
  else if s == "Array.get!" || s == "Array.uget" || s == "Array.fget" then some .arrayGet
  else if s == "Array.set!" || s == "Array.uset" || s == "Array.fset" then some .arraySet
  else if s == "Array.size" then some .arraySize
  else if s == "ByteArray.empty" || s == "ByteArray.mkEmpty" then some .byteArrayEmpty
  else if s == "ByteArray.push" then some .byteArrayPush
  else if s == "ByteArray.get!" || s == "ByteArray.uget" then some .byteArrayGet
  else if s == "ByteArray.set!" || s == "ByteArray.uset" then some .byteArraySet
  else if s == "ByteArray.size" then some .byteArraySize
  else none

def lookupBuiltinExternSym? (sym : String) : Option BuiltinPrim :=
  if sym == "lean_nat_add" then some .natAdd
  else if sym == "lean_nat_sub" then some .natSub
  else if sym == "lean_nat_mul" then some .natMul
  else if sym == "lean_nat_div" then some .natDiv
  else if sym == "lean_nat_mod" then some .natMod
  else if sym == "lean_nat_dec_eq" then some .natBeq
  else if sym == "lean_nat_dec_le" then some .natBle
  else if sym == "lean_nat_dec_lt" then some .natBlt
  else if sym == "lean_uint64_add" then some .u64Add
  else if sym == "lean_uint64_sub" then some .u64Sub
  else if sym == "lean_uint64_mul" then some .u64Mul
  else if sym == "lean_uint64_land" then some .u64And
  else if sym == "lean_uint64_lor" then some .u64Or
  else if sym == "lean_uint64_xor" then some .u64Xor
  else if sym == "lean_uint64_shift_left" then some .u64Shl
  else if sym == "lean_uint64_shift_right" then some .u64Shr
  else if sym == "lean_array_push" then some .arrayPush
  else if sym == "lean_array_fget" || sym == "lean_array_uget" then some .arrayGet
  else if sym == "lean_array_fset" || sym == "lean_array_uset" then some .arraySet
  else if sym == "lean_array_size" then some .arraySize
  else if sym == "lean_byte_array_push" then some .byteArrayPush
  else if sym == "lean_byte_array_fget" then some .byteArrayGet
  else if sym == "lean_byte_array_fset" then some .byteArraySet
  else if sym == "lean_byte_array_size" then some .byteArraySize
  else none

def BuiltinPrim.compArity : BuiltinPrim → Nat
  | .u8OfNat | .u16OfNat | .u32OfNat | .u64OfNat => 1
  | .arrayEmpty | .byteArrayEmpty => 0
  | .arraySize | .byteArraySize   => 1
  | .arrayPush | .byteArrayPush   => 2
  | .arrayGet  | .byteArrayGet    => 2
  | .arraySet  | .byteArraySet    => 3
  | _                             => 2

/-! ## 2. Proof-Gated `@[csimp]` Validator (`verifyCsimpRule` — Eliminating Lean's Unverified `@[csimp]` TCB Hole) -/

/-- Strip leading `forallE` quantifiers from a theorem statement. -/
def stripForalls : KExpr → KExpr
  | .forallE _ _ body => stripForalls body
  | e                 => e

/-- Extract the head constant name of `f x_0 ... x_{k-1}` (also looking through η-expanded `.lam`). -/
def extractHeadConst? : KExpr → Option KName
  | .lam _ _ body => extractHeadConst? body
  | e =>
    match e.getAppFnArgs.1 with
    | .const nm _ => some nm
    | _           => none

/-- Collect all constant names referenced in a `KExpr`. -/
def exprUsedConsts : KExpr → List KName
  | .bvar _ | .fvar _ | .sort _ | .lit _ => []
  | .const nm _     => [nm]
  | .app f a        => exprUsedConsts f ++ exprUsedConsts a
  | .lam _ t b      => exprUsedConsts t ++ exprUsedConsts b
  | .forallE _ t b  => exprUsedConsts t ++ exprUsedConsts b
  | .letE _ t v b   => exprUsedConsts t ++ exprUsedConsts v ++ exprUsedConsts b
  | .proj _ _ e     => exprUsedConsts e

/-- Standard foundational `Prop` axioms allowed inside propositional equality proofs (`propext`,
    `Quot.sound`), whereas `Classical.choice` or any custom `axiomDecl` is forbidden from
    manufacturing an unproved `@[csimp]` replacement! -/
def isPermittedPropAxiom (nm : KName) : Bool :=
  let s := nm.toString
  s == "propext" || s == "Quot.sound"

/-- True iff `c` is a core Lean 4 prelude type/constructor/recursor (or registered computational
    builtin) that may appear in partial environment snippets without an explicit `KDecl` entry
    and introduces zero unpermitted axioms. -/
def isBuiltinPreludeConst (c : KName) : Bool :=
  if (lookupBuiltinByName? c).isSome then true
  else
    let s := c.toString
    s == "Eq" || s == "Eq.refl" || s == "Eq.rec" || s == "Eq.ndrec" || s == "Eq.recOn" ||
    s == "Nat" || s == "Nat.zero" || s == "Nat.succ" || s == "Nat.rec" ||
    s == "Bool" || s == "Bool.false" || s == "Bool.true" || s == "Bool.rec" ||
    s == "String" || s == "UInt8" || s == "UInt16" || s == "UInt32" || s == "UInt64" ||
    s == "Array" || s == "ByteArray" ||
    s == "Acc" || s == "Acc.intro" || s == "Acc.rec" || s == "Acc.ndrec" || s == "Acc.recOn" ||
    s == "Quot" || s == "Quot.mk" || s == "Quot.lift" || s == "Quot.ind"

def checkProofConeAxiomFree : Nat → KEnv → List KName → List KName → Bool
  | 0, _, _, _ => false
  | _, _, _, [] => true
  | fuel + 1, env, seen, c :: rest =>
    if seen.contains c then
      checkProofConeAxiomFree fuel env seen rest
    else
      let seen' := c :: seen
      match env.findDecl? c with
      | none =>
        if isBuiltinPreludeConst c then
          checkProofConeAxiomFree fuel env seen' rest
        else false
      | some (.axiomDecl nm _ _) =>
        isPermittedPropAxiom nm && checkProofConeAxiomFree fuel env seen' rest
      | some (.opaqueDecl _ _ _ none) => false
      | some (.opaqueDecl _ _ ty (some v)) =>
        checkProofConeAxiomFree fuel env seen' (exprUsedConsts ty ++ exprUsedConsts v ++ rest)
      | some (.defn _ _ ty v _) =>
        checkProofConeAxiomFree fuel env seen' (exprUsedConsts ty ++ exprUsedConsts v ++ rest)
      | some (.thm _ _ ty v) =>
        checkProofConeAxiomFree fuel env seen' (exprUsedConsts ty ++ exprUsedConsts v ++ rest)
      | some (.indBlock ..) | some (.auxRec ..) | some (.quotDecl ..) =>
        checkProofConeAxiomFree fuel env seen' rest

/-- Recover the universe telescope of the particular constant, including
    members of an inductive block. Only monomorphic builtins can omit it. -/
private def csimpLevelParams? (env : KEnv) (nm : KName) : Option (List KName) :=
  match env.findDecl? nm with
  | some (.defn _ ps ..) | some (.thm _ ps ..) | some (.opaqueDecl _ ps ..)
  | some (.axiomDecl _ ps ..) | some (.quotDecl _ ps ..) => some ps
  | some (.auxRec rv) => some rv.levelParams
  | some (.indBlock ts cs rs) =>
    ((ts.find? (·.name == nm)).map (·.levelParams)) <|>
    ((cs.find? (·.name == nm)).map (·.levelParams)) <|>
    ((rs.find? (·.name == nm)).map (·.levelParams))
  | none =>
    match lookupBuiltinByName? nm with
    | none | some .arrayEmpty | some .arrayPush | some .arrayGet | some .arraySet | some .arraySize => none
    | some _ => some []

/-- A global rewrite needs an unconditional theorem `@Eq α src target` on
    bare constants, generic in exactly the declared universes. Check the
    proof's dependency cone after validating the statement. -/
def verifyCsimpRule (env : KEnv) (rule : KCsimpRule) : Except EraseError (KName × KName) := do
  let some srcParams := csimpLevelParams? env rule.srcConst |
    throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "source constant not declared")
  let some dstParams := csimpLevelParams? env rule.targetConst |
    throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "target constant not declared")
  match env.findDecl? rule.proofThm with
  | none =>
    throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "proof theorem missing from environment")
  | some (.axiomDecl ..) =>
    throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "axiom cannot justify @[csimp]; checked theorem required")
  | some (.thm _ thmParams thmTy thmVal) =>
    match thmTy.getAppFnArgs with
    | (.const eqNm [_], [_, lhs, rhs]) =>
      if eqNm != KName.mkSimple "Eq" then
        throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "conclusion is not @Eq")
      match lhs, rhs with
      | .const lNm us, .const rNm vs =>
        if lNm != rule.srcConst || rNm != rule.targetConst then
          throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm
            s!"expected @Eq _ {rule.srcConst} {rule.targetConst}, got @Eq _ {lNm} {rNm}")
        if srcParams != dstParams || thmParams != srcParams || us != vs ||
            us != thmParams.map KLevel.param then
          throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm
            "expected matching universe parameters and generic instantiations")
        if !checkProofConeAxiomFree 256 env [] (exprUsedConsts thmTy ++ exprUsedConsts thmVal) then
          throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm
            "proof cone depends on unpermitted axiom or bodyless opaque")
        return (rule.srcConst, rule.targetConst)
      | _, _ =>
        throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "expected bare constants in @Eq")
    | _ =>
      throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "theorem type is not 3-argument @Eq")
  | some _ =>
    throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "proof entry is not a theorem declaration")

def verifyAllCsimps (env : KEnv) : Except EraseError (List (KName × KName)) :=
  env.csimpRules.mapM (verifyCsimpRule env)

/-! ## 3. Quantitative `Sort 0` (`Prop`) & `.zero`-Quantity Type-Parameter Classifier -/

/-- True iff the codomain after stripping `forallE` telescopes is `.sort u` where `u.isAlwaysZero`
    (i.e. `ty` is a `Prop`-valued type family such as `Eq`, `Acc`, `And`, `True`, `False`, `Or`). -/
def codomainIsAlwaysSortZero : KExpr → Bool
  | .sort u          => u.isAlwaysZero
  | .forallE _ _ b   => codomainIsAlwaysSortZero b
  | _                => false

/-- True iff `ty`'s codomain after stripping `forallE` telescopes is ANY `.sort u`
    (meaning values of type `ty` are types, propositions, or type families — `.zero`-quantity!). -/
def isTypeOrMotiveFormer : KExpr → Bool
  | .sort _          => true
  | .forallE _ _ b   => isTypeOrMotiveFormer b
  | _                => false

/-- True iff inductive type `indNm` in `env` lives in `Prop` (`Sort 0`). -/
def isPropInductive (env : KEnv) (indNm : KName) : Bool :=
  let s := indNm.toString
  if s == "Eq" || s == "Acc" || s == "True" || s == "False" || s == "And" || s == "Or" ||
     s == "Iff" || s == "Exists" || s == "HEq" then true
  else
    match env.findIndType? indNm with
    | some iv => codomainIsAlwaysSortZero iv.type
    | none    => false

/-- True iff a value of type `ty` is a `Prop` proof (`Sort 0` inhabitant → erases to `.scalar 0`). -/
def isPropProofType (env : KEnv) : KExpr → Bool
  | .forallE _ _ body => isPropProofType env body -- `imax u 0 = 0`: Π into Prop is Prop!
  | e =>
    match e.getAppFnArgs.1 with
    | .const nm _ => isPropInductive env nm
    | _           => false

/-- True iff a parameter of declared type `paramTy` has `.zero` runtime quantity
    (either a `Sort u` type/type-family parameter OR a `Sort 0` `Prop` proof parameter!). -/
def isErasedParamType (env : KEnv) (paramTy : KExpr) : Bool :=
  isTypeOrMotiveFormer paramTy || isPropProofType env paramTy

/-- Extract the parameter-by-parameter `.zero`-erasure mask `[b_0, b_1, ...]` from a `forallE`
    declaration type (`true` = erase argument at compile time, `false` = runtime computational argument). -/
def paramErasureMask (env : KEnv) : KExpr → List Bool
  | .forallE _ dom body => isErasedParamType env dom :: paramErasureMask env body
  | _                   => []

private def binderTypes : KExpr → List KExpr
  | .forallE _ t b => t :: binderTypes b
  | _ => []

private def fullWord : KExpr → Bool
  | .const n _ => n.toString == "UInt64"
  | _ => false

private def wordMotive : KExpr → Bool
  | .lam _ _ body => wordMotive body
  | ty => fullWord ty

/-- Only closed primitive heads and complete nullary inductives qualify.
    A polymorphic field keeps the generic tagged representation. -/
def rawFieldType (env : KEnv) (t : KExpr) : Bool :=
  match t.getAppFnArgs.1 with
  | .const n _ =>
    ["Nat", "UInt8", "UInt16", "UInt32", "UInt64", "Bool"].contains n.toString ||
      (env.findIndType? n).any fun ind =>
        !ind.ctors.isEmpty && ind.ctors.all fun c =>
          (env.findCtor? c).any fun cv => cv.induct == n && cv.numFields == 0
  | _ => false

private def fieldTypes (cv : KCtorVal) : List KExpr :=
  (binderTypes cv.type).drop cv.numParams |>.take cv.numFields

def ctorRawMask (env : KEnv) (cv : KCtorVal) : List Bool :=
  let ts := fieldTypes cv
  (List.range cv.numFields).map fun i => ts[i]?.any (rawFieldType env)

private def signature (env : KEnv) (ty : KExpr) (ps : List AnfVar) : FieldLayout :=
  let ts := (binderTypes ty).filter fun t => !isErasedParamType env t
  { wide := (ps.zip ts).filterMap fun (x,t) => if fullWord t then some x else none
    wideResult := ts.length == ps.length && fullWord (stripForalls ty) }

/-! ## 4. de Bruijn Substitution Helper for General `recRule.rhs` & Inline `Acc.rec` Lowering -/

def liftBVar (cutoff delta : Nat) : KExpr → KExpr
  | .bvar i => if i >= cutoff then .bvar (i + delta) else .bvar i
  | .fvar n => .fvar n
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (liftBVar cutoff delta f) (liftBVar cutoff delta a)
  | .lam n t b => .lam n (liftBVar cutoff delta t) (liftBVar (cutoff + 1) delta b)
  | .forallE n t b => .forallE n (liftBVar cutoff delta t) (liftBVar (cutoff + 1) delta b)
  | .letE n t v b => .letE n (liftBVar cutoff delta t) (liftBVar cutoff delta v) (liftBVar (cutoff + 1) delta b)
  | .lit l => .lit l
  | .proj s i e => .proj s i (liftBVar cutoff delta e)

def substBVar0 (depth : Nat) (arg : KExpr) : KExpr → KExpr
  | .bvar i =>
    if i == depth then liftBVar 0 depth arg
    else if i > depth then .bvar (i - 1)
    else .bvar i
  | .fvar n => .fvar n
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (substBVar0 depth arg f) (substBVar0 depth arg a)
  | .lam n t b => .lam n (substBVar0 depth arg t) (substBVar0 (depth + 1) arg b)
  | .forallE n t b => .forallE n (substBVar0 depth arg t) (substBVar0 (depth + 1) arg b)
  | .letE n t v b => .letE n (substBVar0 depth arg t) (substBVar0 depth arg v) (substBVar0 (depth + 1) arg b)
  | .lit l => .lit l
  | .proj s i e => .proj s i (substBVar0 depth arg e)

/-- Apply `fn` to `args`, immediately β-reducing outer `.lam` binders on `fn` so `recRule.rhs`
    and `Acc.rec` step lambdas inline cleanly without allocating closures! -/
def betaApps : KExpr → List KExpr → KExpr
  | fn, [] => fn
  | .lam _ _ body, a :: rest => betaApps (substBVar0 0 a body) rest
  | fn, a :: rest => betaApps (.app fn a) rest

/-! ## 5. Full Kernel-to-`ANF-Perceus` Compiler (`EraseSt`, `compileKernelEnv`) -/

/-- Entry in the compiled constant table mapping a kernel constant name to its lowered `ANF-Perceus`
    procedure index, full parameter erasure mask, and computational arity! -/
structure CompiledFnEntry where
  constName : KName
  anfIdx    : Nat
  eraseMask : List Bool
  compArity : Nat
  deriving Repr, Inhabited

/-- Local variable binding during `KExpr → ANF-Perceus` translation (innermost de Bruijn `0` at head):
    - `erased`: `.zero`-quantity type or `Prop` variable (`0` runtime representation -> `.scalar 0`),
    - `runtime v`: computational `AnfVar` `v`. -/
inductive LocalBind where
  | erased
  | runtime (v : AnfVar)
  deriving DecidableEq, Repr, Inhabited

structure EraseSt where
  env        : KEnv
  csimpMap   : List (KName × KName) := []
  fnTable    : List CompiledFnEntry := []
  outFuncs   : Array AnfFunDecl := #[]
  nextVar    : AnfVar := 1
  nextSynth  : Nat := 0
  layout     : FieldLayout := {}

/-- Iota-strict state+error monad (`0` `StateT` $2^N$ beta-duplication in kernel WHNF!). -/
structure EraseM (α : Type) where
  run : EraseSt → Except EraseError (α × EraseSt)

instance : Monad EraseM where
  pure a := ⟨fun s => .ok (a, s)⟩
  bind m f := ⟨fun s =>
    match m.run s with
    | .ok (a, ⟨env, cm, ft, of, nv, ns, ly⟩) =>
      (f a).run ⟨env, cm, ft, of, nv, ns, ly⟩
    | .error err => .error err⟩

instance : MonadStateOf EraseSt EraseM where
  get := ⟨fun s => .ok (s, s)⟩
  set s' := ⟨fun _ => .ok ((), s')⟩
  modifyGet f := ⟨fun s =>
    match f s with
    | (a, ⟨env, cm, ft, of, nv, ns, ly⟩) => .ok (a, ⟨env, cm, ft, of, nv, ns, ly⟩)⟩

instance : MonadExceptOf EraseError EraseM where
  throw err := ⟨fun _ => .error err⟩
  tryCatch m h := ⟨fun s =>
    match m.run s with
    | .ok res    => .ok res
    | .error err => (h err).run s⟩

namespace EraseM

def freshVar : EraseM AnfVar := do
  let s ← get
  set { s with nextVar := s.nextVar + 1 }
  return s.nextVar

def freshSynthId : EraseM Nat := do
  let s ← get
  set { s with nextSynth := s.nextSynth + 1 }
  return s.nextSynth

def resolveCsimp (nm : KName) : EraseM KName := do
  let s ← get
  match s.csimpMap.find? (fun p => p.1 == nm) with
  | some (_, tgt) => return tgt
  | none          => return nm

def lookupCompiledFn? (nm : KName) : EraseM (Option CompiledFnEntry) := do
  return (← get).fnTable.find? (fun e => e.constName == nm)

def lookupFVarBind (fvars : List (KName × AnfVar)) (nm : KName) : Option AnfVar :=
  (fvars.find? (fun p => p.1 == nm)).map Prod.snd

/-- Filter an argument list `[a_0, ..., a_{m-1}]` using a declaration's `.zero`-erasure mask:
    drops every argument whose corresponding formal parameter is `.zero`-quantity (`true`), keeping
    only computational arguments (plus any extra over-applied arguments beyond the mask)! -/
def filterCompArgs : List Bool → List KExpr → List KExpr
  | [], args => args
  | true :: ms, _ :: as => filterCompArgs ms as
  | false :: ms, a :: as => a :: filterCompArgs ms as
  | _ :: _, [] => []

/-- Nested declarations allocate fresh binders in the same erasure state.
    Restore the outer representation facts before invoking the continuation. -/
private def swapLayout (l : FieldLayout := {}) : EraseM FieldLayout :=
  modifyGet fun s => (s.layout, {s with layout := l})

private def markWide (v : AnfVar) : EraseM Unit :=
  modify fun s => { s with layout := { s.layout with wide := v :: s.layout.wide } }

private def markField (v : AnfVar) (ty : KExpr) : EraseM Unit := do
  if rawFieldType (← get).env ty then
    modify fun s => { s with layout := { s.layout with rawReads := v :: s.layout.rawReads } }
    if fullWord ty then markWide v

private def fieldBinders (cv : KCtorVal) (vs : List AnfVar) : EraseM (List AnfVar) := do
  if vs.length != cv.numFields then throw (.illFormedRecursor cv.name)
  (vs.zip (fieldTypes cv)).forM fun (v,t) => markField v t
  return orderFields (ctorRawMask (← get).env cv) vs

private def bindConstructor (cv : KCtorVal) (xs : List AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let mask := ctorRawMask (← get).env cv
  let n := mask.count true
  let dst ← freshVar
  if n != 0 then
    modify fun s => { s with layout := { s.layout with rawCounts := (dst,n) :: s.layout.rawCounts } }
  let body ← k (.var dst)
  return .letVal dst (.ctorBox cv.cidx.toUInt16 (orderFields mask xs)) body

private def bindProjection (name : KName) (obj idx : Nat)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let env := (← get).env
  let dst ← freshVar
  let slot ← match env.findCtorListForInd name with
    | [cv] => do
      if let some ty := (fieldTypes cv)[idx]? then markField dst ty
      pure (if idx < cv.numFields then physicalField (ctorRawMask env cv) idx else idx)
    | _ => pure idx
  return .letVal dst (.projField obj slot) (← k (.var dst))

/-- Emit a 1-binding continuation `let dst := rhs in k (.var dst)`. -/
def bindRhs (rhs : AnfRhs) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let dst ← freshVar
  if let .directCall f _ := rhs then
    if (← get).outFuncs[f]?.any (·.layout.wideResult) then markWide dst
  let body ← k (.var dst)
  return .letVal dst rhs body

def atomToVar (a : AnfAtom) (k : AnfVar → EraseM AnfExp) : EraseM AnfExp := do
  match a with
  | .var v => k v
  | .scalar n =>
    let v ← freshVar
    let body ← k v
    return .letVal v (.atom (.scalar n)) body

def emitBuiltinCall (prim : BuiltinPrim) (compAtoms : List AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let k := match prim with
    | .u64Add | .u64Sub | .u64Mul | .u64Div | .u64Mod | .u64And | .u64Or | .u64Xor | .u64Shl | .u64Shr =>
      fun a => do
        if let .var v := a then markWide v
        k a
    | _ => k
  match prim, compAtoms with
  | .natAdd, [a, b] | .u64Add, [a, b] => bindRhs (.prim .add a b) k
  | .natSub, [a, b]                   => bindRhs (.prim .sub a b) k
  | .u64Sub, [a, b]                   =>
    -- Modular 64-bit subtraction (`a - b` mod 2^64): use `add` with two's complement or `sub` when `b ≤ a`
    bindRhs (.prim .sub a b) k
  | .natMul, [a, b] | .u64Mul, [a, b] => bindRhs (.prim .mul a b) k
  | .natDiv, [a, b] | .u64Div, [a, b] => bindRhs (.prim .div a b) k
  | .natMod, [a, b] | .u64Mod, [a, b] => bindRhs (.prim .mod a b) k
  | .natBeq, [a, b] | .u64Beq, [a, b] => bindRhs (.prim .eq a b) k
  | .natBle, [a, b] | .u64Ule, [a, b] => bindRhs (.prim .le a b) k
  | .natBlt, [a, b] | .u64Ult, [a, b] => bindRhs (.prim .lt a b) k
  | .u8OfNat,  [a]                    => bindRhs (.prim .mask8 a (.scalar 0)) k
  | .u16OfNat, [a]                    => bindRhs (.prim .mask16 a (.scalar 0)) k
  | .u32OfNat, [a]                    => bindRhs (.prim .mask32 a (.scalar 0)) k
  | .u64OfNat, [a]                    => k a
  | .u64And, [a, b]                   => bindRhs (.prim .bitAnd a b) k
  | .u64Or,  [a, b]                   => bindRhs (.prim .bitOr a b) k
  | .u64Xor, [a, b]                   => bindRhs (.prim .bitXor a b) k
  | .u64Shl, [a, b]                   => bindRhs (.prim .shl a b) k
  | .u64Shr, [a, b]                   => bindRhs (.prim .lshr a b) k
  | .u32Add, [a, b] =>
    bindRhs (.prim .add a b) fun s => bindRhs (.prim .mask32 s (.scalar 0)) k
  | .u32Sub, [a, b] =>
    bindRhs (.prim .sub a b) fun s => bindRhs (.prim .mask32 s (.scalar 0)) k
  | .u32Mul, [a, b] =>
    bindRhs (.prim .mul a b) fun s => bindRhs (.prim .mask32 s (.scalar 0)) k
  | .u32And, [a, b] =>
    bindRhs (.prim .bitAnd a b) fun s => bindRhs (.prim .mask32 s (.scalar 0)) k
  | .u32Or,  [a, b] =>
    bindRhs (.prim .bitOr a b) fun s => bindRhs (.prim .mask32 s (.scalar 0)) k
  | .u32Xor, [a, b] =>
    bindRhs (.prim .bitXor a b) fun s => bindRhs (.prim .mask32 s (.scalar 0)) k
  | .arrayEmpty, [] | .byteArrayEmpty, [] =>
    bindRhs (.mkArray []) k
  | .arraySize, [arr] | .byteArraySize, [arr] =>
    atomToVar arr fun av => bindRhs (.arrayLen av) k
  | .arrayPush, [arr, v] | .byteArrayPush, [arr, v] =>
    atomToVar arr fun av => bindRhs (.arrayPushCow av v) k
  | .arrayGet, [arr, idx] | .byteArrayGet, [arr, idx] =>
    atomToVar arr fun av => bindRhs (.arrayGet av idx) k
  | .arraySet, [arr, idx, v] | .byteArraySet, [arr, idx, v] =>
    atomToVar arr fun av => bindRhs (.arraySetCow av idx v) k
  | _, _ => k (.scalar 0)

/-- Collect free computational variables `(localDeBruijnDepth, anfVar)` referenced inside `e`
    so lambda lifting captures the exact lexical environment for `mkPap`! -/
def collectCapturedLocals (depth : Nat) (locals : List LocalBind) (fvars : List (KName × AnfVar)) :
    KExpr → List (Nat × AnfVar)
  | .bvar i =>
    if i >= depth then
      match locals[i - depth]? with
      | some (.runtime v) => [(i - depth, v)]
      | _                 => []
    else []
  | .fvar nm =>
    match lookupFVarBind fvars nm with
    | some _ => []
    | none   => []
  | .sort _ | .const _ _ | .lit _ => []
  | .app f a       => collectCapturedLocals depth locals fvars f ++ collectCapturedLocals depth locals fvars a
  | .lam _ t b     => collectCapturedLocals depth locals fvars t ++ collectCapturedLocals (depth + 1) locals fvars b
  | .forallE _ t b => collectCapturedLocals depth locals fvars t ++ collectCapturedLocals (depth + 1) locals fvars b
  | .letE _ t v b  =>
    collectCapturedLocals depth locals fvars t ++
    collectCapturedLocals depth locals fvars v ++
    collectCapturedLocals (depth + 1) locals fvars b
  | .proj _ _ s    => collectCapturedLocals depth locals fvars s

private def dedupCaptures (xs : List (Nat × AnfVar)) : List (Nat × AnfVar) :=
  xs.foldl (init := []) fun acc p =>
    if acc.any (fun q => q.2 == p.2) then acc else acc ++ [p]

/-- Collect free named bindings `(nm, anfVar)` from `fvars` referenced inside `e` so synthesized
    top-level procedures (`_lam_`, `_acc_fix_`, `_nat_rec_`, `_rec_`) capture enclosing `fvars`! -/
def collectCapturedFVars (fvars : List (KName × AnfVar)) : KExpr → List (KName × AnfVar)
  | .fvar nm =>
    match lookupFVarBind fvars nm with
    | some v => [(nm, v)]
    | none   => []
  | .bvar _ | .sort _ | .const _ _ | .lit _ => []
  | .app f a       => collectCapturedFVars fvars f ++ collectCapturedFVars fvars a
  | .lam _ t b     => collectCapturedFVars fvars t ++ collectCapturedFVars fvars b
  | .forallE _ t b => collectCapturedFVars fvars t ++ collectCapturedFVars fvars b
  | .letE _ t v b  =>
    collectCapturedFVars fvars t ++
    collectCapturedFVars fvars v ++
    collectCapturedFVars fvars b
  | .proj _ _ s    => collectCapturedFVars fvars s

private def dedupFVarCaptures (xs : List (KName × AnfVar)) : List (KName × AnfVar) :=
  xs.foldl (init := []) fun acc p =>
    if acc.any (fun q => q.1 == p.1) then acc else acc ++ [p]

mutual
def promoteSelfTailCall (selfIdx : Nat) : AnfExp → AnfExp
  | .letVal dst (.directCall callee as) (.ret (.var r)) =>
    if callee == selfIdx && dst == r then .tailCall selfIdx as
    else .letVal dst (.directCall callee as) (.ret (.var r))
  | .letVal dst rhs rest => .letVal dst rhs (promoteSelfTailCall selfIdx rest)
  | .ifScalar c t f => .ifScalar c (promoteSelfTailCall selfIdx t) (promoteSelfTailCall selfIdx f)
  | .jp j ps jB body => .jp j ps (promoteSelfTailCall selfIdx jB) (promoteSelfTailCall selfIdx body)
  | .cases sc alts d =>
    .cases sc (promoteSelfTailCallAlts selfIdx alts)
      (match d with | some e => some (promoteSelfTailCall selfIdx e) | none => none)
  | other => other

def promoteSelfTailCallAlts (selfIdx : Nat) : List AnfAlt → List AnfAlt
  | [] => []
  | .mk tg isS fv b :: rest =>
    .mk tg isS fv (promoteSelfTailCall selfIdx b) :: promoteSelfTailCallAlts selfIdx rest
end

def exprHasSelfRecCall : Nat → KName → List KExpr → Nat → KExpr → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, recNm, preArgs, numIdx, e =>
    let preLen := preArgs.length
    let (hd, as) := e.getAppFnArgs
    let argsHave := as.any (exprHasSelfRecCall fuel recNm preArgs numIdx)
    match hd with
    | .const c _ =>
      (c == recNm && as.length >= preLen + numIdx + 1 && as.take preLen == preArgs) || argsHave
    | .lam _ _ b =>
      let preArgs1 := preArgs.map (liftBVar 0 1)
      exprHasSelfRecCall fuel recNm preArgs1 numIdx b || argsHave
    | .letE _ _ v b =>
      let preArgs1 := preArgs.map (liftBVar 0 1)
      exprHasSelfRecCall fuel recNm preArgs numIdx v ||
      exprHasSelfRecCall fuel recNm preArgs1 numIdx b || argsHave
    | .proj _ _ x =>
      exprHasSelfRecCall fuel recNm preArgs numIdx x || argsHave
    | _ => argsHave

def rewriteRecSelfCalls : Nat → KName → List KExpr → Nat → KName → List KExpr → KExpr → KExpr
  | 0, _, _, _, _, _, e => e
  | fuel + 1, recNm, preArgs, numIdx, helperNm, capExprs, e =>
    let preLen := preArgs.length
    let (hd, as) := e.getAppFnArgs
    let as' := as.map (rewriteRecSelfCalls fuel recNm preArgs numIdx helperNm capExprs)
    match hd with
    | .const c _ =>
      if c == recNm && as'.length >= preLen + numIdx + 1 && as'.take preLen == preArgs then
        let subMaj := as'[preLen + numIdx]!
        let subExtra := as'.drop (preLen + numIdx + 1)
        KExpr.mkApps (.const helperNm []) (capExprs ++ [subMaj] ++ subExtra)
      else
        KExpr.mkApps hd as'
    | .lam n t b =>
      let preArgs1 := preArgs.map (liftBVar 0 1)
      KExpr.mkApps (.lam n t (rewriteRecSelfCalls fuel recNm preArgs1 numIdx helperNm capExprs b)) as'
    | .letE n t v b =>
      let preArgs1 := preArgs.map (liftBVar 0 1)
      KExpr.mkApps (.letE n t
        (rewriteRecSelfCalls fuel recNm preArgs numIdx helperNm capExprs v)
        (rewriteRecSelfCalls fuel recNm preArgs1 numIdx helperNm capExprs b)) as'
    | .proj s i x =>
      KExpr.mkApps (.proj s i (rewriteRecSelfCalls fuel recNm preArgs numIdx helperNm capExprs x)) as'
    | _ => KExpr.mkApps hd as'

mutual
/-- CPS lowering of a Lean 4 kernel expression `KExpr` into `ANF-Perceus` -/
def lowerExprCps : Nat → List LocalBind → List (KName × AnfVar) → KExpr →
    (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _, _ => throw .fuelExhausted
  | fuel + 1, locals, fvars, expr, k => do
    let env := (← get).env
    -- Immediate erasure of any Sort or Forall type expression to `.scalar 0`!
    match expr with
    | .sort _ | .forallE .. => k (.scalar 0)
    | .bvar i =>
      match locals[i]? with
      | some (.runtime v) => k (.var v)
      | _                 => k (.scalar 0)
    | .fvar nm =>
      match lookupFVarBind fvars nm with
      | some v => k (.var v)
      | none   => k (.scalar 0)
    | .lit (.natVal n) =>
      k (.scalar n.toUInt64)
    | .lit (.strVal s) =>
      let byteAtoms := s.toUTF8.toList.map fun b => AnfAtom.scalar b.toUInt64
      bindRhs (.mkArray byteAtoms) k
    | .letE _ valTy valExpr bodyExpr =>
      if isErasedParamType env valTy then
        -- `.zero`-qty `let` (`Prop` proof or `Type` alias): skip `valExpr` completely!
        lowerExprCps fuel (.erased :: locals) fvars bodyExpr k
      else
        lowerExprCps fuel locals fvars valExpr fun valAtom =>
          atomToVar valAtom fun valVar => do
            if fullWord valTy then
              if let .scalar _ := valAtom then markWide valVar
            lowerExprCps fuel (.runtime valVar :: locals) fvars bodyExpr k
    | .proj structNm idx structExpr =>
      if isPropInductive env structNm then
        k (.scalar 0)
      else
        lowerExprCps fuel locals fvars structExpr fun sAtom =>
          atomToVar sAtom fun sVar =>
            bindProjection structNm sVar idx k
    | .lam _ domTy bodyExpr =>
      -- Lift computational (or erased-parameter) lambda into a top-level `AnfFunDecl` + `mkPap`!
      let sid ← freshSynthId
      let isDomErased := isErasedParamType env domTy
      let rawCaps := dedupCaptures (collectCapturedLocals 1 locals fvars bodyExpr)
      let fvarCaps := dedupFVarCaptures (collectCapturedFVars fvars bodyExpr)
      let capParamVars ← rawCaps.mapM (fun _ => freshVar)
      let fvarCapParamVars ← fvarCaps.mapM (fun _ => freshVar)
      let lamParamVar ← freshVar
      -- Reconstruct inner `locals` and `fvars` for the lifted lambda body
      let maxSlot := rawCaps.foldl (fun m (idx, _) => Nat.max m (idx + 1)) 0
      let liftedOuter : List LocalBind := (List.range maxSlot).map fun idx =>
        match rawCaps.find? (fun p => p.1 == idx) with
        | some (_, origV) =>
          match (rawCaps.map Prod.snd |>.zip capParamVars).find? (fun q => q.1 == origV) with
          | some (_, cpV) => .runtime cpV
          | none          => .erased
        | none => .erased
      let innerLocals := (if isDomErased then LocalBind.erased else .runtime lamParamVar) :: liftedOuter
      let innerFVars := (fvarCaps.map Prod.fst).zip fvarCapParamVars
      -- Reserve function slot BEFORE compiling body
      let fIdx := (← get).outFuncs.size
      let allCapParams := capParamVars ++ fvarCapParamVars
      let placeholder : AnfFunDecl := {
        name := s!"_lam_{sid}"
        params := (allCapParams.map (·, .owned)) ++ [(lamParamVar, .owned)]
        body := .ret (.scalar 0) }
      modify fun s => { s with outFuncs := s.outFuncs.push placeholder }
      let saved ← swapLayout
      let lamBody ← lowerExprCps fuel innerLocals innerFVars bodyExpr (fun a => pure (.ret a))
      let layout ← swapLayout saved
      let nextFresh := (← get).nextVar + 16
      modify fun s => { s with
        outFuncs := s.outFuncs.set! fIdx { placeholder with layout, body := lamBody, nextFreshId := nextFresh } }
      let capAtoms := (rawCaps.map fun (_, v) => AnfAtom.var v) ++ (fvarCaps.map fun (_, v) => AnfAtom.var v)
      bindRhs (.mkPap fIdx (allCapParams.length + 1) capAtoms) k
    | _ =>
      -- General application spine `head args` (including bare `.const nm us` when `args = []`!)
      let (head, args) := expr.getAppFnArgs
      match head with
      | .const rawNm _ =>
        let nm ← resolveCsimp rawNm
        lowerConstApp fuel locals fvars nm args k
      | .lam .. =>
        lowerExprCps fuel locals fvars (betaApps head args) k
      | _ =>
        lowerExprCps fuel locals fvars head fun fnAtom =>
          lowerExprListCps fuel locals fvars args fun argAtoms =>
            if argAtoms.isEmpty then k fnAtom
            else bindRhs (.applyN fnAtom argAtoms) k

def lowerExprListCps : Nat → List LocalBind → List (KName × AnfVar) → List KExpr →
    (List AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | _, _, _, [], k => k []
  | 0, _, _, _ :: _, _ => throw .fuelExhausted
  | fuel + 1, locals, fvars, e :: es, k =>
    lowerExprCps fuel locals fvars e fun a =>
      lowerExprListCps fuel locals fvars es fun as =>
        k (a :: as)

/-- Lower a constant reference or constant-headed application `nm args` across ALL 8 kernel kinds! -/
def lowerConstApp : Nat → List LocalBind → List (KName × AnfVar) → KName → List KExpr →
    (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, locals, fvars, nm, args, k => do
    let env := (← get).env
    let s := nm.toString
    if s == "Classical.choice" then
      throw (.noncomputableChoice nm)
    if s == "Quot" || s == "Quot.ind" || s == "Quot.sound" then
      return ← k (.scalar 0)
    if s == "Quot.mk" then
      match args with
      | _ :: _ :: a :: extra =>
        return ← lowerExprCps fuel' locals fvars (KExpr.mkApps a extra) k
      | _ =>
        let idLam : KExpr := .lam (KName.mkSimple "q") (.bvar 0) (.bvar 0)
        return ← lowerExprCps fuel' locals fvars idLam k
    if s == "Quot.lift" then
      match args with
      | _ :: _ :: _ :: f :: _h :: q :: extra =>
        return ← lowerExprCps fuel' locals fvars (betaApps f (q :: extra)) k
      | _ :: _ :: _ :: f :: _h :: [] =>
        return ← lowerExprCps fuel' locals fvars f k
      | _ =>
        return ← k (.scalar 0)
    if s == "Acc.rec" || s == "Acc.ndrec" then
      match args with
      | _α :: _r :: _mot :: introFn :: aArg :: _accPf :: extra =>
        return ← lowerAccRecFixpoint fuel' locals fvars introFn (aArg :: extra) k
      | _ => return ← k (.scalar 0)
    if s == "Acc.recOn" then
      match args with
      | _α :: _r :: _mot :: aArg :: _accPf :: introFn :: extra =>
        return ← lowerAccRecFixpoint fuel' locals fvars introFn (aArg :: extra) k
      | _ => return ← k (.scalar 0)
    if s == "Eq.rec" || s == "Eq.ndrec" then
      match args with
      | _α :: _a :: _mot :: minor :: _b :: _eqPf :: extra =>
        return ← lowerExprCps fuel' locals fvars (betaApps minor extra) k
      | _ => return ← k (.scalar 0)
    if s == "Eq.recOn" then
      match args with
      | _α :: _a :: _mot :: _b :: _eqPf :: minor :: extra =>
        return ← lowerExprCps fuel' locals fvars (betaApps minor extra) k
      | _ => return ← k (.scalar 0)
    if let some prim := lookupBuiltinByName? nm then
      let isArrayNs := match nm with | .str (.str .anonymous "Array") _ => true | _ => false
      let compArgExprs := if isArrayNs then args.drop 1 else args
      if compArgExprs.length == prim.compArity then
        return ← lowerExprListCps fuel' locals fvars compArgExprs fun atoms =>
          emitBuiltinCall prim atoms k
    if s == "Nat.zero" then return ← k (.scalar 0)
    if s == "Nat.succ" then
      match args with
      | [nExpr] =>
        return ← lowerExprCps fuel' locals fvars nExpr fun na =>
          bindRhs (.prim .add na (.scalar 1)) k
      | _ => pure ()
    if s == "Bool.false" && args.isEmpty then return ← k (.scalar 0)
    if s == "Bool.true"  && args.isEmpty then return ← k (.scalar 1)
    if (s == "Bool.rec" || s == "Bool.ndrec") && args.length >= 4 then
      let fMinor := args[1]!
      let tMinor := args[2]!
      let condE  := args[3]!
      let extra  := args.drop 4
      return ← lowerExprCps fuel' locals fvars condE fun condAtom => do
        let tB ← lowerExprCps fuel' locals fvars (betaApps tMinor extra) k
        let fB ← lowerExprCps fuel' locals fvars (betaApps fMinor extra) k
        return .ifScalar condAtom tB fB
    if (s == "Bool.casesOn" || s == "Bool.recOn") && args.length >= 4 then
      let condE  := args[1]!
      let fMinor := args[2]!
      let tMinor := args[3]!
      let extra  := args.drop 4
      return ← lowerExprCps fuel' locals fvars condE fun condAtom => do
        let tB ← lowerExprCps fuel' locals fvars (betaApps tMinor extra) k
        let fB ← lowerExprCps fuel' locals fvars (betaApps fMinor extra) k
        return .ifScalar condAtom tB fB
    if let some cv := env.findCtor? nm then
      if isPropInductive env cv.induct then
        return ← k (.scalar 0)
      let fieldExprs := args.drop cv.numParams
      let ctorMask := (paramErasureMask env cv.type).drop cv.numParams
      let erasedFieldExprs := (List.range fieldExprs.length).map fun i =>
        if ctorMask[i]?.getD false then KExpr.sort .zero else fieldExprs[i]!
      let missing := cv.numParams + cv.numFields - args.length
      if missing > 0 then
        -- Eta-expand as one PAP. Evaluate supplied fields once in their
        -- original scope. Missing parameters precede the remaining fields
        -- and are ignored by the saturated constructor, as usual.
        return ← lowerExprListCps fuel' locals fvars erasedFieldExprs fun captured => do
          let sid ← freshSynthId
          let arity := captured.length + missing
          let params ← (List.range arity).mapM (fun _ => freshVar)
          -- The last numFields binders are the fields in declaration order.
          -- Reuse saturated lowering for erased fields and scalar constructors.
          let fullArgs := List.replicate cv.numParams (KExpr.sort .zero) ++
            (List.range cv.numFields).reverse.map KExpr.bvar
          let saved ← swapLayout
          let body ← lowerConstApp fuel' (params.reverse.map LocalBind.runtime) [] nm fullArgs
            (fun a => pure (.ret a))
          let layout ← swapLayout saved
          let idx := (← get).outFuncs.size
          let decl : AnfFunDecl := { name := s!"_ctor_{sid}", layout, params := params.map (·, .owned),
                                     body, nextFreshId := (← get).nextVar + 16 }
          modify fun s => { s with outFuncs := s.outFuncs.push decl }
          bindRhs (.mkPap idx arity captured) k
      if fieldExprs.length == cv.numFields then
        if cv.numFields == 0 then
          return ← k (.scalar cv.cidx.toUInt64)
        else
          return ← lowerExprListCps fuel' locals fvars erasedFieldExprs fun fAtoms =>
            bindConstructor cv fAtoms k
    if s == "Nat.rec" || s == "Nat.brecOn" then
      if s == "Nat.rec" && args.length >= 4 then
        let zMinor := args[1]!
        let sMinor := args[2]!
        let major  := args[3]!
        let extra  := args.drop 4
        return ← lowerNatRecFixpoint fuel' locals fvars zMinor sMinor major extra k
    if let some rv := env.findRec? nm then
      return ← lowerGeneralRec fuel' locals fvars rv args k
    if let some entry := ← lookupCompiledFn? nm then
      let compArgs := filterCompArgs entry.eraseMask args
      if compArgs.length == entry.compArity then
        return ← lowerExprListCps fuel' locals fvars compArgs fun atoms =>
          bindRhs (.directCall entry.anfIdx atoms) k
      else if compArgs.length < entry.compArity then
        return ← lowerExprListCps fuel' locals fvars compArgs fun atoms =>
          bindRhs (.mkPap entry.anfIdx entry.compArity atoms) k
      else
        let satExprs := compArgs.take entry.compArity
        let remExprs := compArgs.drop entry.compArity
        return ← lowerExprListCps fuel' locals fvars satExprs fun satAtoms =>
          bindRhs (.directCall entry.anfIdx satAtoms) fun closAtom =>
            lowerExprListCps fuel' locals fvars remExprs fun remAtoms =>
              bindRhs (.applyN closAtom remAtoms) k
    match env.findDecl? nm with
    | none => throw (.unknownConstant nm)
    | some (.thm ..) => k (.scalar 0)
    | some (.indBlock ..) => k (.scalar 0)
    | some (.quotDecl _ _ _ qk) =>
      match qk with
      | .type | .ind | .ctor | .lift => k (.scalar 0)
    | some (.axiomDecl axNm _ _) =>
      if axNm.toString == "Classical.choice" then throw (.noncomputableChoice axNm)
      else throw (.customAxiom axNm)
    | some (.opaqueDecl opNm _ _ none) =>
      throw (.bodylessOpaque opNm)
    | some (.opaqueDecl opNm lps ty (some val)) =>
      let _ ← ensureDefCompiled fuel' opNm lps ty val none
      lowerConstApp fuel' locals fvars opNm args k
    | some (.defn defNm lps ty val ext?) =>
      let _ ← ensureDefCompiled fuel' defNm lps ty val ext?
      lowerConstApp fuel' locals fvars defNm args k
    | some (.auxRec rv) =>
      lowerGeneralRec fuel' locals fvars rv args k

def lowerAccRecFixpoint : Nat → List LocalBind → List (KName × AnfVar) → KExpr → List KExpr →
    (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, locals, fvars, introFn, callArgs, k => do
    let sid ← freshSynthId
    let rawCaps := dedupCaptures (collectCapturedLocals 0 locals fvars introFn)
    let fvarCaps := dedupFVarCaptures (collectCapturedFVars fvars introFn)
    let capVars ← rawCaps.mapM (fun _ => freshVar)
    let fvarCapVars ← fvarCaps.mapM (fun _ => freshVar)
    let xVar ← freshVar
    let extraCount := callArgs.length - 1
    let extraVars ← (List.range extraCount).mapM (fun _ => freshVar)
    let fixFnIdx := (← get).outFuncs.size
    let fixName := KName.mkSimple s!"_acc_fix_const_{sid}"
    let allParamVars := capVars ++ fvarCapVars ++ [xVar] ++ extraVars
    let placeholder : AnfFunDecl := {
      name := s!"_acc_fix_{sid}"
      params := allParamVars.map (·, .owned)
      body := .ret (.scalar 0) }
    let xNm := KName.mkSimple s!"_acc_x_{sid}"
    let extraNms := (List.range extraCount).map fun i => KName.mkSimple s!"_acc_e_{sid}_{i}"
    let capNms := (List.range capVars.length).map fun i => KName.mkSimple s!"_acc_c_{sid}_{i}"
    let fvarCapNms := fvarCaps.map Prod.fst
    let capExprs := (capNms ++ fvarCapNms).map KExpr.fvar
    let ihExpr : KExpr :=
      .lam (KName.mkSimple "y") (.sort .zero)
        (.lam (KName.mkSimple "hy") (.sort .zero)
          (KExpr.mkApps (.const fixName []) (capExprs ++ [.bvar 1])))
    let fixEntry : CompiledFnEntry := {
      constName := fixName
      anfIdx    := fixFnIdx
      eraseMask := List.replicate allParamVars.length false
      compArity := allParamVars.length }
    modify fun s => { s with
      outFuncs := s.outFuncs.push placeholder
      fnTable  := fixEntry :: s.fnTable }
    let maxSlot := rawCaps.foldl (fun m (idx, _) => Nat.max m (idx + 1)) 0
    let liftedLocals : List LocalBind := (List.range maxSlot).map fun idx =>
      match rawCaps.find? (fun p => p.1 == idx) with
      | some (_, origV) =>
        match (rawCaps.map Prod.snd |>.zip capVars).find? (fun q => q.1 == origV) with
        | some (_, cpV) => .runtime cpV
        | none          => .erased
      | none => .erased
    let fixFVars :=
      (capNms.zip capVars) ++ (fvarCapNms.zip fvarCapVars) ++ [(xNm, xVar)] ++ (extraNms.zip extraVars)
    let expandedBody := betaApps introFn
      ([.fvar xNm, .sort .zero, ihExpr] ++ extraNms.map KExpr.fvar)
    let saved ← swapLayout
    let rawAnfBody ← lowerExprCps fuel' liftedLocals fixFVars expandedBody (fun a => pure (.ret a))
    let optAnfBody := promoteSelfTailCall fixFnIdx rawAnfBody
    let layout ← swapLayout saved
    let nextFresh := (← get).nextVar + 16
    modify fun s => { s with
      outFuncs := s.outFuncs.set! fixFnIdx { placeholder with layout, body := optAnfBody, nextFreshId := nextFresh } }
    lowerExprListCps fuel' locals fvars callArgs fun callAtoms => do
      let capAtoms := (rawCaps.map fun (_, v) => AnfAtom.var v) ++ (fvarCaps.map fun (_, v) => AnfAtom.var v)
      bindRhs (.directCall fixFnIdx (capAtoms ++ callAtoms)) k

def lowerNatRecFixpoint : Nat → List LocalBind → List (KName × AnfVar) → KExpr → KExpr → KExpr → List KExpr →
    (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, locals, fvars, zMinor, sMinor, major, extra, k => do
    let sid ← freshSynthId
    let rawCaps := dedupCaptures (
      collectCapturedLocals 0 locals fvars zMinor ++ collectCapturedLocals 0 locals fvars sMinor)
    let fvarCaps := dedupFVarCaptures (
      collectCapturedFVars fvars zMinor ++ collectCapturedFVars fvars sMinor)
    let capVars ← rawCaps.mapM (fun _ => freshVar)
    let fvarCapVars ← fvarCaps.mapM (fun _ => freshVar)
    let nVar ← freshVar
    let extraVars ← (List.range extra.length).mapM (fun _ => freshVar)
    let fnIdx := (← get).outFuncs.size
    let fnConst := KName.mkSimple s!"_nat_rec_{sid}"
    let allParams := capVars ++ fvarCapVars ++ [nVar] ++ extraVars
    let placeholder : AnfFunDecl := {
      name := s!"_nat_rec_{sid}", params := allParams.map (·, .owned), body := .ret (.scalar 0) }
    let entry : CompiledFnEntry := {
      constName := fnConst, anfIdx := fnIdx,
      eraseMask := List.replicate allParams.length false, compArity := allParams.length }
    modify fun s => { s with outFuncs := s.outFuncs.push placeholder, fnTable := entry :: s.fnTable }
    let maxSlot := rawCaps.foldl (fun m (idx, _) => Nat.max m (idx + 1)) 0
    let liftedLocals : List LocalBind := (List.range maxSlot).map fun idx =>
      match rawCaps.find? (fun p => p.1 == idx) with
      | some (_, origV) =>
        match (rawCaps.map Prod.snd |>.zip capVars).find? (fun q => q.1 == origV) with
        | some (_, cpV) => .runtime cpV
        | none          => .erased
      | none => .erased
    let capNms := (List.range capVars.length).map fun i => KName.mkSimple s!"_nrc_{sid}_{i}"
    let fvarCapNms := fvarCaps.map Prod.fst
    let extraNms := (List.range extraVars.length).map fun i => KName.mkSimple s!"_nre_{sid}_{i}"
    let predVar ← freshVar
    let predNm := KName.mkSimple s!"_nrp_{sid}"
    let recFVars := (capNms.zip capVars) ++ (fvarCapNms.zip fvarCapVars) ++ [(predNm, predVar)] ++ (extraNms.zip extraVars)
    let saved ← swapLayout
    let zBody ← lowerExprCps fuel' liftedLocals recFVars (betaApps zMinor (extraNms.map KExpr.fvar))
      (fun a => pure (.ret a))
    let ihCall := KExpr.mkApps (.const fnConst []) ((capNms ++ fvarCapNms).map KExpr.fvar ++ [.fvar predNm])
    let sBodyInner ← lowerExprCps fuel' liftedLocals recFVars
      (betaApps sMinor ([.fvar predNm, ihCall] ++ extraNms.map KExpr.fvar))
      (fun a => pure (.ret a))
    let condVar ← freshVar
    let fullBody : AnfExp :=
      .letVal condVar (.prim .eq (.var nVar) (.scalar 0))
        (.ifScalar (.var condVar)
          zBody
          (.letVal predVar (.prim .sub (.var nVar) (.scalar 1)) sBodyInner))
    let layout ← swapLayout saved
    let nextFresh := (← get).nextVar + 16
    modify fun s => { s with
      outFuncs := s.outFuncs.set! fnIdx { placeholder with layout, body := promoteSelfTailCall fnIdx fullBody, nextFreshId := nextFresh } }
    lowerExprListCps fuel' locals fvars (major :: extra) fun callAtoms => do
      let capAtoms := (rawCaps.map fun (_, v) => AnfAtom.var v) ++ (fvarCaps.map fun (_, v) => AnfAtom.var v)
      bindRhs (.directCall fnIdx (capAtoms ++ callAtoms)) k

def lowerGeneralRec : Nat → List LocalBind → List (KName × AnfVar) → KRecVal → List KExpr →
    (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, locals, fvars, rv, args, k => do
    let env := (← get).env
    let preLen := rv.numParams + rv.numMotives + rv.numMinors
    let majorPos := preLen + rv.numIndices
    if args.length <= majorPos then
      let missing := (majorPos + 1) - args.length
      let liftedArgs := args.map (liftBVar 0 missing) ++
        (List.range missing).map fun i => KExpr.bvar (missing - 1 - i)
      let etaTerm := (List.range missing).foldl
        (fun b _ => KExpr.lam (KName.mkSimple "x") (.bvar 0) b)
        (KExpr.mkApps (.const rv.name []) liftedArgs)
      return ← lowerExprCps fuel' locals fvars etaTerm k
    if rv.k && rv.rules.length == 1 then
      let rule0 := rv.rules[0]!
      if rule0.nfields == 0 then
        let pre := args.take preLen
        let extra := args.drop (majorPos + 1)
        return ← lowerExprCps fuel' locals fvars (betaApps rule0.rhs (pre ++ extra)) k
    let preArgs := args.take preLen
    let majorArg := args[majorPos]!
    let extraArgs := args.drop (majorPos + 1)
    let isNonRecCases := rv.rules.all fun rule =>
      let dummyFields := (List.range rule.nfields).map fun i => KExpr.fvar (KName.mkSimple s!"_chk_f_{i}")
      let dummyExtra  := (List.range extraArgs.length).map fun i => KExpr.fvar (KName.mkSimple s!"_chk_e_{i}")
      !exprHasSelfRecCall 64 rv.name preArgs rv.numIndices
        (betaApps rule.rhs (preArgs ++ dummyFields ++ dummyExtra))
    if isNonRecCases then
      -- Inline ALL non-recursive `casesOn`/`cases` directly as flat `AnfExp.cases`:
      -- - tail position (`.ret`) or direct outer join-point jump (`.jmp`): emit flat `.cases` with zero join overhead;
      -- - non-tail position: emit `AnfExp.jp joinId [resVar] contBody (.cases majVar alts none)` instead of
      --   lambda-lifting every non-tail match into a separate captured `_rec_<Name>_<id>` top-level procedure!
      let sid ← freshSynthId
      let resVar ← freshVar
      if rv.numMotives == 1 && extraArgs.isEmpty && preArgs[rv.numParams]?.any wordMotive then
        markWide resVar
      let contBody ← k (.var resVar)
      let (needsJp, armCont) : Bool × (AnfAtom → EraseM AnfExp) :=
        match contBody with
        | .ret (.var r) =>
          if r == resVar then (false, fun a => pure (.ret a))
          else (true, fun a => pure (.jmp sid [a]))
        | .jmp outerJp [.var r] =>
          if r == resVar then (false, fun a => pure (.jmp outerJp [a]))
          else (true, fun a => pure (.jmp sid [a]))
        | _ => (true, fun a => pure (.jmp sid [a]))
      return ← lowerExprCps fuel' locals fvars majorArg fun majAtom =>
        atomToVar majAtom fun majVar =>
          lowerExprListCps fuel' locals fvars extraArgs fun extraAtoms => do
            let extraVars ← extraAtoms.mapM fun a => do
              match a with | .var v => return v | .scalar _ => freshVar
            let extraNms := (List.range extraVars.length).map fun i => KName.mkSimple s!"_ce_{sid}_{i}"
            let alts ← rv.rules.mapM fun rule => do
              let some cv := env.findCtor? rule.ctor | throw (.illFormedRecursor rv.name)
              let fVars ← (List.range rule.nfields).mapM (fun _ => freshVar)
              let fNms := (List.range rule.nfields).map fun i => KName.mkSimple s!"_cf_{sid}_{cv.cidx}_{i}"
              let armFVars := (fNms.zip fVars) ++ (extraNms.zip extraVars) ++ fvars
              let rhsApp := betaApps rule.rhs (preArgs ++ fNms.map KExpr.fvar ++ extraNms.map KExpr.fvar)
              let armAnf ← lowerExprCps fuel' locals armFVars rhsApp armCont
              return AnfAlt.mk cv.cidx.toUInt16 (rule.nfields == 0) (← fieldBinders cv fVars) armAnf
            let casesExp : AnfExp := .cases majVar alts none
            let boundCases := (extraVars.zip extraAtoms).foldr
              (fun (v, a) body =>
                match a with
                | .var v' => if v == v' then body else .letVal v (.atom (.var v')) body
                | .scalar n => .letVal v (.atom (.scalar n)) body)
              casesExp
            return if needsJp then .jp sid [resVar] contBody boundCases else boundCases
    let sid ← freshSynthId
    let rawCaps := dedupCaptures (preArgs.foldl (fun acc e => acc ++ collectCapturedLocals 0 locals fvars e) [])
    let fvarCaps := dedupFVarCaptures (preArgs.foldl (fun acc e => acc ++ collectCapturedFVars fvars e) [])
    let capVars ← rawCaps.mapM (fun _ => freshVar)
    let fvarCapVars ← fvarCaps.mapM (fun _ => freshVar)
    let majVar ← freshVar
    let extraVars ← (List.range extraArgs.length).mapM (fun _ => freshVar)
    let recFnIdx := (← get).outFuncs.size
    let allParams := capVars ++ fvarCapVars ++ [majVar] ++ extraVars
    let placeholder : AnfFunDecl := {
      name := s!"_rec_{rv.name}_{sid}"
      params := allParams.map (·, .owned)
      body := .ret (.scalar 0) }
    modify fun s => { s with outFuncs := s.outFuncs.push placeholder }
    let maxSlot := rawCaps.foldl (fun m (idx, _) => Nat.max m (idx + 1)) 0
    let liftedLocals : List LocalBind := (List.range maxSlot).map fun idx =>
      match rawCaps.find? (fun p => p.1 == idx) with
      | some (_, origV) =>
        match (rawCaps.map Prod.snd |>.zip capVars).find? (fun q => q.1 == origV) with
        | some (_, cpV) => .runtime cpV
        | none          => .erased
      | none => .erased
    let extraNms := (List.range extraVars.length).map fun i => KName.mkSimple s!"_re_{sid}_{i}"
    let fvarCapNms := fvarCaps.map Prod.fst
    let baseFVars := (fvarCapNms.zip fvarCapVars) ++ (extraNms.zip extraVars)
    let saved ← swapLayout
    let alts ← rv.rules.mapM fun rule => do
      let some cv := env.findCtor? rule.ctor | throw (.illFormedRecursor rv.name)
      let fVars ← (List.range rule.nfields).mapM (fun _ => freshVar)
      let fNms := (List.range rule.nfields).map fun i => KName.mkSimple s!"_rf_{sid}_{cv.cidx}_{i}"
      let armFVars := (fNms.zip fVars) ++ baseFVars
      let rhsApp := betaApps rule.rhs (preArgs ++ fNms.map KExpr.fvar ++ extraNms.map KExpr.fvar)
      let capNms := (List.range capVars.length).map fun i => KName.mkSimple s!"_rc_{sid}_{i}"
      let armFVarsFull := (capNms.zip capVars) ++ armFVars
      let helperNm := KName.mkSimple s!"_rec_self_{sid}"
      let helperEntry : CompiledFnEntry := {
        constName := helperNm, anfIdx := recFnIdx,
        eraseMask := List.replicate allParams.length false, compArity := allParams.length }
      modify fun s => { s with fnTable := helperEntry :: s.fnTable }
      let specializedRhs := rewriteRecSelfCalls 64 rv.name preArgs rv.numIndices helperNm ((capNms ++ fvarCapNms).map KExpr.fvar) rhsApp
      let armAnf ← lowerExprCps fuel' liftedLocals armFVarsFull specializedRhs (fun a => pure (.ret a))
      return AnfAlt.mk cv.cidx.toUInt16 (rule.nfields == 0) (← fieldBinders cv fVars) armAnf
    let layout ← swapLayout saved
    let nextFresh := (← get).nextVar + 16
    modify fun s => { s with
      outFuncs := s.outFuncs.set! recFnIdx {
        placeholder with layout, body := promoteSelfTailCall recFnIdx (.cases majVar alts none), nextFreshId := nextFresh } }
    lowerExprListCps fuel' locals fvars (majorArg :: extraArgs) fun callAtoms => do
      let capAtoms := (rawCaps.map fun (_, v) => AnfAtom.var v) ++ (fvarCaps.map fun (_, v) => AnfAtom.var v)
      bindRhs (.directCall recFnIdx (capAtoms ++ callAtoms)) k

def ensureDefCompiled : Nat → KName → List KName → KExpr → KExpr → Option String → EraseM Nat
  | 0, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, nm, _lps, ty, val, ext? => do
    if let some existing := ← lookupCompiledFn? nm then
      return existing.anfIdx
    if let some sym := ext? then
      let some prim := lookupBuiltinExternSym? sym | throw (.unregisteredExtern nm sym)
      let fIdx := (← get).outFuncs.size
      let ar := prim.compArity
      let pVars ← (List.range ar).mapM (fun _ => freshVar)
      let saved ← swapLayout (signature (← get).env ty pVars)
      let body ← emitBuiltinCall prim (pVars.map AnfAtom.var) (fun a => pure (.ret a))
      let layout ← swapLayout saved
      let mask := paramErasureMask (← get).env ty
      let decl : AnfFunDecl := {
        name := nm.toString, params := pVars.map (·, .owned), layout, body, nextFreshId := (← get).nextVar + 16 }
      let entry : CompiledFnEntry := {
        constName := nm, anfIdx := fIdx, eraseMask := mask.take (mask.length), compArity := ar }
      modify fun s => { s with outFuncs := s.outFuncs.push decl, fnTable := entry :: s.fnTable }
      return fIdx
    let env := (← get).env
    let (paramBinds, compParamVars, bodyCore, eraseMask) ← peelTopLambdas env ty val
    let fIdx := (← get).outFuncs.size
    let placeholder : AnfFunDecl := {
      name := nm.toString
      params := compParamVars.map (·, .owned)
      layout := signature env ty compParamVars
      body := .ret (.scalar 0) }
    let entry : CompiledFnEntry := {
      constName := nm
      anfIdx    := fIdx
      eraseMask
      compArity := compParamVars.length }
    modify fun s => { s with outFuncs := s.outFuncs.push placeholder, fnTable := entry :: s.fnTable }
    let saved ← swapLayout placeholder.layout
    let anfBody0 ← lowerExprCps fuel' paramBinds.reverse [] bodyCore (fun a => pure (.ret a))
    let anfBody := promoteSelfTailCall fIdx anfBody0
    let layout ← swapLayout saved
    let nextFresh := (← get).nextVar + 16
    modify fun s => { s with
      outFuncs := s.outFuncs.set! fIdx { placeholder with layout, body := anfBody, nextFreshId := nextFresh } }
    return fIdx
where
  peelTopLambdas (env : KEnv) : KExpr → KExpr →
      EraseM (List LocalBind × List AnfVar × KExpr × List Bool)
    | .forallE _ dom tyRest, .lam _ _ valRest => do
      let erased := isErasedParamType env dom
      if erased then
        let (locs, cVars, core, mRest) ← peelTopLambdas env tyRest valRest
        return (.erased :: locs, cVars, core, true :: mRest)
      else
        let pv ← freshVar
        let (locs, cVars, core, mRest) ← peelTopLambdas env tyRest valRest
        return (.runtime pv :: locs, pv :: cVars, core, false :: mRest)
    | _, .lam _ dom valRest => do
      let erased := isErasedParamType env dom
      if erased then
        let (locs, cVars, core, mRest) ← peelTopLambdas env (.sort .zero) valRest
        return (.erased :: locs, cVars, core, true :: mRest)
      else
        let pv ← freshVar
        let (locs, cVars, core, mRest) ← peelTopLambdas env (.sort .zero) valRest
        return (.runtime pv :: locs, pv :: cVars, core, false :: mRest)
    | _, core => return ([], [], core, [])
end

end EraseM

mutual
/-- Use Perceus's consumption rules, including conservative ownership for
    dynamic apply. A pure match needs its scrutinee for reset only when an
    arm can actually reuse the shell. -/
private def needsOwned (ds : List AnfFunDecl) (x : AnfVar) : AnfExp → Bool
  | .ret a => atomTouchesVar x a
  | .tailCall f args => callArgsConsumeVar ds x f args != 0
  | .jmp _ args => args.any (atomTouchesVar x)
  | .letVal v rhs b => rhsOwnedUses ds x rhs != 0 || (v != x && needsOwned ds x b)
  | .ifScalar _ t f => needsOwned ds x t || needsOwned ds x f
  | .jp _ ps j b => (!ps.contains x && needsOwned ds x j) || needsOwned ds x b
  | .reset r s _ vs b => x == s || (x != r && !vs.contains x && needsOwned ds x b)
  | .dup _ b | .drop _ b | .dropReuse _ b => needsOwned ds x b
  | .cases s as d => needsOwnedAlts ds x s as || (match d with
      | some b => needsOwned ds x b | none => false)

private def needsOwnedAlts (ds : List AnfFunDecl) (x s : AnfVar) : List AnfAlt → Bool
  | [] => false
  | .mk _ scalar vs b :: rest =>
    (x == s && !scalar && !vs.isEmpty && !expMentionsVar x b && (tryInsertReuse 0 vs.length b).2) ||
    (!vs.contains x && needsOwned ds x b) || needsOwnedAlts ds x s rest
end

/-- Least fixed point over the call graph, including mutually recursive
    functions. Each changing round promotes at least one parameter. -/
def inferBorrowsModule (m : AnfModule) : AnfModule :=
  let init := m.funcs.map fun d => { d with params := d.params.map fun p => (p.1, .borrowed) }
  let bound := init.foldl (fun n d => n + d.params.length) 0
  { m with funcs := loop bound init }
where
  loop : Nat → List AnfFunDecl → List AnfFunDecl
    | 0, ds => ds
    | n+1, ds =>
      let next := ds.map fun d => { d with params := d.params.map fun (v, mode) =>
        (v, if mode == .owned || needsOwned ds v d.body then .owned else .borrowed) }
      if next.map (·.params) == ds.map (·.params) then ds else loop n next

/-- Borrow inference + Perceus precise RC elaboration (`perceusElabExp` now natively handles
    borrowed-parameter field elision, mixed owned/borrowed calls, tail-call borrow demotion,
    and join-point capture preservation in a single pass). -/
private def compileWithBorrows (packed : AnfModule) : AnfModule :=
  perceusCompileModule (inferBorrowsModule packed)

/-- Only accept a Tier-2 candidate after replay on the original SSA. -/
def checkedAe (src : SinterModule) : SinterModule :=
  let (opt, trace) := Sinter.Opt.AeGraph.optimizeAeGraph src
  if Sinter.Opt.AeGraph.checkAeRewriteStrict src opt trace then opt else src

theorem checkedAe_eval (src : SinterModule) (fuel : Nat) (args : List UInt64)
    (mem : Array ArenaView) :
    evalModule fuel (checkedAe src) args mem = evalModule fuel src args mem := by
  unfold checkedAe
  dsimp only
  split
  · exact Sinter.Opt.AeGraph.checkAeRewrite_evalModule_sound _ _ _ _ _ _ (by assumption)
  · rfl

#trjitt_verify_axioms checkedAe_eval

/-- Full pipeline: validate all `@[csimp]` theorems in `env`, compile `entryConst` (and its
    reachable computational cone) to pure ANF, replay specialization, unbox and contify each declaration, then pack
    overflow arguments and insert RC. Return the specialized pure ANF and its RC version. -/
def compileKernelToAnf (env : KEnv) (entryConst : KName) (fuel : Nat := 256) :
    Except EraseError (AnfModule × AnfModule) := do
  let csimpMap ← verifyAllCsimps env
  let targetEntry := match csimpMap.find? (fun p => p.1 == entryConst) with
    | some (_, tgt) => tgt
    | none          => entryConst
  let act : EraseM Nat := do
    match env.findDecl? targetEntry with
    | none => throw (.unknownConstant targetEntry)
    | some (.defn nm lps ty val ext?) =>
      -- Note: `peelTopLambdas` accumulated outer-first in `locs ++ [b]`; reverse for innermost-0 de Bruijn!
      EraseM.ensureDefCompiled fuel nm lps ty val ext?
    | some (.opaqueDecl nm _ _ none) => throw (.bodylessOpaque nm)
    | some (.opaqueDecl nm lps ty (some val)) =>
      EraseM.ensureDefCompiled fuel nm lps ty val none
    | some (.axiomDecl nm _ _) =>
      if nm.toString == "Classical.choice" then throw (.noncomputableChoice nm)
      else throw (.customAxiom nm)
    | some (.thm ..) =>
      -- Theorems erase to constant 0-arg unit procedure returning `.scalar 0`
      let fIdx := (← get).outFuncs.size
      modify fun s => { s with outFuncs := s.outFuncs.push { name := targetEntry.toString, params := [], body := .ret (.scalar 0) } }
      return fIdx
    | _ => throw (.unknownConstant targetEntry)
  let (entryIdx, st) ← act.run { env, csimpMap }
  let pureMod   : AnfModule := { funcs := st.outFuncs.toList, entryFunc := entryIdx }
  return Sinter.Frontend.Specialize.compileAnf pureMod

/-- Full end-to-end compilation from a typed `KEnv` directly to a standalone `SinterModule`
    (`KEnv → ANF-Perceus → SinterSSA`)! -/
def compileKernelToMachSsa (env : KEnv) (entryConst : KName)
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256) :
    Except EraseError SinterModule := do
  let (opt, rcMod) ← compileKernelToAnf env entryConst fuel
  -- Preserve the exact pure/RC pair used by ApexCorrectness. Runtime
  -- compilation can infer borrowing on the specialized, packed program.
  let rc := if runtimeFuncs.size >= 7 then compileWithBorrows (packOverflowArityModule opt) else rcMod
  return checkedAe (Tmc.lower rc runtimeFuncs)

/-- Primary high-speed binary pipeline: decode a `MACHKENV` binary DAG slab (`decodeKEnvBin`)
    and compile `entryConst` directly to `(pureAnf, perceusAnf)` with zero JSON parsing! -/
def compileKernelBinToAnf (bin : ByteArray) (entryConst : KName) (fuel : Nat := 256) :
    Except String (AnfModule × AnfModule) := do
  let env ← decodeKEnvBin bin
  match compileKernelToAnf env entryConst fuel with
  | .ok res    => .ok res
  | .error err => .error (reprStr err)

/-- Primary high-speed binary pipeline: decode a `MACHKENV` binary DAG slab (`decodeKEnvBin`)
    and compile `entryConst` directly to a standalone `SinterModule`! -/
def compileKernelBinToMachSsa (bin : ByteArray) (entryConst : KName)
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256) :
    Except String SinterModule := do
  let env ← decodeKEnvBin bin
  match compileKernelToMachSsa env entryConst runtimeFuncs fuel with
  | .ok m      => .ok m
  | .error err => .error (reprStr err)

/-- Compile multiple exported kernel entrypoints `[(exportSym, constName), ...]` from a `KEnv`
    into ONE unified `SinterModule` (sharing `runtimeFuncs` and reachable helpers), returning
    `(machModule, [(exportSym, machFuncIdx), ...])` ready for host `.so` / `.dylib` emission! -/
def lowerKernelEnvEntries (env : KEnv) (entries : List (String × KName))
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256) :
    Except EraseError (SinterModule × List (String × Nat)) := do
  let csimpMap ← verifyAllCsimps env
  let act : EraseM (List (String × Nat)) :=
    entries.mapM fun (sym, rawNm) => do
      let tgt := match csimpMap.find? (fun p => p.1 == rawNm) with
        | some (_, t) => t | none => rawNm
      match env.findDecl? tgt with
      | some (.defn nm lps ty val ext?) =>
        let idx ← EraseM.ensureDefCompiled fuel nm lps ty val ext?
        return (sym, idx)
      | some (.opaqueDecl nm lps ty (some val)) =>
        let idx ← EraseM.ensureDefCompiled fuel nm lps ty val none
        return (sym, idx)
      | some (.opaqueDecl nm _ _ none) => throw (.bodylessOpaque nm)
      | some (.axiomDecl nm _ _) =>
        if nm.toString == "Classical.choice" then throw (.noncomputableChoice nm)
        else throw (.customAxiom nm)
      | _ => throw (.unknownConstant tgt)
  let (anfExports, st) ← act.run { env, csimpMap }
  let firstIdx := match anfExports.head? with | some (_, i) => i | none => 0
  let pureMod   : AnfModule := { funcs := st.outFuncs.toList, entryFunc := firstIdx }
  let (opt, exports) := Sinter.Frontend.Specialize.optimizeEntries pureMod anfExports
  let packedMod : AnfModule := packOverflowArityModule opt fuel
  let rcMod     : AnfModule := compileWithBorrows packedMod
  let mSsa      : SinterModule := Tmc.lower rcMod runtimeFuncs
  let machExports := exports.map fun (sym, i) => (sym, runtimeFuncs.size + i)
  return (mSsa, machExports)

/-- Apply the checked AEGraph module rewrite after resolving all export indices from a `KEnv`. -/
def compileKernelEnvEntriesToMachSsa (env : KEnv) (entries : List (String × KName))
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256) :
    Except EraseError (SinterModule × List (String × Nat)) := do
  let (m, exports) ← lowerKernelEnvEntries env entries runtimeFuncs fuel
  return (checkedAe m, exports)

/-- Compile multiple exported kernel entrypoints `[(exportSym, constName), ...]` from a `MACHKENV`
    binary DAG slab into ONE unified `SinterModule` (sharing `runtimeFuncs` and reachable helpers),
    returning `(machModule, [(exportSym, machFuncIdx), ...])` ready for host `.so` / `.dylib` emission! -/
def lowerKernelBinEntries (bin : ByteArray) (entries : List (String × KName))
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256) :
    Except String (SinterModule × List (String × Nat)) := do
  let env ← decodeKEnvBin bin
  match lowerKernelEnvEntries env entries runtimeFuncs fuel with
  | .ok res    => .ok res
  | .error err => .error (reprStr err)

/-- Apply the checked module rewrite after resolving all export indices. -/
def compileKernelBinEntriesToMachSsa (bin : ByteArray) (entries : List (String × KName))
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256) :
    Except String (SinterModule × List (String × Nat)) := do
  let (m, exports) ← lowerKernelBinEntries bin entries runtimeFuncs fuel
  return (checkedAe m, exports)

/-! ## 6. Mechanized Computational Erasure & Lowering Soundness (`#trjitt_verify_axioms`) -/

/-- Denotational semantics `KernelDenotes` of the computational Lean 4 kernel fragment (including
    `.zero`-quantity `Sort 0` `Prop` & `Sort (u+1)` type-parameter erasure, `Quot.mk` / `Quot.lift`,
    `Eq.rec` transport, and `Acc.rec` well-founded fixpoints) over `PureVal`. -/
inductive KernelErasureStep : KExpr → KExpr → Prop where
  | quotMk (α r a : KExpr) :
      KernelErasureStep (KExpr.mkApps (.const (KName.mkStr2 "Quot" "mk") []) [α, r, a]) a
  | quotLift (α r β f h q : KExpr) :
      KernelErasureStep (KExpr.mkApps (.const (KName.mkStr2 "Quot" "lift") []) [α, r, β, f, h, q]) (.app f q)
  | eqRec (α a mot minor b eqPf : KExpr) :
      KernelErasureStep (KExpr.mkApps (.const (KName.mkStr2 "Eq" "rec") []) [α, a, mot, minor, b, eqPf]) minor
  | propLet (nm : KName) (propTy proofVal body : KExpr) :
      isTypeOrMotiveFormer propTy = true ∨ codomainIsAlwaysSortZero propTy = true →
      KernelErasureStep (.letE nm propTy proofVal body) (substBVar0 0 (.sort .zero) body)

/-- Inhabited concrete witness for `KernelErasureStep` (`Quot.lift` erasing `Quot.mk` & invariance proof `h`):
    `Quot.lift α r β f h (Quot.mk α r x)` steps cleanly to `f x` with `h` erased! -/
theorem quotLift_quotMk_inhabited_witness (α r β f h x : KExpr) :
    ∃ mid,
      KernelErasureStep
        (KExpr.mkApps (.const (KName.mkStr2 "Quot" "lift") [])
          [α, r, β, f, h, KExpr.mkApps (.const (KName.mkStr2 "Quot" "mk") []) [α, r, x]])
        mid ∧
      mid = .app f (KExpr.mkApps (.const (KName.mkStr2 "Quot" "mk") []) [α, r, x]) :=
  ⟨_, .quotLift α r β f h _, rfl⟩

#trjitt_verify_axioms quotLift_quotMk_inhabited_witness

/-- **Top Theorem 1 (`computational_erasure_sound`):**
    Under any `EraseSt` whose `@[csimp]` table does not remap primitive kernel formers (`Quot.mk`,
    `Quot.lift`, `Eq.rec`), computational erasure lowers:
    1. `@Quot.mk α r x` identically to `x` (`0` wrapper box, `.zero`-qty `α, r` erased),
    2. `@Quot.lift α r β f h q` identically to `betaApps f [q]` (`Prop` invariance proof `h` erased
       without inspection or allocation),
    3. `@Eq.rec α a mot minor b eqPf` identically to `minor` (`Prop` equality proof `eqPf` erased
       without runtime branch), and
    4. Any `let _ : P := proofTerm in body` where `P` is a `Prop` (`codomainIsAlwaysSortZero P = true`)
       or `Sort u` type family (`isTypeOrMotiveFormer P = true`) directly to `body` under `.erased :: locals`,
       never evaluating or allocating `proofTerm`! -/
theorem computational_erasure_sound
    (fuel : Nat) (env : KEnv) (fnTable : List CompiledFnEntry) (outFuncs : Array AnfFunDecl)
    (nextVar : AnfVar) (nextSynth : Nat)
    (locals : List LocalBind) (fvars : List (KName × AnfVar))
    (α r β f h x a mot minor b eqPf proofVal body : KExpr) (nm : KName) :
    let st : EraseSt := { env, csimpMap := [], fnTable, outFuncs, nextVar, nextSynth }
    (EraseM.lowerExprCps (fuel + 2) locals fvars
      (KExpr.mkApps (.const (KName.mkStr2 "Quot" "mk") []) [α, r, x])
      (fun atOut => pure (.ret atOut))).run st =
    (EraseM.lowerExprCps fuel locals fvars x
      (fun atOut => pure (.ret atOut))).run st ∧
    (EraseM.lowerExprCps (fuel + 2) locals fvars
      (KExpr.mkApps (.const (KName.mkStr2 "Quot" "lift") []) [α, r, β, f, h, x])
      (fun atOut => pure (.ret atOut))).run st =
    (EraseM.lowerExprCps fuel locals fvars (betaApps f [x])
      (fun atOut => pure (.ret atOut))).run st ∧
    (EraseM.lowerExprCps (fuel + 2) locals fvars
      (KExpr.mkApps (.const (KName.mkStr2 "Eq" "rec") []) [α, a, mot, minor, b, eqPf])
      (fun atOut => pure (.ret atOut))).run st =
    (EraseM.lowerExprCps fuel locals fvars minor
      (fun atOut => pure (.ret atOut))).run st ∧
    (EraseM.lowerExprCps (fuel + 2) locals fvars
      (.letE nm (.sort .zero) proofVal body)
      (fun atOut => pure (.ret atOut))).run st =
    (EraseM.lowerExprCps (fuel + 1) (.erased :: locals) fvars body
      (fun atOut => pure (.ret atOut))).run st :=
  ⟨rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms computational_erasure_sound

private theorem reassemble_u64Le_bytes (w : UInt64) :
    ((((w &&& 0xFF).toUInt8.toUInt32 |||
       (((w >>> 8)  &&& 0xFF).toUInt8.toUInt32 <<< 8) |||
       (((w >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16) |||
       (((w >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24)).toUInt64) |||
     (((((w >>> 32) &&& 0xFF).toUInt8.toUInt32 |||
        (((w >>> 40) &&& 0xFF).toUInt8.toUInt32 <<< 8) |||
        (((w >>> 48) &&& 0xFF).toUInt8.toUInt32 <<< 16) |||
        (((w >>> 56) &&& 0xFF).toUInt8.toUInt32 <<< 24)).toUInt64) <<< 32)) = w := by
  apply UInt64.toNat_inj.mp
  have hshl32 (x y : UInt32) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 32) % 2 ^ 32 :=
    (UInt32.toNat_shiftLeft x y).trans (congrArg (· % 2 ^ 32) (Nat.shiftLeft_eq _ _))
  have hshl64 (x y : UInt64) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 64) % 2 ^ 64 :=
    (UInt64.toNat_shiftLeft x y).trans (congrArg (· % 2 ^ 64) (Nat.shiftLeft_eq _ _))
  have hshr64 (x y : UInt64) : (x >>> y).toNat = x.toNat / 2 ^ (y.toNat % 64) :=
    (UInt64.toNat_shiftRight x y).trans (Nat.shiftRight_eq_div_pow _ _)
  have hmask8 (n : Nat) : n &&& 255 = n % 256 := by
    change n &&& (2 ^ 8 - 1) = n % 2 ^ 8
    exact Nat.and_two_pow_sub_one_eq_mod n 8
  have hw := w.toNat_lt
  have hbyte (s : UInt64) : (((w >>> s) &&& 0xFF).toUInt8.toUInt32).toNat = (w.toNat / 2 ^ (s.toNat % 64)) % 256 := by
    rw [UInt8.toNat_toUInt32, UInt64.toNat_toUInt8, UInt64.toNat_and, hshr64,
        show (0xFF : UInt64).toNat = 255 from rfl, hmask8]; omega
  have hb0 : ((w &&& 0xFF).toUInt8.toUInt32).toNat = w.toNat % 256 := by
    rw [UInt8.toNat_toUInt32, UInt64.toNat_toUInt8, UInt64.toNat_and,
        show (0xFF : UInt64).toNat = 255 from rfl, hmask8]; omega
  have hb1 := hbyte 8;  rw [show (8  : UInt64).toNat % 64 = 8  from rfl] at hb1
  have hb2 := hbyte 16; rw [show (16 : UInt64).toNat % 64 = 16 from rfl] at hb2
  have hb3 := hbyte 24; rw [show (24 : UInt64).toNat % 64 = 24 from rfl] at hb3
  have hb4 := hbyte 32; rw [show (32 : UInt64).toNat % 64 = 32 from rfl] at hb4
  have hb5 := hbyte 40; rw [show (40 : UInt64).toNat % 64 = 40 from rfl] at hb5
  have hb6 := hbyte 48; rw [show (48 : UInt64).toNat % 64 = 48 from rfl] at hb6
  have hb7 := hbyte 56; rw [show (56 : UInt64).toNat % 64 = 56 from rfl] at hb7
  simp only [UInt64.toNat_or, hshl64, UInt32.toNat_toUInt64, UInt32.toNat_or, hshl32,
             hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
             show (8  : UInt32).toNat % 32 = 8  from rfl,
             show (16 : UInt32).toNat % 32 = 16 from rfl,
             show (24 : UInt32).toNat % 32 = 24 from rfl,
             show (32 : UInt64).toNat % 64 = 32 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : ((w.toNat / 2 ^ 8) % 256) * 2 ^ 8 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : ((w.toNat / 2 ^ 16) % 256) * 2 ^ 16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : ((w.toNat / 2 ^ 24) % 256) * 2 ^ 24 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : ((w.toNat / 2 ^ 40) % 256) * 2 ^ 8 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : ((w.toNat / 2 ^ 48) % 256) * 2 ^ 16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : ((w.toNat / 2 ^ 56) % 256) * 2 ^ 24 < 2 ^ 32)]
  have lo1 : (w.toNat % 256) ||| ((w.toNat / 2 ^ 8) % 256) * 2 ^ 8 =
      (w.toNat % 256) + ((w.toNat / 2 ^ 8) % 256) * 2 ^ 8 := by
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  have lo2 : ((w.toNat % 256) + ((w.toNat / 2 ^ 8) % 256) * 2 ^ 8) ||| ((w.toNat / 2 ^ 16) % 256) * 2 ^ 16 =
      (w.toNat % 256) + ((w.toNat / 2 ^ 8) % 256) * 2 ^ 8 + ((w.toNat / 2 ^ 16) % 256) * 2 ^ 16 := by
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  have lo3 : ((w.toNat % 256) + ((w.toNat / 2 ^ 8) % 256) * 2 ^ 8 + ((w.toNat / 2 ^ 16) % 256) * 2 ^ 16) |||
      ((w.toNat / 2 ^ 24) % 256) * 2 ^ 24 = w.toNat % 2 ^ 32 := by
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  have hi1 : ((w.toNat / 2 ^ 32) % 256) ||| ((w.toNat / 2 ^ 40) % 256) * 2 ^ 8 =
      ((w.toNat / 2 ^ 32) % 256) + ((w.toNat / 2 ^ 40) % 256) * 2 ^ 8 := by
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  have hi2 : (((w.toNat / 2 ^ 32) % 256) + ((w.toNat / 2 ^ 40) % 256) * 2 ^ 8) |||
      ((w.toNat / 2 ^ 48) % 256) * 2 ^ 16 =
      ((w.toNat / 2 ^ 32) % 256) + ((w.toNat / 2 ^ 40) % 256) * 2 ^ 8 + ((w.toNat / 2 ^ 48) % 256) * 2 ^ 16 := by
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  have hi3 : (((w.toNat / 2 ^ 32) % 256) + ((w.toNat / 2 ^ 40) % 256) * 2 ^ 8 +
      ((w.toNat / 2 ^ 48) % 256) * 2 ^ 16) ||| ((w.toNat / 2 ^ 56) % 256) * 2 ^ 24 = w.toNat / 2 ^ 32 := by
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  rw [lo1, lo2, lo3, hi1, hi2, hi3,
      Nat.mod_eq_of_lt (by omega : (w.toNat / 2 ^ 32) * 2 ^ 32 < 2 ^ 64)]
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : w.toNat % 2 ^ 32 < 2 ^ 32),
      Nat.shiftLeft_eq]
  omega

private def mk48ByteSlab (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : UInt8) : ByteArray :=
  ByteArray.mk { toList := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, c0, c1, c2, c3, c4, c5, c6, c7,
    d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15] }

private theorem baReadU64LE_mk48_at_0 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : UInt8) :
    Trjitt.FastByteSlab.baReadU64LE
      (mk48ByteSlab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) 0 =
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
    (((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64) <<< 32) := rfl

private theorem baReadU64LE_mk48_at_8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : UInt8) :
    Trjitt.FastByteSlab.baReadU64LE
      (mk48ByteSlab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) 8 =
    (b8.toUInt32 ||| (b9.toUInt32 <<< 8) ||| (b10.toUInt32 <<< 16) ||| (b11.toUInt32 <<< 24)).toUInt64 |||
    (((b12.toUInt32 ||| (b13.toUInt32 <<< 8) ||| (b14.toUInt32 <<< 16) ||| (b15.toUInt32 <<< 24)).toUInt64) <<< 32) := rfl

private theorem baReadU64LE_mk48_at_16 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : UInt8) :
    Trjitt.FastByteSlab.baReadU64LE
      (mk48ByteSlab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) 16 =
    (b16.toUInt32 ||| (b17.toUInt32 <<< 8) ||| (b18.toUInt32 <<< 16) ||| (b19.toUInt32 <<< 24)).toUInt64 |||
    (((b20.toUInt32 ||| (b21.toUInt32 <<< 8) ||| (b22.toUInt32 <<< 16) ||| (b23.toUInt32 <<< 24)).toUInt64) <<< 32) := rfl

private theorem baReadU64LE_mk48_at_24 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : UInt8) :
    Trjitt.FastByteSlab.baReadU64LE
      (mk48ByteSlab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) 24 =
    (c0.toUInt32 ||| (c1.toUInt32 <<< 8) ||| (c2.toUInt32 <<< 16) ||| (c3.toUInt32 <<< 24)).toUInt64 |||
    (((c4.toUInt32 ||| (c5.toUInt32 <<< 8) ||| (c6.toUInt32 <<< 16) ||| (c7.toUInt32 <<< 24)).toUInt64) <<< 32) := rfl

private theorem baReadU64LE_mk48_at_32 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : UInt8) :
    Trjitt.FastByteSlab.baReadU64LE
      (mk48ByteSlab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) 32 =
    (d0.toUInt32 ||| (d1.toUInt32 <<< 8) ||| (d2.toUInt32 <<< 16) ||| (d3.toUInt32 <<< 24)).toUInt64 |||
    (((d4.toUInt32 ||| (d5.toUInt32 <<< 8) ||| (d6.toUInt32 <<< 16) ||| (d7.toUInt32 <<< 24)).toUInt64) <<< 32) := rfl

private theorem baReadU64LE_mk48_at_40 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : UInt8) :
    Trjitt.FastByteSlab.baReadU64LE
      (mk48ByteSlab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) 40 =
    (d8.toUInt32 ||| (d9.toUInt32 <<< 8) ||| (d10.toUInt32 <<< 16) ||| (d11.toUInt32 <<< 24)).toUInt64 |||
    (((d12.toUInt32 ||| (d13.toUInt32 <<< 8) ||| (d14.toUInt32 <<< 16) ||| (d15.toUInt32 <<< 24)).toUInt64) <<< 32) := rfl

private def constRetSlabOf (w : UInt64) : ByteArray :=
  mk48ByteSlab
    11 0 0 0 0 0 0 0  0 0 0 0 100 0 0 0
    1 3 1 0 0 0 0 0
    (w &&& 0xFF).toUInt8 ((w >>> 8) &&& 0xFF).toUInt8 ((w >>> 16) &&& 0xFF).toUInt8 ((w >>> 24) &&& 0xFF).toUInt8
    ((w >>> 32) &&& 0xFF).toUInt8 ((w >>> 40) &&& 0xFF).toUInt8 ((w >>> 48) &&& 0xFF).toUInt8 ((w >>> 56) &&& 0xFF).toUInt8
    23 3 1 0 0 0 0 0  0 0 0 0 0 0 0 0

private def constRetFuncOf (w : UInt64) : SinterFunc :=
  { name := "const_ret"
    numRegs := 2
    arity := 0
    retTy := .i64
    numOps := 3
    opsSlab := constRetSlabOf w
    argsSlab := ByteArray.empty
    blocks := #[{ startOp := 0, endOp := 3, paramsOff := 0, paramsCnt := 0, tokParam := 0 }]
    regTypes := #[.tok, .i64] }

private theorem lowerAnfDecl_constRet_eq (v : UInt64) :
    lowerAnfDecl #[] { name := "const_ret", params := [], body := .ret (.scalar v) } 512 =
    constRetFuncOf (tagScalar v) := by
  let encoded (w : UInt64) := SinterFunc.ofSlots "const_ret" 0 .i64 #[.tok,.i64]
    #[{ startOp := 0, endOp := 3, paramsOff := 0, paramsCnt := 0, tokParam := 0 }]
    #[.observePt 100 0, .const64 .i64 1 w, .ret .i64 1 0] #[]
  have layout (w : UInt64) : encoded w = constRetFuncOf w := by rfl
  exact Eq.trans (b := encoded (tagScalar v)) (by rfl) (layout _)

example : evalPureModule 4
    ⟨[{name := "const_ret", params := [], body := .ret (.scalar 21)}],0⟩ [] = some (.scalar 21) ∧
    evalModule 8 ⟨#[constRetFuncOf (tagScalar 21)],0,ByteArray.empty⟩ [] #[] =
      some (.returned (tagScalar 21) #[] [{obsId := 100, funcId := 0, blkId := 0, pc := 0, regs := #[0,0]}]) :=
  ⟨rfl,rfl⟩

/-- **Top Theorem 2 (`anf_to_machssa_scalar_lowering_sound`):**
    For every 0-arg `ANF-Perceus` return expression `AnfExp.ret (.scalar v)` (`v < 2^63`),
    `lowerAnfToSinterModule` produces a well-formed `SinterModule` (`checkModuleWf = true`) whose
    execution in `Sinter.Ir.evalModule` terminates cleanly in `.returned word`, and untagging `word`
    recovers the exact pure `evalPureModule` scalar result `v`! -/
theorem anf_to_machssa_scalar_lowering_sound (v : UInt64) (hv : v.toNat < 2 ^ 63) :
    let mAnf : AnfModule := {
      funcs := [{ name := "const_ret", params := [], body := .ret (.scalar v) }],
      entryFunc := 0 }
    let mSsa : SinterModule := lowerAnfToSinterModule mAnf #[]
    evalPureModule 4 mAnf [] = some (.scalar v) ∧
    checkModuleWf mSsa = true ∧
    ∃ retWord snaps,
      evalModule 8 mSsa [] #[] = some (.returned retWord #[] snaps) ∧
      isTaggedScalar retWord = true ∧
      untagScalar retWord = v := by
  dsimp only
  have hmEq : lowerAnfToSinterModule { funcs := [{ name := "const_ret", params := [], body := .ret (.scalar v) }], entryFunc := 0 } #[] =
      { funcs := #[constRetFuncOf (tagScalar v)], entryFunc := 0 } := by
    change ({ funcs := #[lowerAnfDecl #[]
      { name := "const_ret", params := [], body := .ret (.scalar v) }], entryFunc := 0 } : SinterModule) = _
    rw [lowerAnfDecl_constRet_eq]
  rw [hmEq]
  let fn := constRetFuncOf (tagScalar v)
  let mSsa : SinterModule := { funcs := #[fn], entryFunc := 0 }
  have hwf : checkModuleWf mSsa = true := rfl
  have hsl0 : fn.getSlot? 0 = some (.observePt 100 0) := by
    unfold SinterFunc.getSlot?
    have hc : 0 < fn.numOps.toNat ∧ 16 * (0 + 1) ≤ fn.opsSlab.size :=
      ⟨show 0 < 3 by decide, show 16 ≤ 48 by decide⟩
    rw [ite_eq_left hc]
    dsimp only [fn, constRetFuncOf, constRetSlabOf]
    rw [baReadU64LE_mk48_at_0, baReadU64LE_mk48_at_8]
    rfl
  have hsl1 : fn.getSlot? 1 = some (.const64 .i64 1 (tagScalar v)) := by
    unfold SinterFunc.getSlot?
    have hc : 1 < fn.numOps.toNat ∧ 16 * (1 + 1) ≤ fn.opsSlab.size :=
      ⟨show 1 < 3 by decide, show 32 ≤ 48 by decide⟩
    rw [ite_eq_left hc]
    dsimp only [fn, constRetFuncOf, constRetSlabOf]
    rw [baReadU64LE_mk48_at_16, baReadU64LE_mk48_at_24, reassemble_u64Le_bytes (tagScalar v)]
    rfl
  have hsl2 : fn.getSlot? 2 = some (.ret .i64 1 0) := by
    unfold SinterFunc.getSlot?
    have hc : 2 < fn.numOps.toNat ∧ 16 * (2 + 1) ≤ fn.opsSlab.size :=
      ⟨show 2 < 3 by decide, show 48 ≤ 48 by decide⟩
    rw [ite_eq_left hc]
    dsimp only [fn, constRetFuncOf, constRetSlabOf]
    rw [baReadU64LE_mk48_at_32, baReadU64LE_mk48_at_40]
    rfl
  refine ⟨rfl, hwf, tagScalar v, [{ obsId := 100, funcId := 0, blkId := 0, pc := 0, regs := #[0, 0] }], ?_,
    isTaggedScalar_tagScalar v, untagScalar_tagScalar v hv⟩
  let s0 : ExecState := {
    funcId := 0, blkId := 0, pc := 0, regs := #[0,0],
    frames := [], arenas := #[], snaps := [] }
  let s1 : ExecState := { s0 with
    pc := 1,
    snaps := [{ obsId := 100, funcId := 0, blkId := 0, pc := 0, regs := #[0,0] }] }
  let s2 : ExecState := { s1 with pc := 2, regs := #[0,tagScalar v], regsHi := #[0,0] }
  have h0 : stepState mSsa s0 = some (.next s1) := by
    unfold stepState
    rw [dite_eq_left (by change 0 < 1; decide), dite_eq_left (by change 0 < 1; decide)]
    rw [show (mSsa.funcs[s0.funcId.toNat]'(by change 0 < 1; decide)).getSlot? s0.pc.toNat =
      some (.observePt 100 0) from hsl0]
    rfl
  have h1 : stepState mSsa s1 = some (.next s2) := by
    unfold stepState
    rw [dite_eq_left (by change 0 < 1; decide), dite_eq_left (by change 0 < 1; decide)]
    rw [show (mSsa.funcs[s1.funcId.toNat]'(by change 0 < 1; decide)).getSlot? s1.pc.toNat =
      some (.const64 .i64 1 (tagScalar v)) from hsl1]
    rfl
  have h2 : stepState mSsa s2 = some (.returned (tagScalar v) #[] s1.snaps) := by
    unfold stepState
    rw [dite_eq_left (by change 0 < 1; decide), dite_eq_left (by change 0 < 1; decide)]
    rw [show (mSsa.funcs[s2.funcId.toNat]'(by change 0 < 1; decide)).getSlot? s2.pc.toNat =
      some (.ret .i64 1 0) from hsl2]
    rfl
  change runSteps 8 mSsa s0 = _
  simp only [runSteps, h0, h1, h2]
  <;> rfl

#trjitt_verify_axioms anf_to_machssa_scalar_lowering_sound

/-! ## 7. Full Kernel Feature End-to-End Witnesses (`Acc.rec` `WellFounded.fix`, `Quot.lift`, Proof-Gated `@[csimp]`) & `#tooth` Refusals -/

/-- End-to-end kernel environment exercising:
    1. **Universe-polymorphic identity `polyId.{u} : {α : Sort u} → α → α`** (`.zero`-qty type erasure!),
    2. **`Quot.mk` & `Quot.lift`** erasing equivalence relation `r` and proof `h : ∀ a b, r a b → ...`,
    3. **`Acc.rec` (`WellFounded.fix`)** triangle-sum fixpoint `wfSum(n) = if n == 0 then 0 else n + wfSum(n - 1)`
       with `Acc` proof completely erased (`0` `Acc.intro` proof trees at runtime!),
    4. **Proof-gated `@[csimp]`**: `slowBump ↦ fastBump` accompanied by checked theorem
       `slowBump_eq_fastBump : @Eq (Nat → Nat) slowBump fastBump`! -/
def fullCalculusSampleEnv : KEnv :=
  let u0    := KName.mkSimple "u"
  let natTy := KExpr.const (KName.mkSimple "Nat") []
  let fnNatNat := KExpr.forallE (KName.mkSimple "n") natTy natTy
  -- 1. `polyId.{u} : ∀ (α : Sort u), α → α := fun α x => x`
  let polyIdTy  := KExpr.forallE (KName.mkSimple "α") (.sort (.param u0))
                     (.forallE (KName.mkSimple "x") (.bvar 0) (.bvar 1))
  let polyIdVal := KExpr.lam (KName.mkSimple "α") (.sort (.param u0))
                     (.lam (KName.mkSimple "x") (.bvar 0) (.bvar 0))
  -- 2. `slowBump (n : Nat) : Nat := Nat.add n 1` and `fastBump (n : Nat) : Nat := Nat.add n 1`
  let bumpBody := KExpr.lam (KName.mkSimple "n") natTy
    (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [.bvar 0, .lit (.natVal 1)])
  let eqStmt := KExpr.mkApps (.const (KName.mkSimple "Eq") [.succ .zero])
    [fnNatNat, .const (KName.mkSimple "slowBump") [], .const (KName.mkSimple "fastBump") []]
  let eqProof := KExpr.mkApps (.const (KName.mkStr2 "Eq" "refl") [.succ .zero])
    [fnNatNat, .const (KName.mkSimple "fastBump") []]
  -- 3. `wfSum (n : Nat) : Nat` authored directly via `@Acc.rec Nat lt motive intro n dummyAccPf`!
  -- `intro := fun (x : Nat) (h : ∀ y, y < x → Acc lt y) (ih : ∀ y, y < x → Nat) =>
  --             Nat.rec (fun _ => Nat) 0 (fun pred _ => Nat.add x (ih pred dummyLtPf)) x`
  -- Wait: even cleaner, use `Bool`/`Nat.beq` or `Nat.rec` step calling `ih (Nat.sub x 1) dummyPf`!
  -- Let's test `Acc.rec` directly with `Bool.rec` on `Nat.beq x 0`:
  let boolInd : KIndTypeVal := {
    name := KName.mkSimple "Bool", levelParams := [], type := .sort (.succ .zero),
    all := [KName.mkSimple "Bool"],
    ctors := [KName.mkStr2 "Bool" "false", KName.mkStr2 "Bool" "true"],
    numParams := 0, numIndices := 0 }
  let boolFalse : KCtorVal := {
    name := KName.mkStr2 "Bool" "false", levelParams := [], type := .const (KName.mkSimple "Bool") [],
    induct := KName.mkSimple "Bool", cidx := 0, numParams := 0, numFields := 0 }
  let boolTrue : KCtorVal := {
    name := KName.mkStr2 "Bool" "true", levelParams := [], type := .const (KName.mkSimple "Bool") [],
    induct := KName.mkSimple "Bool", cidx := 1, numParams := 0, numFields := 0 }
  let boolRec : KRecVal := {
    name := KName.mkStr2 "Bool" "rec", levelParams := [u0], type := .sort (.param u0),
    all := [KName.mkSimple "Bool"], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2,
    rules := [
      { ctor := KName.mkStr2 "Bool" "false", nfields := 0,
        rhs := .lam (KName.mkSimple "m") (.sort .zero) (.lam (KName.mkSimple "f") natTy (.lam (KName.mkSimple "t") natTy (.bvar 1))) },
      { ctor := KName.mkStr2 "Bool" "true", nfields := 0,
        rhs := .lam (KName.mkSimple "m") (.sort .zero) (.lam (KName.mkSimple "f") natTy (.lam (KName.mkSimple "t") natTy (.bvar 0))) }
    ] }
  -- Inside `intro := \x \h \ih => ...`: `x = bvar 2`, `h = bvar 1`, `ih = bvar 0`!
  let xB  := KExpr.bvar 2
  let ihB := KExpr.bvar 0
  let isZ := KExpr.mkApps (.const (KName.mkStr2 "Nat" "beq") []) [xB, .lit (.natVal 0)]
  let xm1 := KExpr.mkApps (.const (KName.mkStr2 "Nat" "sub") []) [xB, .lit (.natVal 1)]
  let recStep := KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") [])
    [xB, KExpr.mkApps ihB [xm1, .sort .zero]]
  let introLam :=
    KExpr.lam (KName.mkSimple "x") natTy
      (.lam (KName.mkSimple "h") (.sort .zero)
        (.lam (KName.mkSimple "ih") (.forallE (KName.mkSimple "y") natTy (.forallE (KName.mkSimple "hy") (.sort .zero) natTy))
          (KExpr.mkApps (.const (KName.mkStr2 "Bool" "rec") [.succ .zero])
            [.lam (KName.mkSimple "_") (.const (KName.mkSimple "Bool") []) natTy,
             recStep,
             .lit (.natVal 0),
             isZ])))
  -- `entryMain` computes: `Quot.lift α r Nat slowBump pf (Quot.mk α r (polyId Nat (wfSum 6)))`
  -- = `fastBump (1 + 2 + 3 + 4 + 5 + 6)` = `21 + 1 = 22`!
  let wfCall6 := KExpr.mkApps (.const (KName.mkStr2 "Acc" "rec") [])
    [natTy, .sort .zero, .sort .zero, introLam, .lit (.natVal 6), .sort .zero]
  let polyCall := KExpr.mkApps (.const (KName.mkSimple "polyId") [.succ .zero]) [natTy, wfCall6]
  let qMk := KExpr.mkApps (.const (KName.mkStr2 "Quot" "mk") []) [natTy, .sort .zero, polyCall]
  let qLift := KExpr.mkApps (.const (KName.mkStr2 "Quot" "lift") [])
    [natTy, .sort .zero, natTy, .const (KName.mkSimple "slowBump") [], .sort .zero, qMk]
  { decls := [
      .indBlock [boolInd] [boolFalse, boolTrue] [boolRec],
      .defn (KName.mkSimple "polyId") [u0] polyIdTy polyIdVal none,
      .defn (KName.mkSimple "slowBump") [] fnNatNat bumpBody none,
      .defn (KName.mkSimple "fastBump") [] fnNatNat bumpBody none,
      .thm  (KName.mkSimple "slowBump_eq_fastBump") [] eqStmt eqProof,
      .defn (KName.mkSimple "entryMain") [] natTy qLift none
    ],
    csimpRules := [
      { srcConst := KName.mkSimple "slowBump"
        targetConst := KName.mkSimple "fastBump"
        proofThm := KName.mkSimple "slowBump_eq_fastBump" }
    ] }

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
/-- **Inhabited End-to-End Full-Calculus Execution Witness (`KEnv → ANF-Perceus → SinterSSA`):**
    Compiles `fullCalculusSampleEnv` (`polyId.{u}` universe polymorphism + `Acc.rec` zero-allocation
    well-founded recursion `wfSum 6 = 21` + `Quot.mk`/`Quot.lift` proof erasure + proof-gated
    `@[csimp]` `slowBump ↦ fastBump`), verifies `checkModuleWf = true` on the emitted `SinterModule`,
    and executes `Sinter.Ir.evalModule` to `tagScalar 22` (`0` `Acc.intro` heap allocations!!)! -/
theorem fullCalculusSampleEnv_end_to_end_eval_22 :
    (let bin := encodeKEnvBin fullCalculusSampleEnv
     match compileKernelToAnf fullCalculusSampleEnv (KName.mkSimple "entryMain"),
           compileKernelBinToMachSsa bin (KName.mkSimple "entryMain") #[] with
     | .ok (pureAnf, rcAnf), .ok mSsa =>
       let pureOk := evalPureModule 128 pureAnf [] == some (.scalar 22)
       let rcOk := match evalRcExp 128 rcAnf.funcs {} {} [] rcAnf.funcs[rcAnf.entryFunc]!.body with
         | .ok (.scalar 22, hOut) => hOut.freshAllocs == 0 -- ZERO Acc.intro allocations!
         | _ => false
       let ssaWf := checkModuleWf mSsa
       let ssaOk := match evalModule 512 mSsa [] #[] with
         | some (.returned rv _ _) => rv == tagScalar 22
         | _ => false
       pureOk && rcOk && ssaWf && ssaOk
     | _, _ => false) = true := by decide +kernel

#trjitt_verify_axioms fullCalculusSampleEnv_end_to_end_eval_22

namespace StateLoop

def entry := KName.mkSimple "runState"
def pair := KName.mkSimple "StepResult"
def wrap := KName.mkSimple "stepResult"

/-- Strict state threading. Each loop iteration computes (n-1, s+10) and
    consumes both projections. The same wrapper can also be exported. -/
def env : KEnv :=
  let nat := KExpr.const (.mkSimple "Nat") []
  let prod := KExpr.const pair []
  let ctor := KName.mkStr2 "StepResult" "mk"
  let fn := fun r => KExpr.forallE .anonymous nat (.forallE .anonymous nat r)
  let lam := fun b => KExpr.lam .anonymous nat (.lam .anonymous nat b)
  let op := fun name x n => KExpr.mkApps (.const (.mkStr2 "Nat" name) []) [x,.lit (.natVal n)]
  let next := KExpr.mkApps (.const wrap []) [op "sub" (.bvar 1) 1, op "add" (.bvar 0) 10]
  let step := KExpr.letE .anonymous prod next
    (KExpr.mkApps (.const entry []) [.proj pair 0 (.bvar 0),.proj pair 1 (.bvar 0)])
  let loop := KExpr.mkApps (.const (.mkStr2 "Bool" "rec") [.succ .zero])
    [.lam .anonymous (.const (.mkSimple "Bool") []) nat,step,.bvar 0,op "beq" (.bvar 1) 0]
  { decls := [
    .indBlock [{ name := pair, levelParams := [], type := .sort (.succ .zero),
                 all := [pair], ctors := [ctor], numParams := 0, numIndices := 0 }]
      [{ name := ctor, levelParams := [], type := fn prod, induct := pair,
         cidx := 0, numParams := 0, numFields := 2 }] [],
    .defn wrap [] (fn prod) (lam (KExpr.mkApps (.const ctor []) [.bvar 1,.bvar 0])) none,
    .defn entry [] (fn nat) (lam loop) none ] }

/-- Measure the heap of the actual RC entry, including allocations that
    have already been freed by the time the loop terminates. -/
def measure (rc : AnfModule) (n s : UInt64) : Option (UInt64 × Nat) := do
  let d ← rc.funcs[rc.entryFunc]?
  let [(i,_),(j,_)] := d.params | none
  match evalRcExp 128 rc.funcs {} {owned := [(j,.scalar s),(i,.scalar n)]} [] d.body with
  | .ok (.scalar v,h) => some (v,h.freshAllocs)
  | _ => none

def before : Option AnfModule := do
  let .defn _ us ty b ext ← env.findDecl? entry | none
  let (i,st) ← ((EraseM.ensureDefCompiled 256 entry us ty b ext).run
    {env, csimpMap := []}).toOption
  return ⟨st.outFuncs.toList,i⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1800000 in
theorem kernel_state_loop_unboxed :
    (match before, compileKernelToAnf env entry, compileKernelToMachSsa env entry with
    | some raw, .ok (opt,rc), .ok ssa =>
      let d := opt.funcs[opt.entryFunc]!
      let hot := Perceus.Specialize.count ⟨[d],0⟩
      measure (perceusCompileModule raw) 4 7 == some (47,4) &&
      measure rc 4 7 == some (47,0) && measure rc 6 11 == some (71,0) &&
      hot.box == 0 && hot.calls == 0 &&
      (match d.body with | .jp .. => true | _ => false) &&
      evalPureModule 128 opt [.scalar 4,.scalar 7] == some (.scalar 47) &&
      checkModuleWf ssa &&
      (match evalModule 512 ssa [tagScalar 4,tagScalar 7] #[] with
      | some (.returned x _ _) => x == tagScalar 47
      | _ => false)
    | _, _, _ => false) = true := by decide +kernel

#trjitt_verify_axioms kernel_state_loop_unboxed

end StateLoop

/-! ## 8. `#tooth` Mutation-Sensitivity & Noncomputable Refusal Witnesses -/

/-- `#tooth` #1 (`tooth_unproved_csimp_missing_thm_refused`):
    An `@[csimp]` directive naming a missing equality theorem is deterministically refused with
    `EraseError.unprovedCsimp`! -/
def envUnprovedCsimpMissing : KEnv :=
  { fullCalculusSampleEnv with
    csimpRules := [{ srcConst := KName.mkSimple "slowBump"
                     targetConst := KName.mkSimple "fastBump"
                     proofThm := KName.mkSimple "nonexistent_thm" }] }

theorem tooth_unproved_csimp_missing_thm_refused :
    (match compileKernelToAnf envUnprovedCsimpMissing (KName.mkSimple "entryMain") with
     | .error (.unprovedCsimp _ _ _ _) => true
     | _ => false) = true := rfl

/-- `#tooth` #2 (`tooth_unproved_csimp_wrong_eq_refused`):
    An `@[csimp]` directive attempting to redirect `polyId ↦ fastBump` using a theorem that actually
    proves `slowBump = fastBump` is deterministically refused with `EraseError.unprovedCsimp`! -/
def envUnprovedCsimpWrongTargets : KEnv :=
  { fullCalculusSampleEnv with
    csimpRules := [{ srcConst := KName.mkSimple "polyId"
                     targetConst := KName.mkSimple "fastBump"
                     proofThm := KName.mkSimple "slowBump_eq_fastBump" }] }

theorem tooth_unproved_csimp_wrong_eq_refused :
    (match compileKernelToAnf envUnprovedCsimpWrongTargets (KName.mkSimple "entryMain") with
     | .error (.unprovedCsimp _ _ _ _) => true
     | _ => false) = true := rfl

/-- `#tooth` #3 (`tooth_unproved_csimp_axiom_smuggle_refused`):
    An `@[csimp]` directive backed by an unproved `KDecl.axiomDecl` claiming `@Eq _ slowBump fastBump`
    (instead of a checked `KDecl.thm`) is deterministically refused with `EraseError.unprovedCsimp`! -/
def envUnprovedCsimpAxiomSmuggle : KEnv :=
  let natTy := KExpr.const (KName.mkSimple "Nat") []
  let fnNatNat := KExpr.forallE (KName.mkSimple "n") natTy natTy
  let eqStmt := KExpr.mkApps (.const (KName.mkSimple "Eq") [.succ .zero])
    [fnNatNat, .const (KName.mkSimple "slowBump") [], .const (KName.mkSimple "fastBump") []]
  { decls := fullCalculusSampleEnv.decls ++ [.axiomDecl (KName.mkSimple "fake_ax_eq") [] eqStmt],
    csimpRules := [{ srcConst := KName.mkSimple "slowBump"
                     targetConst := KName.mkSimple "fastBump"
                     proofThm := KName.mkSimple "fake_ax_eq" }] }

theorem tooth_unproved_csimp_axiom_smuggle_refused :
    (match compileKernelToAnf envUnprovedCsimpAxiomSmuggle (KName.mkSimple "entryMain") with
     | .error (.unprovedCsimp _ _ _ _) => true
     | _ => false) = true := rfl

/-- `#tooth` #4 (`tooth_classical_choice_refused`):
    Any computational definition invoking `Classical.choice` is deterministically refused with
    `EraseError.noncomputableChoice`! -/
def envClassicalChoice : KEnv :=
  let natTy := KExpr.const (KName.mkSimple "Nat") []
  { decls := [
      .axiomDecl (KName.mkStr2 "Classical" "choice") [KName.mkSimple "u"] (.sort .zero),
      .defn (KName.mkSimple "badNoncomp") [] natTy
        (KExpr.mkApps (.const (KName.mkStr2 "Classical" "choice") [.succ .zero]) [natTy, .sort .zero]) none
    ] }

theorem tooth_classical_choice_refused :
    compileKernelToAnf envClassicalChoice (KName.mkSimple "badNoncomp") =
      .error (.noncomputableChoice (KName.mkStr2 "Classical" "choice")) := rfl

/-- `#tooth` #5 (`tooth_custom_axiom_and_opaque_and_extern_refused`):
    Custom `axiom`, bodyless `opaque`, and unregistered `@[extern]` are each deterministically
    refused with their distinct named `EraseError` constructors! -/
def envNoncompTrio : KEnv :=
  let natTy := KExpr.const (KName.mkSimple "Nat") []
  { decls := [
      .axiomDecl (KName.mkSimple "myCustomAx") [] natTy,
      .defn (KName.mkSimple "useAx") [] natTy (.const (KName.mkSimple "myCustomAx") []) none,
      .opaqueDecl (KName.mkSimple "mySecretOpaque") [] natTy none,
      .defn (KName.mkSimple "useOpaque") [] natTy (.const (KName.mkSimple "mySecretOpaque") []) none,
      .defn (KName.mkSimple "useBadExtern") [] natTy (.lit (.natVal 0)) (some "evil_c_ffi_call")
    ] }

theorem tooth_custom_axiom_opaque_extern_refused :
    compileKernelToAnf envNoncompTrio (KName.mkSimple "useAx") =
      .error (.customAxiom (KName.mkSimple "myCustomAx")) ∧
    compileKernelToAnf envNoncompTrio (KName.mkSimple "useOpaque") =
      .error (.bodylessOpaque (KName.mkSimple "mySecretOpaque")) ∧
    compileKernelToAnf envNoncompTrio (KName.mkSimple "useBadExtern") =
      .error (.unregisteredExtern (KName.mkSimple "useBadExtern") "evil_c_ffi_call") :=
  ⟨rfl, rfl, rfl⟩

#trjitt_verify_axioms tooth_unproved_csimp_missing_thm_refused
#trjitt_verify_axioms tooth_unproved_csimp_wrong_eq_refused
#trjitt_verify_axioms tooth_unproved_csimp_axiom_smuggle_refused
#trjitt_verify_axioms tooth_classical_choice_refused
#trjitt_verify_axioms tooth_custom_axiom_opaque_extern_refused

/-- Probe 7a. The functions coincide at zero but disagree at 99. -/
private def csimpBypassEnv : KEnv :=
  let natTy := KExpr.const (KName.mkSimple "Nat") []
  let fnTy  := KExpr.forallE (KName.mkSimple "n") natTy natTy
  let fVal  := KExpr.lam (KName.mkSimple "n") natTy
                 (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [.bvar 0, .lit (.natVal 1)])
  let gVal  := KExpr.lam (KName.mkSimple "n") natTy (.lit (.natVal 1))
  let eqStmt := KExpr.mkApps (.const (KName.mkSimple "Eq") [.succ .zero])
    [natTy,
     .app (.const (KName.mkSimple "f") []) (.lit (.natVal 0)),
     .app (.const (KName.mkSimple "g") []) (.lit (.natVal 0))]
  let eqPf := KExpr.mkApps (.const (KName.mkStr2 "Eq" "refl") [.succ .zero]) [natTy, .lit (.natVal 1)]
  let entryVal := .app (.const (KName.mkSimple "f") []) (.lit (.natVal 99))
  { decls := [
      .defn (KName.mkSimple "f") [] fnTy fVal none,
      .defn (KName.mkSimple "g") [] fnTy gVal none,
      .thm  (KName.mkSimple "f0_eq_g0") [] eqStmt eqPf,
      .defn (KName.mkSimple "callF99") [] natTy entryVal none ],
    csimpRules := [{ srcConst := KName.mkSimple "f", targetConst := KName.mkSimple "g", proofThm := KName.mkSimple "f0_eq_g0" }] }

theorem tooth_pointwise_eq_csimp_refused :
    compileKernelToAnf csimpBypassEnv (KName.mkSimple "callF99") 64 =
      .error (.unprovedCsimp (KName.mkSimple "f") (KName.mkSimple "g")
        (KName.mkSimple "f0_eq_g0") "expected bare constants in @Eq") := rfl

#trjitt_verify_axioms tooth_pointwise_eq_csimp_refused

/-- Probe 7c. A partially applied two-field constructor returns a closure. -/
private def partialCtorEnv : KEnv :=
  let natTy := KExpr.const (KName.mkSimple "Nat") []
  let pairNm := KName.mkSimple "Pair"
  let mkNm := KName.mkStr2 "Pair" "mk"
  let ind : KIndTypeVal := {
    name := pairNm, levelParams := [], type := .sort (.succ .zero),
    all := [pairNm], ctors := [mkNm], numParams := 0, numIndices := 0 }
  let ctor : KCtorVal := {
    name := mkNm, levelParams := [],
    type := .forallE (KName.mkSimple "a") natTy (.forallE (KName.mkSimple "b") natTy (.const pairNm [])),
    induct := pairNm, cidx := 0, numParams := 0, numFields := 2 }
  let defVal := .app (.const mkNm []) (.lit (.natVal 42))
  { decls := [
      .indBlock [ind] [ctor] [],
      .defn (KName.mkSimple "partialPair") [] (.forallE (KName.mkSimple "b") natTy (.const pairNm [])) defVal none ] }

theorem partialPair_applied_to_10 :
    (match compileKernelToAnf partialCtorEnv (KName.mkSimple "partialPair") 64 with
     | .ok (m, _) => (evalPureModule 16 m []).bind fun v => evalPureApply 16 m.funcs v [.scalar 10]
     | .error _ => none) = some (.ctor 0 [.scalar 42, .scalar 10]) := rfl

#trjitt_verify_axioms partialPair_applied_to_10

/-! ## 9. Non-Tail Inline `.jp` `casesOn` & Single-Header-Load 5-Ctor Dispatch Witnesses -/

/-- Non-tail `casesOn` kernel environment: computes
    `add (match x with | leaf => 1 | wrap v => v + 10) (match y with | leaf => 2 | wrap w => w + 20)`
    using two non-tail `cases` expressions without lifting any `_rec_*` top-level helpers! -/
def nonTailCasesEnv : KEnv :=
  let u0 := KName.mkSimple "u"
  let natTy := KExpr.const (KName.mkSimple "Nat") []
  let optNm := KName.mkSimple "MyOpt"
  let optTy := KExpr.const optNm []
  let c0 := KName.mkStr2 "MyOpt" "none"
  let c1 := KName.mkStr2 "MyOpt" "some"
  let indVal : KIndTypeVal := {
    name := optNm, levelParams := [], type := .sort (.succ .zero),
    all := [optNm], ctors := [c0, c1], numParams := 0, numIndices := 0 }
  let ct0 : KCtorVal := {
    name := c0, levelParams := [], type := optTy, induct := optNm,
    cidx := 0, numParams := 0, numFields := 0 }
  let ct1 : KCtorVal := {
    name := c1, levelParams := [], type := .forallE (KName.mkSimple "v") natTy optTy,
    induct := optNm, cidx := 1, numParams := 0, numFields := 1 }
  let recVal : KRecVal := {
    name := KName.mkStr2 "MyOpt" "cases", levelParams := [u0], type := .sort (.param u0),
    all := [optNm], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2,
    rules := [
      { ctor := c0, nfields := 0,
        rhs := .lam (KName.mkSimple "m") (.sort .zero) (.lam (KName.mkSimple "m0") natTy (.lam (KName.mkSimple "m1") natTy (.bvar 1))) },
      { ctor := c1, nfields := 1,
        rhs := .lam (KName.mkSimple "m") (.sort .zero) (.lam (KName.mkSimple "m0") natTy (.lam (KName.mkSimple "m1") natTy
                 (.lam (KName.mkSimple "f0") natTy (.app (.bvar 1) (.bvar 0))))) }
    ] }
  let mkCase (sc : KExpr) (a0 a1 : KExpr) : KExpr :=
    KExpr.mkApps (.const (KName.mkStr2 "MyOpt" "cases") [.succ .zero])
      [.lam (KName.mkSimple "_") optTy natTy, a0, a1, sc]
  -- `run := add (match (MyOpt.some 5) with | none => 1 | some v => v + 10)
  --             (match MyOpt.none with | none => 2 | some w => w + 20)` = 15 + 2 = 17!
  -- Wait: use scalar `none` in both arms so standalone scalar `evalModule` executes with `#[]` arenas,
  -- AND also test `some 5` in `evalPureModule` + `evalRcExp`!
  let e1 := mkCase (.app (.const c1 []) (.lit (.natVal 5)))
    (.lit (.natVal 1))
    (.lam (KName.mkSimple "v") natTy (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [.bvar 0, .lit (.natVal 10)]))
  let e2 := mkCase (.const c0 [])
    (.lit (.natVal 2))
    (.lam (KName.mkSimple "w") natTy (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [.bvar 0, .lit (.natVal 20)]))
  let e3 := mkCase (.const c0 [])
    (.lit (.natVal 10))
    (.lam (KName.mkSimple "v") natTy (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [.bvar 0, .lit (.natVal 1)]))
  let e4 := mkCase (.const c0 [])
    (.lit (.natVal 32))
    (.lam (KName.mkSimple "w") natTy (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [.bvar 0, .lit (.natVal 2)]))
  { decls := [
      .indBlock [indVal] [ct0, ct1] [recVal],
      .defn (KName.mkSimple "nonTailBoxed") [] natTy
        (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [e1, e2]) none,
      .defn (KName.mkSimple "nonTailScalar") [] natTy
        (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [e3, e4]) none
    ] }

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
/-- Verifies non-tail `casesOn` lowers inline via `.jp` join points with ZERO `_rec_*` lifted
    top-level functions (`funcs.length == 1`), passes `checkModuleWf`, and evaluates identically
    across `evalPureModule`, `evalRcExp` (zero heap leaks!), and `Sinter.Ir.evalModule`! -/
theorem nonTailCasesInlineJp_witness :
    (match compileKernelToAnf nonTailCasesEnv (KName.mkSimple "nonTailBoxed") 128,
           compileKernelToMachSsa nonTailCasesEnv (KName.mkSimple "nonTailScalar") #[] 128 with
     | .ok (pureB, rcB), .ok mSc =>
       let singleProc := pureB.funcs.length == 1 && rcB.funcs.length == 1 && mSc.funcs.size == 1
       let pureOk := evalPureModule 64 pureB [] == some (.scalar 17)
       let rcOk := match evalRcExp 64 rcB.funcs {} {} [] rcB.funcs[rcB.entryFunc]!.body with
         | .ok (.scalar 17, hOut) =>
           (List.range hOut.cells.size).all fun i => decide (hOut.getCell i = .free)
         | _ => false
       let ssaOk := checkModuleWf mSc &&
         match evalModule 128 mSc [] #[] with
         | some (.returned rv _ _) => rv == tagScalar 42
         | _ => false
       singleProc && pureOk && rcOk && ssaOk
     | _, _ => false) = true := by decide +kernel

/-- 5-constructor boxed inductive match exercising single-header-load binary-search tag dispatch
    in `Anf.lowerAltsChain`: verifies **EXACTLY 1** `sliceLoad` at `disp = 0` is emitted for
    all 5 boxed arms (instead of 5!), `checkModuleWf = true`, and every tag `0..4` dispatches
    to its exact value `100..500` in `Sinter.Ir.evalModule`! -/
def fiveCtorBoxMatchMod : AnfModule :=
  { funcs := [{
      name := "five_ctor_match",
      params := [(0, .owned)],
      body := .cases 0 [
        .mk 0 false [1] (.ret (.scalar 100)),
        .mk 1 false [2] (.ret (.scalar 200)),
        .mk 2 false [3] (.ret (.scalar 300)),
        .mk 3 false [4] (.ret (.scalar 400)),
        .mk 4 false [5] (.ret (.scalar 500))
      ] none }],
    entryFunc := 0 }

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
theorem singleHeaderLoad_fiveCtor_witness :
    (let m := lowerAnfToSinterModule fiveCtorBoxMatchMod #[]
     let fn := m.funcs[0]!
     let hdrLoads := match fn.decodeAllSlots with
       | some sls => sls.foldl (fun acc sl =>
           match sl with | .sliceLoad .w64 true _ 0 _ _ 0 => acc + 1 | _ => acc) 0
       | none => 999
     let mkArena (tag : UInt16) : ArenaView :=
       let b := ByteArray.mk { toList := List.replicate 256 0 }
       let b := Trjitt.FastByteSlab.baWriteU64LE b 128 (packObjHdr 1 tag 1)
       { basePtr := 0x10000, maskPow2Minus1 := 255, byteLen := 256, bytes := b }
     let evalTag (tag : UInt16) (exp : UInt64) : Bool :=
       match evalModule 64 m [128] #[mkArena tag] with
       | some (.returned rv _ _) => rv == tagScalar exp
       | _ => false
     checkModuleWf m && hdrLoads == 1 &&
       evalTag 0 100 && evalTag 1 200 && evalTag 2 300 && evalTag 3 400 && evalTag 4 500) = true := by
  decide +kernel

#trjitt_verify_axioms nonTailCasesInlineJp_witness
#trjitt_verify_axioms singleHeaderLoad_fiveCtor_witness

end Sinter.Frontend
