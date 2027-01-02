/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.NatMethod
import Sinter.Builtins
import Sinter.Frontend.BuiltinTable
import Sinter.Frontend.ForeignAbi
import Sinter.Assurance.ScalarRules
import Sinter.Assurance.Recursors
import Sinter.Frontend.UnitLower
import Sinter.Frontend.KernelBinary
import Sinter.Frontend.ConePrune
import Sinter.Frontend.World
import Sinter.Frontend.NatTail
import Sinter.Perceus.TmcAndLayout
import Sinter.Perceus.RecordUpdate
import Sinter.Perceus.ObservationProject
import Sinter.Perceus.Structured
import Sinter.Perceus.Prune
import Sinter.Core.MonadUnbox
import Sinter.Perceus.Defunc
import Sinter.Frontend.Specialize
import Sinter.Frontend.WorkerRequest
import Sinter.Perceus.UnboxContify
import Sinter.Core.RegionMiddle
import Sinter.Opt.PruneRuntime

/-!
# Full Computational Lean 4 Kernel Frontend → `ANF-Perceus` → `SinterSSA` (`Sinter.Frontend.LeanExpr`)

Compiles exported Lean 4 kernel environments (`KEnv` from .olean files or MACHKENV slabs) covering
the **entire computational Lean 4 kernel calculus** into `ANF-Perceus` and `SinterSSA`:

1. **Universe Polymorphism, `Sort 0` (`Prop`) & `.zero`-Quantity Type Erasure**:
   - All `KDecl.thm` declarations, `Prop`-valued inductives (`Eq`, `Acc`, `And`, `True`, `Or`, ...),
     and `.zero`-quantity `Sort u` type-former parameters erase at compile time to `.scalar 0`
     (`0` proof AST traversal, `0` runtime closures, `0` heap allocation).
2. **General `inductive` Blocks, `rec` / `recRule` Compilation & Zero-Alloc `Acc.rec` (`WellFounded.fix`)**:
   - Supports arbitrary constructors/fields (nullary → unboxed tagged scalar `(cidx <<< 1) ||| 1`;
     non-nullary → boxed `[rc_u32 | cidx_u16 | scan_u8 | raw_u8]`), recursive, mutual, nested, and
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
5. **Mechanized Computational Erasure & Lowering Soundness**:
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
open TypedCore

/-! ## 1. Deterministic Named Refusal Reasons (`EraseError`) & Verified `@[extern]` Table -/

/-- Deterministic refusal diagnostic when a kernel declaration lies outside the constructive
    computational Lean 4 fragment or attempts an unproved `@[csimp]` override. -/
inductive EraseError where
  | noncomputableChoice (constName : KName)
  | customAxiom         (constName : KName)
  | bodylessOpaque      (constName : KName)
  | unregisteredExtern  (constName : KName) (externSym : String)
  | invalidDirective (name : KName) (reason : String)
  | unprovedCsimp       (srcConst targetConst proofThm : KName) (reason : String)
  | unknownConstant     (constName : KName)
  | illFormedRecursor   (recName : KName)
  | fuelExhausted
  | runtimeRequired
  | processRequired
  | rawLayoutOverflow (words : Nat)
  deriving DecidableEq, Repr, Inhabited

def BuiltinPrim.compArity : BuiltinPrim → Nat
  | .runtime .promoteShared | .runtime .recvLinear | .runtime .objectTag => 1
  | .runtime .sendLinear => 3
  | .runtime .perform => 4
  | .runtime .atomicLoadU64 | .runtime .atomicFenceSeqCst => 1
  | .runtime .atomicCasU64 => 3
  | .num op => op.arity
  | .fp op => if op.unary then 1 else 2
  | .runtime (.scalarFp code) => code.arity
  | .floatAbs _ | .floatTest .. | .floatToSmall .. | .neg32 | .wordToSingle
  | .floatOfNat | .floatToUInt | .floatBits | .f32Bits | .floatToF32 | .f32ToFloat => 1
  | .runtime (.bytes b) => b.abi.2.length
  | .runtime (.literal _) => 0
  | .sin | .cos | .fromUTF8 | .natHash | .hashString | .hashBytes | .intToNat | .reprSize | .platformBits => 1
  | .u8OfNat | .u16OfNat | .u32OfNat | .u64OfNat => 1
  | .natLog2 | .natTrailingZeros => 1
  | .toNat | .wordNeg | .wordNot | .narrowNeg _ | .narrowNot _ | .intNegSucc | .intAbs | .arrayReserve => 1
  | .listToArray | .arrayToList | .arrayPop => 1
  | .arraySwap => 3
  | .arrayEmpty | .byteArrayEmpty => 0
  | .arraySize | .arrayUSize | .byteArraySize   => 1
  | .arrayPush | .arrayGet => 2
  | .arraySet => 3
  | _                             => 2

/-! ## 2. Proof-Gated `@[csimp]` Validator (`verifyCsimpRule` — Eliminating Lean's Unverified `@[csimp]` TCB Hole) -/

private def exprUsedConstsAcc (acc : List KName) : KExpr → List KName
  | .bvar _ | .fvar _ | .sort _ | .lit _ => acc
  | .const nm _     => nm :: acc
  | .app f a        => exprUsedConstsAcc (exprUsedConstsAcc acc a) f
  | .lam _ t b      => exprUsedConstsAcc (exprUsedConstsAcc acc b) t
  | .forallE _ t b  => exprUsedConstsAcc (exprUsedConstsAcc acc b) t
  | .letE _ t v b   => exprUsedConstsAcc (exprUsedConstsAcc (exprUsedConstsAcc acc b) v) t
  | .proj _ _ e     => exprUsedConstsAcc acc e

/-- Collect all constant names referenced in a `KExpr` in linear time. -/
def exprUsedConsts (e : KExpr) : List KName :=
  exprUsedConstsAcc [] e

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
    s == "Int" || s == "Int.rec" || s == "Int.recOn" || s == "Int.casesOn" ||
    s == "Nat.casesOn" || s == "Bool.casesOn" || s == "Bool.recOn" ||
    s == "Nat" || s == "Nat.zero" || s == "Nat.succ" || s == "Nat.rec" ||
    s == "Bool" || s == "Bool.false" || s == "Bool.true" || s == "Bool.rec" ||
    s == "String" || s == "UInt8" || s == "UInt16" || s == "UInt32" || s == "UInt64" ||
    s == "Float" || s == "Float32" || s == "Array" || s == "ByteArray" ||
    s == "Acc" || s == "Acc.intro" || s == "Acc.rec" || s == "Acc.ndrec" || s == "Acc.recOn" ||
    s == "Quot" || s == "Quot.mk" || s == "Quot.lift" || s == "Quot.ind"

private inductive SeenNames where
  | small (xs : List KName)
  | large (m : InternTable)

private def SeenNames.contains : SeenNames → KName → Bool
  | .small xs, k => xs.contains k
  | .large m, k => m.contains k

private def SeenNames.insert : SeenNames → KName → SeenNames
  | .small xs, k =>
    if xs.length < 16 then .small (k :: xs)
    else .large (((k :: xs).foldl (fun m n => (m.intern n).2) ({} : InternTable)))
  | .large m, k => .large (m.intern k).2

/-- The budget counts distinct declarations. Shared proof terms can
    mention the same name many times. Skip only already checked names,
    including when the final distinct declaration used the last unit. -/
private def checkProofConeAux : Nat → CompileEnv → SeenNames → List KName → Bool
  | 0, _, seen, todo => todo.all seen.contains
  | fuel + 1, env, seen, todo =>
    match todo.dropWhile seen.contains with
    | [] => true
    | c :: rest =>
      let seen' := seen.insert c
      match env.findDecl? c with
      | none =>
        if isBuiltinPreludeConst c then
          checkProofConeAux fuel env seen' rest
        else false
      | some (.axiomDecl nm _ _) =>
        isPermittedPropAxiom nm && checkProofConeAux fuel env seen' rest
      | some (.opaqueDecl _ _ _ none) => false
      | some (.opaqueDecl _ _ ty (some v)) =>
        checkProofConeAux fuel env seen' (exprUsedConsts ty ++ exprUsedConsts v ++ rest)
      | some (.defn _ _ ty v _) =>
        checkProofConeAux fuel env seen' (exprUsedConsts ty ++ exprUsedConsts v ++ rest)
      | some (.thm _ _ ty v) =>
        checkProofConeAux fuel env seen' (exprUsedConsts ty ++ exprUsedConsts v ++ rest)
      | some (.indBlock ..) | some (.auxRec ..) | some (.quotDecl ..) =>
        checkProofConeAux fuel env seen' rest

def checkProofConeAxiomFree (fuel : Nat) (env : KEnv) (seen : List KName) (todo : List KName) : Bool :=
  let view : CompileEnv := if env.decls.length > 16 then CompileEnv.indexed env else env
  checkProofConeAux fuel view (.small seen) todo

/-- Recover the universe telescope of the particular constant, including
    members of an inductive block. Only monomorphic builtins can omit it. -/
private def csimpLevelParamsWith? (env : CompileEnv) (nm : KName) : Option (List KName) :=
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
    | some .listToArray | some .listToArrayAux | some .arrayToList
    | some (.runtime (.bytes .listArray)) | some (.runtime (.bytes .arrayList))
    | some .arraySwap | some .arrayReplicate | some .arrayReserve | some .arrayPop
    | none | some .arrayEmpty | some .arrayPush | some .arrayGet | some .arraySet | some .arraySize => none
    | some _ => some []

/-- Universe names are local to each declaration. Require a bijection
    by position and the same complete, unspecialized instantiation of
    both constants in the theorem. -/
def genericLevels (src dst proof : List KName) (us vs : List KLevel) : Bool :=
  let distinct := fun (ns : List KName) => ns.eraseDups.length == ns.length
  src.length == proof.length && dst.length == proof.length &&
    distinct src && distinct dst && distinct proof &&
    us.length == proof.length && vs == us && proof.all (fun n => us.contains (.param n))

theorem tooth_genericLevels :
    let u := KName.mkSimple "u"
    let v := KName.mkSimple "v"
    genericLevels [u] [v] [v] [.param v] [.param v] = true ∧
      genericLevels [u,v] [u,v] [v,u] [.param u,.param v] [.param u,.param v] = true ∧
      genericLevels [u,v] [u,v] [u,v] [.param u,.param u] [.param u,.param u] = false ∧
      genericLevels [u] [v] [v] [.zero] [.zero] = false ∧
      genericLevels [u,u] [u,v] [u,v] [.param u,.param v] [.param u,.param v] = false ∧
      genericLevels [u,v] [u,v] [u,v] [.param u,.param v] [.param v,.param u] = false :=
  by decide +kernel

private def verifyCsimpRuleWith (view : CompileEnv) (fuel : Nat) (rule : KCsimpRule) :
    Except EraseError (KName × KName) := do
  let some srcParams := csimpLevelParamsWith? view rule.srcConst |
    throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "source constant not declared")
  let some dstParams := csimpLevelParamsWith? view rule.targetConst |
    throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "target constant not declared")
  match view.findDecl? rule.proofThm with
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
        if !genericLevels srcParams dstParams thmParams us vs then
          throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm
            "expected matching universe parameters and generic instantiations")
        if !checkProofConeAux fuel view (.small []) (exprUsedConsts thmTy ++ exprUsedConsts thmVal) then
          throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm
            "proof cone depends on unpermitted axiom or bodyless opaque")
        return (rule.srcConst, rule.targetConst)
      | _, _ =>
        throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "expected bare constants in @Eq")
    | _ =>
      throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "theorem type is not 3-argument @Eq")
  | some _ =>
    throw (.unprovedCsimp rule.srcConst rule.targetConst rule.proofThm "proof entry is not a theorem declaration")

/-- A global rewrite needs an unconditional theorem `@Eq α src target` on
    bare constants, generic in exactly the declared universes. Check the
    proof's dependency cone after validating the statement. -/
def verifyCsimpRule (env : KEnv) (rule : KCsimpRule) : Except EraseError (KName × KName) :=
  let view : CompileEnv := if env.decls.length > 16 then CompileEnv.indexed env else env
  verifyCsimpRuleWith view (Nat.max 4096 (env.decls.length * 2 + 256)) rule

def verifyAllCsimps (env : KEnv) : Except EraseError (List (KName × KName)) :=
  if env.csimpRules.isEmpty then .ok []
  else
    let view : CompileEnv := if env.decls.length > 16 then CompileEnv.indexed env else env
    let fuel := Nat.max 4096 (env.decls.length * 2 + 256)
    env.csimpRules.mapM (verifyCsimpRuleWith view fuel)

/-- A recursor rule can expose a second beta redex when its minor is
    substituted. Eliminate unused induction hypotheses before testing for
    recursion. Stop on any other head, preserving the entire expression. -/
def reduceMinor : Nat → KExpr → KExpr
  | 0, e => e
  | n+1, e =>
    match e.getAppFnArgs with
    | (lam@(.lam ..), a :: rest) => reduceMinor n (betaApps lam (a :: rest))
    | _ => e

/-! ## 5. Full Kernel-to-`ANF-Perceus` Compiler (`EraseSt`, `compileKernelEnv`) -/

/-- Entry in the compiled constant table mapping a kernel constant name to its lowered `ANF-Perceus`
    procedure index, full parameter erasure mask, and computational arity! -/
structure CompiledFnEntry where
  constName : KName
  anfIdx    : Nat
  eraseMask : List Bool
  compArity : Nat
  staticArgs : List (Nat × KExpr) := []
  declTy    : KExpr := .sort .zero
  deriving Repr, Inhabited

/-- Local variable binding during `KExpr → ANF-Perceus` translation (innermost de Bruijn `0` at head):
    - `erased`: `.zero`-quantity type or `Prop` variable (`0` runtime representation -> `.scalar 0`),
    - `runtime v`: computational `AnfVar` `v`. -/
inductive LocalBind where
  | erased
  | runtime (x : Binding)
  deriving Repr, Inhabited

structure ExecutableArtifact where
  ssa : SinterModule
  exports : List (String × Nat)
  containsPartialDefs : Bool
  summaries : List AnfFunDecl := []
  managed : List AnfFunDecl := []
  origins : Array LoopOrigins := #[]

/-- Kernel bound references are de Bruijn indices. Fresh hygiene suffixes
    on binder annotations carry no identity. Preserve every index, field,
    universe, free variable and constant when comparing operational types. -/
private def alphaType : KExpr → KExpr
  | .lam _ t b => .lam .anonymous (alphaType t) (alphaType b)
  | .forallE _ t b => .forallE .anonymous (alphaType t) (alphaType b)
  | .letE _ t v b => .letE .anonymous (alphaType t) (alphaType v) (alphaType b)
  -- A default elaboration tactic is not part of the argument type.
  | .app (.app (.const (.str .anonymous "autoParam") _) t) _ => alphaType t
  | .app f x => .app (alphaType f) (alphaType x)
  | .proj n i x => .proj n i (alphaType x)
  | e => e

theorem tooth_alphaType :
    let fn := fun n i => KExpr.forallE (.mkSimple n) (.sort .zero) (.bvar i)
    alphaType (fn "x" 0) = alphaType (fn "y" 0) ∧
      alphaType (fn "x" 0) ≠ alphaType (fn "y" 1) ∧
      alphaType (.const (.mkSimple "x") []) ≠ alphaType (.const (.mkSimple "y") []) :=
  by decide +kernel

-- The Init rewrite theorem is stripped in public module data. Use the
-- library implementation only in operational mode, with its type checked.
theorem mergeSort_impl : @List.mergeSort = @List.MergeSort.Internal.mergeSortTR₂ :=
  List.MergeSort.Internal.mergeSort_eq_mergeSortTR₂

private def implementation? (env : CompileEnv) (ops : OpLookup) (n : KName) :
    Except EraseError (Option KName) := do
  -- These optimized loops forward erased proofs or unsafe casts through
  -- generic callbacks. Use the checked loops and their actual bounds.
  if let .str (.str .anonymous "Array") method := n then
    if ["forIn'", "modifyM", "mapM", "mapFinIdxM"].contains method then
      if let some (.defn ..) := env.findDecl? n then return none
  -- Init's attachWithImpl casts the container unchanged. Sinter keeps
  -- the Subtype constructor, so its val projection needs the wrapper
  -- built by the logical definition even in operational mode.
  if let .str (.str .anonymous owner) "attachWith" := n then
    if ["Option", "List", "Array", "Vector"].contains owner then return none
  let recName := KName.str n "_unsafe_rec"
  -- Only accept a generated companion from the separately decoded bodies.
  -- Native computed-field overrides project an extra cached field out
  -- of the Lean runtime's extended constructor. Sinter stores the
  -- logical fields only. Compute the value from those fields instead.
  let impl := (ops.implementedBy n).filter (· != .str n "_override") <|>
    n.stringImplementation?.filter (fun i => (env.findDecl? i).isSome) <|>
    (if n == .mkStr2 "List" "mergeSort" &&
      (env.findDecl? (.str (.mkStr3 "List" "MergeSort" "Internal") "mergeSortTR₂")).isSome then
    some (.str (.mkStr3 "List" "MergeSort" "Internal") "mergeSortTR₂") else none)
  if impl.isNone && !ops.hasBody recName then return none
  let dst := match impl with
    | some d => d
    | none => recName
  let (ps,src) ← match env.findDecl? n with
    | some (.defn _ ps t ..) | some (.opaqueDecl _ ps t ..) => pure (ps,t)
    | _ => return none
  let compatible := fun (us : List KName) (ty : KExpr) =>
    us.length == ps.length && alphaType (ty.instLevels (us.zip (ps.map KLevel.param))) == alphaType src
  if dst == n then throw (.illFormedRecursor n)
  match env.findDecl? dst with
  | some (.defn _ us ty ..) =>
    unless compatible us ty do throw (.illFormedRecursor n)
    return some dst
  | some (.opaqueDecl _ us ty _) =>
    -- An implemented_by target may itself be partial. Check both
    -- telescopes and require provenance for its generated implementation.
    unless compatible us ty do throw (.illFormedRecursor n)
    let body := KName.str dst "_unsafe_rec"
    unless dst != recName && body != n && ops.hasBody body do throw (.unknownConstant dst)
    let some (.defn _ vs t ..) := env.findDecl? body | throw (.unknownConstant body)
    unless compatible vs t do throw (.illFormedRecursor n)
    return some body
  | _ => if dst != recName then throw (.unknownConstant dst) else return none

structure ArrayPolicy where
  enabled : Bool := false
  generic : Bool := false
  blocked : List KName := []
  used : List KName := []
  deriving BEq

def ArrayPolicy.exclude (p : ArrayPolicy) (n : KName) : ArrayPolicy :=
  if p.blocked.contains n then p else {p with blocked := n :: p.blocked}

structure ProjectionLayout where
  ctor : KCtorVal
  fields : Array (Nat × RepTy)

structure WorkerIndex where
  workers : NameMap (List CompiledFnEntry) := {}
  projections : NameMap ProjectionLayout := {}

/-- Static arguments have already been selected by the worker request. The
exact pattern, including universe levels, guards against hash collisions.
Function slots and synthetic names must agree. The variable cursor is
local to each closed declaration and is accounted for separately. -/
structure SpecKey where
  decl : KName
  staticArgs : List (Nat × KExpr)
  fuel : Nat
  first : Nat
  synth : Nat
  arrays : ArrayPolicy
  loops : List (Nat × Nat)
  small : Option (List AnfVar)
  partialOK : Bool
  process : Bool
  needsRuntime : Bool
  usedPartial : Bool
  prior : List (KName × Nat × List (Nat × KExpr))
  deriving BEq

/-- All new slots of one closed, recursive worker transaction. The
unfoldings remain available to caller-side inlining, CPR and defunc. -/
structure ErasedUnit where
  key : SpecKey
  entry : Nat
  workers : List CompiledFnEntry
  functions : Array AnfFunDecl
  arrays : ArrayPolicy
  loops : List (Nat × Nat)
  requiredFuel : Nat
  consumedVars : Nat
  nextSynth : Nat
  needsRuntime : Bool
  usedPartial : Bool

/-- A suspended pure kernel body. The caller already knows the erasure
mask and ABI. Keep the original binders so resumption uses the same slots. -/
structure SuspendedWorker where
  name : KName
  binds : List LocalBind
  body : KExpr

structure EraseUnits where
  pending : Option (Std.HashMap Nat SuspendedWorker) := none
  symbols : InternTable := {}
  seed : Std.HashMap Nat ErasedUnit := {}
  produced : Std.HashMap Nat ErasedUnit := {}
  hits : Nat := 0
  missed : Nat := 0
  remaining : Nat := 0
  /-- Outcomes for nonempty static keys, scoped to this erasure. -/
  workerBuilds : Nat := 0
  workerReuses : Nat := 0
  workerImports : Nat := 0
  workerDeferrals : Nat := 0

deriving instance Hashable for KLevel
deriving instance Hashable for KLit
deriving instance Hashable for KExpr

structure EraseSt where
  lifts : LiftCursor := {}
  arrays : ArrayPolicy := {}
  needsRuntime : Bool := false
  env        : CompileEnv
  csimpMap   : AliasIndex := .empty
  fnTable    : List CompiledFnEntry := []
  outFuncs   : Array AnfFunDecl := #[]
  nextVar    : AnfVar := 1
  nextSynth  : Nat := 0
  loops      : List (Nat × Nat) := []
  layout     : FieldLayout := {}
  wideNames : Option VarBits := none
  allowPartial : Bool := false
  operational : OpLookup := {}
  containsPartialDefs : Bool := false
  world : Bool := false
  process : Bool := false
  active : List KName := []
  /-- Group large executable tables by name. Keep the ordered table for
      inspection and the structural evaluator for small kernel examples. -/
  fnIndex : Option WorkerIndex := none
  /-- Persistent projection of fnTable onto cacheable library workers.
      Every snapshot shares its tail with the previous cache key. -/
  prior : List (KName × Nat × List (Nat × KExpr)) := []
  /-- Dynamic range operands proved small in this lexical context.
      In a cold version generate only exact nested ranges. -/
  smallBounds : Option (List AnfVar) := some []
  /-- Lexical (index, ByteArray) pairs for strict range callbacks. -/
  byteRanges : List (AnfVar × AnfVar) := []
  units : EraseUnits := {}

private def EraseSt.methods (s : EraseSt) : CompileEnv :=
  s.env.methodView s.operational s.csimpMap

private def indexWorker (entry : CompiledFnEntry) (t : WorkerIndex) : WorkerIndex :=
  let m := t.workers
  let (i,ids) := m.ids.intern entry.constName
  let vs := if i.toNat == m.values.size then m.values.push [entry]
    else m.values.modify i.toNat (entry :: ·)
  {t with workers := ⟨ids,vs⟩}

private def EraseSt.register (s : EraseSt) (entry : CompiledFnEntry) : EraseSt :=
  let fnTable := entry :: s.fnTable
  let fnIndex := match s.fnIndex with
    | some index => some (indexWorker entry index)
    | none =>
      if s.fnTable.length ≥ 16 then some (fnTable.foldr indexWorker {})
      else none
  let prior := if !s.units.symbols.names.isEmpty && s.units.symbols.contains entry.constName then
      (entry.constName,entry.anfIdx,entry.staticArgs) :: s.prior
    else s.prior
  { s with fnTable, fnIndex, prior }

/-- Iota-strict state+error monad (`0` `StateT` $2^N$ beta-duplication in kernel WHNF!). -/
structure EraseM (α : Type) where
  run : EraseSt → Except EraseError (α × EraseSt)

instance : Monad EraseM where
  pure a := ⟨fun s => .ok (a, s)⟩
  bind m f := ⟨fun s =>
    match m.run s with
    | .ok (a, ⟨lifts, arrays, rt, env, cm, ft, of, nv, ns, loops, ly, wideNames, ap, ops, used, world, process, active, byName, prior, bounds, ranges, units⟩) =>
      (f a).run ⟨lifts, arrays, rt, env, cm, ft, of, nv, ns, loops, ly, wideNames, ap, ops, used, world, process, active, byName, prior, bounds, ranges, units⟩
    | .error err => .error err⟩

instance : MonadStateOf EraseSt EraseM where
  get := ⟨fun s => .ok (s, s)⟩
  set s' := ⟨fun _ => .ok ((), s')⟩
  modifyGet f := ⟨fun s =>
    match f s with
    | (a, ⟨lifts, arrays, rt, env, cm, ft, of, nv, ns, loops, ly, wideNames, ap, ops, used, world, process, active, byName, prior, bounds, ranges, units⟩) =>
      .ok (a, ⟨lifts, arrays, rt, env, cm, ft, of, nv, ns, loops, ly, wideNames, ap, ops, used, world, process, active, byName, prior, bounds, ranges, units⟩)⟩

instance : MonadExceptOf EraseError EraseM where
  throw err := ⟨fun _ => .error err⟩
  tryCatch m h := ⟨fun s =>
    match m.run s with
    | .ok res    => .ok res
    | .error err => (h err).run s⟩

namespace EraseM

/-- Record a conservative stack-depth bound for an imported unfolding.
Only strict descent to zero can inspect this budget. Tracking the minimum
over the whole prefix can overestimate the depth of an individual worker.
An empty argument list consumes no fuel. Every nonempty one immediately
enters lowerExprCps with a smaller budget. -/
@[inline] private def observeFuel (n : Nat) : EraseM Unit := do
  if n < (← get).units.remaining then
    modify fun s => {s with units := {s.units with remaining := n}}

private def immutableValue (ids : InternTable) : KExpr → Bool
  | .const n _ => ids.contains n
  | .proj n _ e => ids.contains n && immutableValue ids e
  | .app f x | .lam _ f x | .forallE _ f x => immutableValue ids f && immutableValue ids x
  | .letE _ t v b => immutableValue ids t && immutableValue ids v && immutableValue ids b
  | .fvar _ => false
  | _ => true

private def specKey? (s : EraseSt) (nm : KName) (args : List (Nat × KExpr)) (fuel : Nat) :
    Option SpecKey := do
  let ids := s.units.symbols
  guard (s.operational.foreignSlots.isEmpty && !s.operational.fastPanic &&
    !ids.names.isEmpty && ids.contains nm && !s.active.any ids.contains)
  guard (args.all fun p => immutableValue ids p.2)
  return ⟨nm,args,fuel,s.outFuncs.size,s.nextSynth,s.arrays,s.loops,s.smallBounds,
    s.allowPartial,s.process,s.needsRuntime,s.containsPartialDefs,s.prior⟩

/-- The eraser starts each top-level worker with a fresh layout and an
empty local environment. Its parameters, join binders, captures, layout
and nextFreshId stay together. Only the allocation count escapes to
the caller. A change to a caller's local lets can therefore shift the
cursor without changing a single imported binder. -/
private def importWorker (u : ErasedUnit) : EraseM Nat := do
  modify fun s =>
    let s := u.workers.foldr (fun e t => t.register e) s
    { s with outFuncs := s.outFuncs ++ u.functions
             arrays := u.arrays, loops := u.loops, nextVar := s.nextVar + u.consumedVars, nextSynth := u.nextSynth
             needsRuntime := u.needsRuntime, containsPartialDefs := u.usedPartial
             units := {s.units with
               hits := s.units.hits + u.functions.size
               produced := s.units.produced.insert u.key.first u} }
  return u.entry

private def commitWorker (key : Option SpecKey) (startVar entry : Nat) : EraseM Nat := do
  if let some k := key then
    modify fun s =>
      let workers := s.fnTable.takeWhile (fun e => e.anfIdx ≥ k.first)
      let functions := s.outFuncs.extract k.first s.outFuncs.size
      let u : ErasedUnit := ⟨k,entry,workers,functions,s.arrays,s.loops,
        k.fuel - s.units.remaining,s.nextVar-startVar,s.nextSynth,
        s.needsRuntime,s.containsPartialDefs⟩
      {s with units := {s.units with
        missed := s.units.missed + functions.size
        produced := s.units.produced.insert k.first u}}
  return entry

def freshVar : EraseM AnfVar := do
  let s ← get
  set { s with nextVar := s.nextVar + 1 }
  return s.nextVar

-- Reserve in the enclosing body before lowering a lift. On return,
-- restore the advanced parent cursor before running the continuation.
private def reserveLift (kind : String) : EraseM (Option WorkerOrigin) := do
  let (origin,lifts) := (← get).lifts.reserve kind
  modify fun s => {s with lifts}
  return origin

def freshSynthId : EraseM Nat := do
  let s ← get
  set { s with nextSynth := s.nextSynth + 1 }
  return s.nextSynth

def resolveCsimp (nm : KName) : EraseM KName := do
  let s ← get
  let n := (s.csimpMap.find? nm).getD nm
  -- Lean's native accessor calls its memoizing extern. Our getter uses
  -- the kernel body x.fn (), so redirecting the projection to fnImpl
  -- would recursively call the getter. Keep the actual field projection.
  if nm == .mkStr2 "Thunk" "fn" && n == .mkStr2 "Thunk" "fnImpl" then return nm
  -- The proofs passed to these combinators make their answers
  -- independent of heap identity and reference counts. Keep the safe
  -- kernel definitions instead of installing the unsafe shortcuts.
  if n == .mkSimple "withIsExclusive" || n == .mkSimple "withPtrAddr" then return n
  if !s.allowPartial then return n
  -- A generated recursive companion (notably for Nat.add) is not an
  -- improvement on a registered primitive. Respect explicit overrides.
  if (s.operational.implementedBy n).isNone && (lookupBuiltinByName? n).isSome then return n
  match implementation? s.env s.operational n with
  | .error e => throw e
  | .ok (some dst) =>
    set { s with containsPartialDefs := true }
    return dst
  | .ok none =>
    if s.operational.hasBody n then
      set { s with containsPartialDefs := true }
    return n

private def coldPanic (s : EraseSt) (n : KName) : Bool :=
  ColdPanic.available s.env n fun k =>
    (s.csimpMap.find? k).isSome || (s.allowPartial && (s.operational.implementedBy k).isSome)

def lookupCompiledFn? (nm : KName) (key : List (Nat × KExpr) := []) :
    EraseM (Option CompiledFnEntry) := do
  let s ← get
  match s.fnIndex with
  | none => return s.fnTable.find? (fun e => e.constName == nm && e.staticArgs == key)
  | some table =>
    let some bucket := table.workers.find? nm | return none
    return bucket.find? (fun e => e.staticArgs == key)

def lookupFVarBind (fvars : List (KName × Binding)) (nm : KName) : Option Binding :=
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
  modifyGet fun s => (s.layout, {s with layout := l, wideNames := s.wideNames.map fun _ => .ofList l.wide})

private def wideName (s : EraseSt) (x : AnfVar) : Bool :=
  match s.wideNames with
  | some names => names.contains x
  | none => s.layout.wide.contains x

private def recordSlot (s : EraseSt) (x : AnfVar) (rep : SlotRep) (read := false) : EraseSt :=
  { s with layout := s.layout.bind x rep read
           wideNames := if rep.wide then s.wideNames.map (·.insert x) else s.wideNames }

private def slotRep : RepTy → SlotRep
  | .tagged63 => .tagged63
  | .uint n => .rawWord n.toUInt16
  | .word64 => .rawWord 64
  | .f64 => .f64
  | .f32 => .rawWord 32
  | .v128 => .v128
  | _ => .scannedPtr 0

private def markWide (v : AnfVar) : EraseM Unit :=
  modify fun s => recordSlot s v (.rawWord 64)

private def markField (v : AnfVar) (ty : KExpr) : EraseM Unit := do
  let r := storageRep (← get).env ty
  if r.raw then
    modify fun s => recordSlot s v (if r.wide then slotRep r else .tagged63) true

private def fieldBinders (cv : KCtorVal) (vs : List AnfVar) : EraseM (List AnfVar) := do
  if vs.length != cv.numFields then throw (.illFormedRecursor cv.name)
  (vs.zip (fieldTypes cv)).forM fun (v,t) => markField v t
  return orderFields (ctorRawMask (← get).env cv) vs

private def bindConstructor (cv : KCtorVal) (xs : List AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let mask := ctorRawMask (← get).env cv
  let n := mask.count true
  let dst ← freshVar
  if n > 255 then throw (.rawLayoutOverflow n)
  if n != 0 then
    modify fun s => recordSlot s dst (.scannedPtr n.toUInt8)
  let body ← k (.var dst)
  return (Assurance.packRule cv mask xs dst body).code

/-- Constructors are immutable for this erasure transaction. Cache the
physical indices of a record in source order, including erased fields.
Generic type arguments at the use site still determine Slot.load. -/
private def projectionLayout? (name : KName) : EraseM (Option ProjectionLayout) := do
  let st ← get
  if let some cached := st.fnIndex.bind (·.projections.find? name) then return some cached
  let [cv] := st.env.findCtorListForInd name | return none
  let reps := (fieldTypes cv).map (storageRep st.env)
  let mut scanned := 0
  let mut raw := cv.numFields - reps.countP (·.raw)
  let mut fields := #[]
  for r in reps do
    if r.raw then
      fields := fields.push (raw,r)
      raw := raw+1
    else
      fields := fields.push (scanned,r)
      scanned := scanned+1
  let layout : ProjectionLayout := ⟨cv,fields⟩
  if st.fnIndex.isSome then
    modify fun s => {s with fnIndex := s.fnIndex.map fun t =>
      {t with projections := t.projections.insert name layout}}
  return some layout

private def bindProjection (name : KName) (obj idx : Nat)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let env := (← get).env
  let dst ← freshVar
  let some layout ← projectionLayout? name |
    return .letVal dst (.projField obj idx) (← k (.var dst))
  let cv := layout.ctor
  let field := layout.fields[idx]?
  if let some (_,r) := field then
    if r.raw then modify fun s => recordSlot s dst (if r.wide then slotRep r else .tagged63) true
  let slot := match field with
    | some (i,_) => i
    | none => if idx < cv.numFields then physicalField (ctorRawMask env cv) idx else idx
  let b ← k (.var dst)
  let b := if idx < cv.numFields then RecordUpdate.shareJoinField obj slot dst b else b
  let e := (Assurance.projRule cv obj idx slot dst b).code
  if idx >= cv.numFields || !RecordUpdate.candidate obj dst b then return e
  let tag := cv.cidx.toUInt16
  let fields ← match RecordUpdate.existing obj tag cv.numFields b with
    | some fs => pure fs
    | none => fieldBinders cv (← (List.range cv.numFields).mapM fun _ => freshVar)
  return RecordUpdate.openRecord obj tag fields e

/-- Emit a 1-binding continuation `let dst := rhs in k (.var dst)`. -/
def bindRhs (rhs : AnfRhs) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let dst ← freshVar
  if let .runtimeCall (.bytes .get) _ := rhs then markWide dst
  if let .directCall f _ := rhs then
    if let some d := (← get).outFuncs[f]? then
      if d.signature.wideResult then
        modify fun s => recordSlot s dst d.signature.result
  let body ← k (.var dst)
  return .letVal dst rhs body

private def bindRule {P : AnfVar → AnfExp → Assurance.Site → Prop}
    (rule : (d : AnfVar) → (body : AnfExp) → Assurance.VerifiedLoweringRule (P d body))
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let dst ← freshVar
  let body ← k (.var dst)
  return (rule dst body).code

def atomToVar (a : AnfAtom) (k : AnfVar → EraseM AnfExp) : EraseM AnfExp := do
  match a with
  | .var v => k v
  | .scalar n =>
    let v ← freshVar
    let body ← k v
    return .letVal v (.atom (.scalar n)) body

/-- Fixed-width and floating-point intermediates keep all 64 bits.
    Exact arithmetic uses the tagged numeric calling convention below. -/
private def widePrim (op : AnfPrimOp) (a b : AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let x ← freshVar
  match op with
  | .fp _ => modify fun s => recordSlot s x .f64
  | _ => markWide x
  return .letVal x (.prim op a b) (← k (.var x))

/-- Inspect the already resolved continuation, so custom arithmetic
    instances and other uses of the converted Nat keep their semantics.
    Constant word division also handles zero and powers of two. -/
private def fromWord (a : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let x ← freshVar
  let body ← k (.var x)
  if let .letVal y (.runtimeCall (.numeric op) [.var v, .scalar d]) rest _ := body then
    if x == v && (op == .mod || op == .div) && d < 2^62 && !expMentionsVar x rest then
      let rhs := AnfRhs.prim (if op == .mod then .mod else .div) a (.scalar d)
      -- An immediate conversion back to a word needs no Nat at all.
      if let .letVal w (.runtimeCall (.numeric .low) [.var u]) tail _ := rest then
        if u == y && !expMentionsVar y tail && wideName (← get) w then
          return .letVal w rhs tail
      -- Remainders by nonzero literals and quotients by d >= 4 fit
      -- the 62-bit payload. Otherwise box only the final result.
      if (if op == .mod then d != 0 else d == 0 || d >= 4) then
        return .letVal y rhs rest
      markWide x
      return .letVal x rhs (.letVal y (.runtimeCall (.numeric .fromWord) [.var x]) rest)
  return .letVal x (.runtimeCall (.numeric .fromWord) [a]) body

private def numericRhs (op : NumOp) (xs : List AnfAtom) : AnfRhs :=
  match op,xs with
  | .add, [a,b] => (Assurance.Rules.natAdd a b).rhs
  | .sub, [a,b] => (Assurance.Rules.natSub a b).rhs
  | .mul, [a,b] => (Assurance.Rules.natMul a b).rhs
  | .div, [a,b] => (Assurance.Rules.natDiv a b).rhs
  | .mod, [a,b] => (Assurance.Rules.natMod a b).rhs
  | .band, [a,b] => (Assurance.Rules.natLand a b).rhs
  | .bor, [a,b] => (Assurance.Rules.natLor a b).rhs
  | .bxor, [a,b] => (Assurance.Rules.natXor a b).rhs
  | .shl, [a,b] => (Assurance.Rules.natShiftLeft a b).rhs
  | .shr, [a,b] => (Assurance.Rules.natShiftRight a b).rhs
  | .eq, [a,b] => (Assurance.Rules.natBeq a b).rhs
  | .lt, [a,b] => (Assurance.Rules.natDecLt a b).rhs
  | .le, [a,b] => (Assurance.Rules.natDecLe a b).rhs
  | .iadd, [a,b] => (Assurance.Rules.intAdd a b).rhs
  | .isub, [a,b] => (Assurance.Rules.intSub a b).rhs
  | .imul, [a,b] => (Assurance.Rules.intMul a b).rhs
  | .tdiv, [a,b] => (Assurance.Rules.intTdiv a b).rhs
  | .tmod, [a,b] => (Assurance.Rules.intTmod a b).rhs
  | .ediv, [a,b] => (Assurance.Rules.intEdiv a b).rhs
  | .emod, [a,b] => (Assurance.Rules.intEmod a b).rhs
  | .ieq, [a,b] => (Assurance.Rules.intBeq a b).rhs
  | .ilt, [a,b] => (Assurance.Rules.intDecLt a b).rhs
  | .ile, [a,b] => (Assurance.Rules.intDecLe a b).rhs
  | .intOfNat, [a] => (Assurance.Rules.intOfNat a).rhs
  | .negSucc, [a] => (Assurance.Rules.intNegSucc a).rhs
  | .neg, [a] => (Assurance.Rules.intNeg a).rhs
  | .abs, [a] => (Assurance.Rules.intNatAbs a).rhs
  | .low, [a] => (Assurance.Rules.wordOfNat a).rhs
  | _, _ => .runtimeCall (.numeric op) xs

private def number (op : NumOp) (xs : List AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  match op with
  | .intOfNat | .neg | .negSucc | .abs | .iadd | .isub | .imul | .ilt | .ile
  | .ieq | .tdiv | .tmod | .ediv | .emod | .testBit | .maskBit | .setBit | .mulMod | .mulModBarrett | .addMod | .addOnce | .subWrap =>
    modify fun s => { s with needsRuntime := true }
  | _ => pure ()
  if let (.intOfNat, [.scalar n]) := (op, xs) then
    if n < 2^61 then return ← k (.scalar n)
  if let (.fromWord, [a]) := (op, xs) then return ← fromWord a k
  bindRhs (numericRhs op xs) k

/-- Narrow only at a machine-word boundary. A boxed Nat contributes its
    low digit, whereas an existing wide word already has the desired ABI. -/
private def lowWord (a : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  match a with
  | .scalar _ => k a
  | .var v =>
    if wideName (← get) v then return ← k a
    let x ← freshVar
    markWide x
    return .letVal x (Assurance.Rules.wordOfNat a).rhs (← k (.var x))

/-- Truncate toward zero with Lean's saturating UInt64 conversion. The
    unsigned interval [1,+inf] excludes negative values and all NaNs.
    In [1,2^64) the implicit leading bit goes to position 63, then the
    biased exponent determines a right shift in [0,63]. Outside that
    interval masks discard the speculative shift result. -/
private def floatToUInt64 (x : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  widePrim .lshr x (.scalar 52) fun exp =>
  widePrim .shl x (.scalar 11) fun frac =>
  widePrim .bitOr frac (.scalar 0x8000000000000000) fun sig =>
  widePrim .sub64 (.scalar 1086) exp fun shift =>
  widePrim .lshr sig shift fun value =>
  widePrim .le (.scalar 1023) exp fun atLeastOne =>
  widePrim .le x (.scalar 0x7ff0000000000000) fun atMostInf =>
  widePrim .bitAnd atLeastOne atMostInf fun valid =>
  widePrim .sub64 (.scalar 0) valid fun mask =>
  widePrim .lt (.scalar 1086) exp fun overflow =>
  widePrim .sub64 (.scalar 0) overflow fun saturate =>
  widePrim .bitOr value saturate fun capped =>
  widePrim .bitAnd capped mask k

/-- Share one tail loop per conversion. Generic slots have the same
    representation in cons cells and arrays. An array read borrows a slot,
    and ordinary Perceus insertion retains it when constructing the list. -/
private def arrayWorker (op : BuiltinPrim) (arity : Nat) : EraseM Nat := do
  let name := match op with
    | .arrayToList => "_array_to_list"
    | _ => "_list_to_array_aux"
  let ds := (← get).outFuncs
  let direction := match op with | .arrayToList => 1 | _ => 0
  let id := ((← get).loops.lookup direction).getD ds.size
  if id == ds.size then
    let body : AnfExp := match op with
      | .arrayToList =>
        -- Descend from size to zero, consing in reverse traversal order.
        .letVal 3 (.prim .eq (.var 1) (.scalar 0)) <|
          .ifScalar (.var 3) (.ret (.var 2)) <|
          .letVal 4 (.prim .sub (.var 1) (.scalar 1)) <|
          .letVal 5 (.arrayGet 0 (.var 4)) <|
          .letVal 6 (.ctorBox 1 [.var 5,.var 2]) <|
          .tailCall id [.var 0,.var 4,.var 6]
      | _ =>
        .cases 0 [.mk 0 true [] (.ret (.var 1)), .mk 1 false [2,3]
          (.letVal 4 (.arrayPushCow 1 (.var 2)) (.tailCall id [.var 3,.var 4]))] none
    let params := (List.range arity).map (·, BorrowMode.owned)
    let scalarParams := match op with | .arrayToList => [1] | _ => []
    let d : AnfFunDecl := { name, params, body, signature := .scalars scalarParams, nextFreshId := 8 }
    modify fun s => { s with outFuncs := s.outFuncs.push d, loops := (direction,id) :: s.loops }
  return id

private def arrayLoop (op : BuiltinPrim) (args : List AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  bindRhs (.directCall (← arrayWorker op args.length) args) k

private def hashMultiplier : AnfAtom := .scalar 0xc6a4a7935bd1e995

private def xorShift47 (x : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  widePrim .lshr x (.scalar 47) fun y => widePrim .bitXor x y k

/-- Lean's mixHash xors the multiplier after the shift. Its string
    hash instead multiplies the mixed block at this point. -/
private def hashBlock (str : Bool) (h x : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  widePrim .mul x hashMultiplier fun prod =>
  xorShift47 prod fun mixed =>
  widePrim (if str then .mul else .bitXor) mixed hashMultiplier fun key =>
  widePrim .bitXor h key fun joined =>
  widePrim .mul joined hashMultiplier k

/-- The literal hash uses the low word as its seed, then mixes all
    remaining words in little-endian order, including interior zeros. -/
private def natHash (a : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let key := 9
  let id := ((← get).loops.lookup key).getD (← get).outFuncs.size
  if id == (← get).outFuncs.size then
    let n ← freshVar
    let h ← freshVar
    let saved ← swapLayout (FieldLayout.words [h] true)
    let step ← lowWord (.var n) fun x =>
      hashBlock false (.var h) x fun v =>
      number .shr [.var n,.scalar 64] fun rest => pure (.tailCall id [rest,v])
    let layout ← swapLayout saved
    let worker : AnfFunDecl := {
      name := "_literal_nat_hash", params := [(n,.owned),(h,.owned)]
      signature := layout, body := .ifScalar (.var n) step (.ret (.var h))
      nextFreshId := (← get).nextVar + 16 }
    modify fun st => { st with
      outFuncs := st.outFuncs.push worker
      loops := (key,id) :: st.loops }
  lowWord a fun seed => number .shr [a,.scalar 64] fun rest =>
    bindRhs (.directCall id [rest,seed]) k

/-- MurmurHash64A over the UTF-8 bytes, with Lean's seed. Load only
    existing bytes, including in the final unaligned block. -/
private def stringHash (s : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let id := (← get).outFuncs.size
  let src ← freshVar
  let len ← freshVar
  let pos ← freshVar
  let h ← freshVar
  let block ← freshVar
  let params := [src,len,pos,h,block]
  let saved ← swapLayout {FieldLayout.words [h,block] true with
    slots := (FieldLayout.words [h,block]).slots ++ (FieldLayout.scalars [len,pos]).slots}
  let finish := fun value => xorShift47 value fun a =>
    widePrim .mul a hashMultiplier fun b => xorShift47 b fun c => pure (.ret c)
  let tail ← widePrim .bitXor (.var h) (.var block) fun last =>
    widePrim .mul last hashMultiplier finish
  let done ← bindRhs (.prim .bitAnd (.var len) (.scalar 7)) fun remBytes => do
    return .ifScalar remBytes tail (← finish (.var h))
  let step ← bindRhs (.runtimeCall (.bytes .get) [.var src,.var pos]) fun byte =>
    bindRhs (.prim .bitAnd (.var pos) (.scalar 7)) fun offset =>
    bindRhs (.prim .mul offset (.scalar 8)) fun shift =>
    widePrim .shl byte shift fun bits =>
    widePrim .bitOr (.var block) bits fun word =>
    bindRhs (.prim .add (.var pos) (.scalar 1)) fun next =>
    bindRhs (.prim .eq offset (.scalar 7)) fun full => do
      let again := fun a b => AnfExp.tailCall id [.var src,.var len,next,a,b]
      let rotate ← hashBlock true (.var h) word fun mixed => pure (again mixed (.scalar 0))
      return .ifScalar full rotate (again (.var h) word)
  let body ← bindRhs (.prim .lt (.var pos) (.var len)) fun more => pure (.ifScalar more step done)
  let layout ← swapLayout saved
  let worker : AnfFunDecl := {
    name := "_stringHash", params := params.map (·,.owned),
    signature := layout, body, nextFreshId := (← get).nextVar + 16 }
  modify fun st => { st with outFuncs := st.outFuncs.push worker }
  atomToVar s fun v => bindRhs (.arrayLen v) fun n =>
    widePrim .mul n hashMultiplier fun a =>
    widePrim .bitXor a (.scalar 11) fun seed =>
    bindRhs (.directCall id [.var v,n,.scalar 0,seed,.scalar 0]) k

/-- The fast string accessor carries a proof of a valid character
    boundary. Do not read any continuation byte before testing the lead. -/
private def decodeUtf8Step (s i : AnfAtom) (k : AnfAtom → UInt64 → EraseM AnfExp) : EraseM AnfExp :=
  let read := fun j next => bindRhs (.runtimeCall (.bytes .get) [s,j]) next
  read i fun lead => do
    let rec more (offset : UInt64) (acc : AnfAtom) : Nat → EraseM AnfExp
      | 0 => k acc offset
      | n+1 => bindRhs (.prim .add i (.scalar offset)) fun j =>
        read j fun byte =>
        utf8Continue (fun _ op a b => bindRhs (.prim op a b)) acc byte fun x =>
          more (offset+1) x n
    let decode := fun mask count =>
      bindRhs (.prim .bitAnd lead (.scalar mask)) fun a => more 1 a count
    let test := fun (_ : Nat) bound (yes no : EraseM AnfExp) =>
      bindRhs (.prim .lt lead (.scalar bound)) fun cond => do
        return .ifScalar cond (← yes) (← no)
    utf8Lead test (k lead 1) decode

private def decodeUtf8At (s i : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  decodeUtf8Step s i fun cp _ => k cp

/-- Walk back over UTF-8 continuation bytes. Raw positions can point
    inside a code point or past the buffer. In the latter case Lean
    decrements the arbitrary precision index without reading memory. -/
private def prevUtf8 (s p : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  atomToVar s fun str => atomToVar p fun pos =>
  bindRhs (.projField pos 0) fun index =>
  bindRhs (.arrayLen str) fun len => do
    let done ← freshSynthId
    let loop ← freshSynthId
    let result ← freshVar
    let i ← freshVar
    let finish ← bindRhs (.ctorBox 0 [.var result]) k
    let step ← bindRhs (.prim .sub (.var i) (.scalar 1)) fun prev =>
      bindRhs (.runtimeCall (.bytes .get) [s,prev]) fun byte =>
      bindRhs (.prim .bitAnd byte (.scalar 192)) fun bits =>
      bindRhs (.prim .eq bits (.scalar 128)) fun cont =>
        pure (.ifScalar cont (.jmp loop [prev]) (.jmp done [prev]))
    let body := AnfExp.ifScalar (.var i) step (.jmp done [.scalar 0])
    let past ← number .sub [index,.scalar 1] fun prev => pure (.jmp done [prev])
    let start ← number .le [index,len] fun ok => pure (.ifScalar ok (.jmp loop [index]) past)
    return .jp done [result] finish (.jp loop [i] body start)

/-- Elaborate a non-tail continuation only once. Sharing here matters for
    sequential tests in generated workers, where copying the continuation
    into both arms can double the remaining program at each test. -/
private def joinBranches (wide : Bool) (k : AnfAtom → EraseM AnfExp)
    (visit : (AnfAtom → EraseM AnfExp) → EraseM AnfExp) : EraseM AnfExp := do
  if !(← get).allowPartial then return ← visit k
  let result ← freshVar
  if wide then markWide result
  let rest ← k (.var result)
  match rest with
  | .ret (.var v) =>
    if v == result then return ← visit fun a => pure (.ret a)
  | .jmp j [.var v] =>
    if v == result then return ← visit fun a => pure (.jmp j [a])
  | _ => pure ()
  let j ← freshSynthId
  let body ← visit fun a => pure (.jmp j [a])
  return .jp j [result] rest body

/-- In a valid String an in-bounds raw offset is either a leading
    byte or a continuation byte. A continuation has the same semantics
    as an offset past the end: get returns the default character and
    next advances one byte. Compare arbitrary Nat offsets before reading.
    Preserve big-Nat addition for the past-end case. -/
private def rawPosition (advance : Bool) (s p : AnfAtom) (k : AnfAtom → EraseM AnfExp) :
    EraseM AnfExp :=
  atomToVar s fun str => atomToVar p fun pos =>
  bindRhs (.projField pos 0) fun index =>
  bindRhs (.arrayLen str) fun len =>
  joinBranches false k fun done => do
    let fallback := AnfAtom.scalar (default : Char).toNat.toUInt64
    let pack := fun j => bindRhs (.ctorBox 0 [j]) done
    let past ← if advance then number .add [index,.scalar 1] pack else done fallback
    let hit ← bindRhs (.runtimeCall (.bytes .get) [s,index]) fun lead => do
      let test := fun bound (yes no : EraseM AnfExp) =>
        bindRhs (.prim .lt lead (.scalar bound)) fun c => do
          return .ifScalar c (← yes) (← no)
      if advance then
        let next := fun n => bindRhs (.prim .add index (.scalar n)) pack
        test 192 (next 1) (test 224 (next 2) (test 240 (next 3) (next 4)))
      else
        test 128 (done lead) (test 192 (done fallback) (decodeUtf8At s index done))
    number .lt [index,len] fun ok => pure (.ifScalar ok hit past)

/-- A valid raw position identifies a leading byte or the exact end of
    a valid UTF-8 string. Check even an arbitrary-precision index before
    the byte read. -/
private def rawValid (s p : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  atomToVar s fun str => atomToVar p fun pos =>
  bindRhs (.projField pos 0) fun index =>
  bindRhs (.arrayLen str) fun len =>
  joinBranches false k fun done => do
    let past ← number .eq [index,len] done
    let hit ← bindRhs (.runtimeCall (.bytes .get) [s,index]) fun lead =>
      bindRhs (.prim .bitAnd lead (.scalar 192)) fun bits =>
      bindRhs (.prim .eq bits (.scalar 128)) fun cont =>
        bindRhs (.prim .eq cont (.scalar 0)) done
    number .lt [index,len] fun ok => pure (.ifScalar ok hit past)

/-- Round a binary significand to nearest, breaking exact ties toward
    the even retained bit. Shift counts here range from 29 to 53. -/
private def roundShift (x shift : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  widePrim .lshr x shift fun high =>
  widePrim .bitAnd high (.scalar 1) fun parity =>
  widePrim .sub64 shift (.scalar 1) fun below =>
  widePrim .shl (.scalar 1) below fun half =>
  widePrim .sub64 half (.scalar 1) fun mask =>
  widePrim .add x mask fun biased =>
  widePrim .add biased parity fun rounded =>
  widePrim .lshr rounded shift k

/-- IEEE binary64 to binary32. Bias adjustment before rounding lets
    carries enter the exponent, including the transition to infinity.
    Subnormals round directly from the full 53-bit significand. -/
private def narrowFloat (x : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  widePrim .lshr x (.scalar 32) fun top =>
  widePrim .bitAnd top (.scalar 0x80000000) fun sign =>
  widePrim .bitAnd x (.scalar 0x7fffffffffffffff) fun mag =>
  widePrim .lshr mag (.scalar 52) fun exp =>
  joinBranches true k fun finish => do
    let next := fun n => widePrim .bitOr n sign finish
    let nan ← finish (.scalar 0x7fc00000)
    let overflow ← bindRhs (.prim .lt (.scalar 0x7ff0000000000000) mag) fun c => do
      return .ifScalar c nan (← next (.scalar 0x7f800000))
    let normal ← widePrim .sub64 mag (.scalar 0x3800000000000000) fun bits =>
      roundShift bits (.scalar 29) next
    let large ← bindRhs (.prim .lt exp (.scalar 1151)) fun c =>
      pure (.ifScalar c normal overflow)
    let sub ← widePrim .bitAnd mag (.scalar 0xfffffffffffff) fun frac =>
      widePrim .bitOr frac (.scalar 0x10000000000000) fun sig =>
      widePrim .sub64 (.scalar 926) exp fun shift => roundShift sig shift next
    let small ← bindRhs (.prim .lt exp (.scalar 873)) fun c => do
      return .ifScalar c (← next (.scalar 0)) sub
    bindRhs (.prim .lt exp (.scalar 897)) fun c => pure (.ifScalar c small large)

/-- Binary32 subnormals are integer multiples of 2^-149, exactly
    representable in binary64. Preserve the sign of zero. -/
private def widenFloat (x : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  widePrim .bitAnd x (.scalar 0x80000000) fun top =>
  widePrim .shl top (.scalar 32) fun sign =>
  widePrim .bitAnd x (.scalar 0x7fffffff) fun mag =>
  widePrim .shl mag (.scalar 29) fun bits =>
  joinBranches true k fun finish => do
    let next := fun n => widePrim .bitOr n sign finish
    let tiny ← widePrim (.fp .fromUInt) mag (.scalar 0) fun n =>
      widePrim (.fp .mul) n (.scalar 0x36a0000000000000) next
    let normal ← widePrim .add bits (.scalar 0x3800000000000000) next
    let special ← bindRhs (.prim .eq mag (.scalar 0x7f800000)) fun inf => do
      let nan ← finish (.scalar 0x7ff8000000000000)
      return .ifScalar inf (← next (.scalar 0x7ff0000000000000)) nan
    let large ← bindRhs (.prim .lt mag (.scalar 0x7f800000)) fun c =>
      pure (.ifScalar c normal special)
    bindRhs (.prim .lt mag (.scalar 0x800000)) fun c => pure (.ifScalar c tiny large)

private def floatExtreme (isMin : Bool) (a b : AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  -- Equal values differ in bits only for the two signed zeros.
  let same ← widePrim (if isMin then .bitOr else .bitAnd) a b k
  let unordered ← widePrim (.fp .add) a b k
  let equal ← bindRhs (.prim (.fp .eq) a b) fun c => pure (.ifScalar c same unordered)
  let gt ← bindRhs (.prim (.fp .lt) b a) fun c => do
    return .ifScalar c (← k (if isMin then b else a)) equal
  bindRhs (.prim (.fp .lt) a b) fun c => do
    return .ifScalar c (← k (if isMin then a else b)) gt

/-- Compare the packed bytes up to the shorter length. Valid UTF-8
    preserves the order of Unicode scalar values. -/
private def compareString (a b : AnfAtom) (ltOnly : Bool)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let id := (← get).outFuncs.size
  let result := fun n => AnfExp.ret (.scalar n)
  let cmp := fun x y => AnfExp.letVal 8 (.prim .lt x y)
    (.ifScalar (.var 8) (result 0) (result 2))
  let done : AnfExp := .letVal 9 (.prim .eq (.var 2) (.var 3))
    (.ifScalar (.var 9) (result 1) (cmp (.var 2) (.var 3)))
  let step : AnfExp :=
    .letVal 5 (.runtimeCall (.bytes .get) [.var 0,.var 4]) <|
    .letVal 6 (.runtimeCall (.bytes .get) [.var 1,.var 4]) <|
    .letVal 7 (.prim .eq (.var 5) (.var 6)) <|
    .ifScalar (.var 7) (.letVal 10 (.prim .add (.var 4) (.scalar 1))
      (.tailCall id [.var 0,.var 1,.var 2,.var 3,.var 10])) (cmp (.var 5) (.var 6))
  let body : AnfExp :=
    .letVal 11 (.prim .lt (.var 4) (.var 2)) <|
    .letVal 12 (.prim .lt (.var 4) (.var 3)) <|
    .letVal 13 (.prim .bitAnd (.var 11) (.var 12)) <|
    .ifScalar (.var 13) step done
  let worker : AnfFunDecl := {
    name := "_stringCompare", params := (List.range 5).map (·,.owned)
    body, signature := .scalars [2,3,4] true, nextFreshId := 16 }
  modify fun st => { st with outFuncs := st.outFuncs.push worker }
  atomToVar a fun x => atomToVar b fun y =>
    bindRhs (.arrayLen x) fun n => bindRhs (.arrayLen y) fun m =>
    bindRhs (.directCall id [.var x,.var y,n,m,.scalar 0]) fun ord =>
      if ltOnly then bindRhs (.prim .eq ord (.scalar 0)) k else k ord

/-- Evaluate the even polynomial in r² on [-π/4, π/4]. Coefficients
    are the rounded reciprocals of alternating factorials. -/
private def trigPoly (z : AnfAtom) (k : AnfAtom → EraseM AnfExp) :
    List UInt64 → EraseM AnfExp
  | [] => k (.scalar 0)
  | c :: cs => trigPoly z (fun p =>
      widePrim (.fp .mul) z p fun t => widePrim (.fp .add) (.scalar c) t k) cs

/-- Payne-Hanek reduction for large finite arguments. The fixed-point
    factor is floor(2^1152 * 2 / π). Keep the low quadrant bits and
    64 fractional bits, centering the fraction around zero. -/
private def reduceLargeAngle (x : AnfAtom) (k : AnfAtom → AnfAtom → EraseM AnfExp) :
    EraseM AnfExp :=
  let factor : Nat := 0xa2f9836e4e441529fc2757d1f534ddc0db6295993c439041fe5163abdebbc561b7246e3a424dd2e006492eea09d1921cfe1deb1cb129a73ee88235f52ebb4484e99c7026b45f7e413991d639835339f49c845f8bbdf9283b1ff897ffde05980fef2f118b5a0a6d1f6d367ecf27cb09b74f463f669e5fea2d7527bac7ebe5f17b3d0739f78a5292ea6bfb5fb11f8d5d08
  bindRhs (.prim .lshr x (.scalar 52)) fun exponent =>
  bindRhs (.prim .sub (.scalar 2227) exponent) fun shift =>
  bindRhs (.prim .bitAnd x (.scalar 0xfffffffffffff)) fun frac =>
  bindRhs (.prim .bitOr frac (.scalar 0x10000000000000)) fun mantissa =>
  bindRhs (.runtimeCall (.natLiteral factor) []) fun scale =>
  number .mul [mantissa,scale] fun prod =>
  number .shr [prod,shift] fun turns =>
  lowWord turns fun whole =>
  bindRhs (.prim .sub shift (.scalar 64)) fun digits =>
  number .shr [prod,digits] fun fixed =>
  lowWord fixed fun bits =>
  widePrim .lshr bits (.scalar 63) fun up =>
  widePrim .add whole up fun q =>
  widePrim .sub64 (.scalar 0) up fun mask =>
  widePrim .bitXor bits mask fun flipped =>
  widePrim .add flipped up fun mag =>
  widePrim (.fp .fromUInt) mag (.scalar 0) fun positive =>
  widePrim .shl up (.scalar 63) fun sign =>
  widePrim .bitXor positive sign fun signed =>
  widePrim (.fp .mul) signed (.scalar 0x3bf921fb54442d18) (k q)

/-- Reduce to a quadrant, then use the sine or cosine series as
    appropriate. The fast path splits π/2 to avoid cancellation. -/
private def trig (cosine : Bool) (input : AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let j ← freshSynthId
  let angle ← freshVar
  let quadrant ← freshVar
  markWide angle
  markWide quadrant
  let r := AnfAtom.var angle
  let jump := fun q y => (pure (AnfExp.jmp j [q,y]) : EraseM AnfExp)
  let eval ← widePrim .add (.var quadrant) (.scalar (if cosine then 1 else 0)) fun phase =>
    widePrim .shl phase (.scalar 62) fun shifted =>
    widePrim .bitXor shifted (if cosine then .scalar 0 else input) fun toggled =>
    widePrim .bitAnd toggled (.scalar 0x8000000000000000) fun sign =>
    widePrim (.fp .mul) r r fun z =>
    bindRhs (.prim .bitAnd phase (.scalar 1)) fun odd => do
      let finish := fun a => widePrim .bitXor a sign k
      let sin ← trigPoly z (fun p => widePrim (.fp .mul) r p finish)
        [0x3ff0000000000000,0xbfc5555555555555,0x3f81111111111111,0xbf2a01a01a01a01a,
         0x3ec71de3a556c734,0xbe5ae64567f544e4,0x3de6124613a86d09,0xbd6ae7f3e733b81f,
         0x3ce952c77030ad4a,0xbc62f49b46814157]
      let cos ← trigPoly z finish
        [0x3ff0000000000000,0xbfe0000000000000,0x3fa5555555555555,0xbf56c16c16c16c17,
         0x3efa01a01a01a01a,0xbe927e4fb7789f5c,0x3e21eed8eff8d898,0xbda93974a8c07c9d,
         0x3d2ae7f3e733b81f,0xbca6827863b97d97]
      return .ifScalar odd cos sin
  let body ← widePrim .bitAnd input (.scalar 0x7fffffffffffffff) fun x => do
    -- Adding 1.5 * 2^52 rounds to the nearest integer. Its low two
    -- mantissa bits already encode the quadrant.
    let magic := AnfAtom.scalar 0x4338000000000000
    let fast ← widePrim (.fp .mul) x (.scalar 0x3fe45f306dc9c883) fun turns =>
      widePrim (.fp .add) turns magic fun rounded =>
      widePrim (.fp .sub) rounded magic fun q =>
      widePrim (.fp .mul) q (.scalar 0x3ff921fb54400000) fun hi =>
      widePrim (.fp .mul) q (.scalar 0x3dd0b4611a626331) fun lo =>
      widePrim (.fp .sub) x hi fun rem => widePrim (.fp .sub) rem lo (jump rounded)
    let slow ← reduceLargeAngle x jump
    let exceptional ← widePrim (.fp .sub) input input k
    let large ← bindRhs (.prim .lt x (.scalar 0x7ff0000000000000)) fun finite =>
      pure (.ifScalar finite slow exceptional)
    bindRhs (.prim .lt x (.scalar 0x4110000000000000)) fun small =>
      pure (.ifScalar small fast large)
  return .jp j [quadrant,angle] eval body

private def ringOp? : AnfPrimOp → Option Assurance.FixedOp
  | .add => some .add
  | .sub64 => some .sub
  | .mul => some .mul
  | _ => none

private def maskedArithmetic (uint : Bool) (w : Nat) (op : Assurance.FixedOp) (a b : AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let intermediate ← freshVar
  markWide intermediate
  let dst ← freshVar
  markWide dst
  let tail ← k (.var dst)
  return if uint then (Assurance.narrowRule w op a b intermediate dst tail).code
    else (Assurance.fixedRule w op a b intermediate dst tail).code

/-- Width-preserving operations need no second truncation. For shifts
    Lean masks the count by the operand width, including for literals. -/
private def unsignedOp (bits : UInt64) (op : AnfPrimOp) (a b : AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  let apply := fun y => widePrim op a y fun x =>
    if op == .shl then widePrim (Assurance.narrowMask bits.toNat) x (.scalar 0) k else k x
  if let some ring := ringOp? op then maskedArithmetic true bits.toNat ring a b k
  else if op == .shl || op == .lshr then
    match b with
    | .scalar n => apply (.scalar (n &&& (bits - 1)))
    | _ => widePrim .bitAnd b (.scalar (bits - 1)) apply
  else apply b

/-- Init implements these primitives with a function-valued Nat.rec
whose fuel is the entire input. Strictly constructing that many closures
overflows the stack even on a single live word. Shift the arbitrary-width
operand one bit per backedge and preserve the zero case of both scans. -/
private def scanNat (trailing : Bool) (a : AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let j ← freshSynthId
  let r ← freshVar
  let count ← freshVar
  let finish ← k (.var count)
  let advance ← number .shr [.var r,.scalar 1] fun next =>
    number .add [.var count,.scalar 1] fun n => pure (.jmp j [next,n])
  let body ← number .lt [.var r,.scalar 2] fun small =>
    if trailing then
      number .mod [.var r,.scalar 2] fun odd =>
        number .bor [small,odd] fun stop => pure (.ifScalar stop finish advance)
    else pure (.ifScalar small finish advance)
  return .jp j [r,count] body (.jmp j [a,.scalar 0])

private def scalarFp (op : ScalarFp) (xs : List AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let x ← freshVar
  if !op.comparison then
    let rep := if op == .promote || op == .fma64 then SlotRep.f64 else .rawWord 32
    modify fun s => recordSlot s x rep
  return .letVal x (.runtimeCall (.scalarFp op) xs) (← k (.var x))

private def magnitudeMask (single : Bool) : UInt64 :=
  if single then 0x7fffffff else 0x7fffffffffffffff

/-- Peel decimal digits with exact quotient and remainder. Consing them
    least-significant first produces a forward UTF-8 spine without mutating
    a shared magnitude. The word formatter is only used for small inputs. -/
private def decimalNat (a : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let process := (← get).process
  let key := 2
  let i := ((← get).loops.lookup key).getD (← get).outFuncs.size
  if i == (← get).outFuncs.size then
    let digits : AnfFunDecl := {
      name := "_decimal_digits", params := [(0,.owned),(1,.owned)], nextFreshId := 8
      body := .letVal 2 (.runtimeCall (.numeric .mod) [.var 0,.scalar 10]) <|
        .letVal 3 (.prim .add (.var 2) (.scalar 48)) <|
        .letVal 4 (.ctorBox 1 [.var 3,.var 1]) <|
        .letVal 5 (.runtimeCall (.numeric .div) [.var 0,.scalar 10]) <|
        .ifScalar (.var 5) (.tailCall (i+1) [.var 5,.var 4]) (.ret (.var 4)) }
    let small : RuntimeOp := if process then .process .decimal else .bytes .reprNat
    let large : AnfExp := .letVal 4 (.runtimeCall (.bytes .ofList) [.var 3]) (.ret (.var 4))
    let worker : AnfFunDecl := {
      name := "_decimal_nat", params := [(0,.owned)], nextFreshId := 8
      body := .letVal 1 (.runtimeCall (.numeric .le) [.var 0,.scalar (2^62-1)]) <|
        .ifScalar (.var 1)
          (.letVal 2 (.runtimeCall small [.var 0]) (.ret (.var 2)))
          (.letVal 3 (.directCall (i+1) [.var 0,.scalar 0]) large) }
    modify fun st => { st with
      outFuncs := (st.outFuncs.push worker).push digits
      needsRuntime := true
      loops := (key,i) :: st.loops }
  bindRhs (.directCall i [a]) k

def emitBuiltinCall (prim : BuiltinPrim) (compAtoms : List AnfAtom)
    (k : AnfAtom → EraseM AnfExp) (typedArray : Bool := false) : EraseM AnfExp := do
  if !typedArray && (← get).arrays.enabled then
    match prim with
    | .arrayReserve | .arrayEmpty | .arrayGet | .arraySet | .arrayPush | .arrayReplicate
    | .arraySwap | .arrayPop | .arrayToList | .listToArray | .listToArrayAux
    | .runtime (.bytes .arrayList) | .runtime (.bytes .listArray) =>
      modify fun s => {s with arrays := {s.arrays with generic := true}}
    | .runtime (.bytes .pack) | .runtime (.bytes .unpack) =>
      modify fun s => {s with arrays := s.arrays.exclude (.mkSimple "UInt8")}
    | _ => pure ()
  -- The runtime-free lowering currently drops FieldLayout, including
  -- wide registers. Refuse that ABI before it can discard a sign bit.
  match prim with
  | .prevChar | .f32Bits | .floatToF32 | .f32ToFloat
  | .natHash | .hashMix32 | .sin | .cos | .hashMix | .hashString | .hashBytes | .decodeChar | .fmin | .fmax | .strCmp | .strLt | .reprSize
  | .runtime (.scalarFp _) | .floatTest .. | .floatAbs _ | .neg32 | .wordToSingle | .floatToSmall ..
  | .runtime (.bytes _) | .byteArrayEmpty | .fromUTF8 | .fp _ | .floatOfNat | .floatToUInt | .floatBits
  | .arrayUSize | .u8OfNat | .u16OfNat | .u32OfNat | .narrow .. | .narrowNeg _ | .narrowNot _
  | .u32Add | .u32Sub | .u32Mul | .u32Div | .u32Mod | .u32And | .u32Or | .u32Xor | .u32Shl | .u32Shr
  | .u64OfNat | .wordNeg | .wordNot
  | .u64Add | .u64Sub | .u64Mul | .u64Div | .u64Mod | .u64And | .u64Or | .u64Xor | .u64Shl | .u64Shr
  | .runtime .atomicLoadU64 | .runtime .atomicStoreU64 | .runtime .atomicCasU64
  | .runtime .atomicFetchAddU64 | .runtime .atomicFetchOrU64 | .runtime .atomicFenceSeqCst =>
    modify fun st => { st with needsRuntime := true }
  | _ => pure ()
  let k := match prim with
    | .runtime .atomicLoadU64 | .runtime .atomicStoreU64 | .runtime .atomicCasU64 | .runtime .atomicFetchAddU64 | .runtime .atomicFetchOrU64 | .runtime .atomicFenceSeqCst
    | .u64Add | .u64Sub | .u64Mul | .u64Div | .u64Mod | .u64And | .u64Or | .u64Xor | .u64Shl | .u64Shr =>
      fun a => do
        if let .var v := a then markWide v
        k a
    | _ => k
  match prim, compAtoms with
  | .platformBits, [_] => bindRhs (.ctorBox 0 [.scalar 64]) k
  | .arrayPop, [a] =>
    modify fun st => {st with needsRuntime := true}
    bindRhs (.runtimeCall .arrayPop [a]) k
  | .sin, [a] => trig false a k
  | .cos, [a] => trig true a k
  | .strCmp, [a,b] => compareString a b false k
  | .strLt, [a,b] => compareString a b true k
  -- A natural above the tagged range is a pointer, even at a numeric
  -- entry. Route typeclass and builtin calls through the same size test.
  | .reprSize, [a] => number .fromWord [a] fun n => decimalNat n k
  | .runtime (.bytes .reprNat), [a] => decimalNat a k
  | .intToNat, [a] =>
    number .ilt [a,.scalar 0] fun neg => do
      return .ifScalar neg (← k (.scalar 0)) (← number .abs [a] k)
  | .hashMix32, [h,x] =>
    unsignedOp 32 .mul x (.scalar 0xcc9e2d51) fun a =>
    widePrim .lshr a (.scalar 15) fun b =>
    widePrim .bitXor a b fun c =>
    unsignedOp 32 .mul c (.scalar 0x1b873593) fun d =>
    widePrim .bitXor h d fun e =>
    widePrim .shl e (.scalar 13) fun hi =>
    widePrim .lshr e (.scalar 19) fun lo =>
    widePrim .bitOr hi lo fun rot =>
    widePrim .mul rot (.scalar 5) fun m => unsignedOp 32 .add m (.scalar 0xe6546b64) k
  | .hashMix, [a,b] => hashBlock false a b k
  | .natHash, [a] => natHash a k
  | .hashBytes, [b] => stringHash b k
  | .hashString, [s] => stringHash s k
  | .decodeChar, [s,i] => decodeUtf8At s i k
  | .fmin, [a,b] => floatExtreme true a b k
  | .fmax, [a,b] => floatExtreme false a b k
  | .runtime (.scalarFp fp), xs => scalarFp fp xs k
  | .floatAbs single, [a] => widePrim .bitAnd a (.scalar (magnitudeMask single)) k
  | .neg32, [a] => widePrim .bitXor a (.scalar 0x80000000) k
  | .floatTest single cmp, [a] =>
    let inf := AnfAtom.scalar (if single then 0x7f800000 else 0x7ff0000000000000)
    widePrim .bitAnd a (.scalar (magnitudeMask single)) fun m =>
      if cmp == .le then bindRhs (.prim .lt inf m) k else bindRhs (.prim cmp m inf) k
  | .wordToSingle, [a] =>
    -- A UInt64 midpoint must stay exact through binary64. For values
    -- >= 2^53 jam the low twelve bits into bit 12 before conversion.
    widePrim .lt a (.scalar 0x20000000000000) fun small =>
    widePrim .sub64 small (.scalar 1) fun mask =>
    widePrim .bitAnd mask (.scalar 4095) fun discarded =>
    widePrim .bitAnd discarded a fun low =>
    widePrim .sub64 a low fun top =>
    widePrim .lt (.scalar 0) low fun sticky =>
    widePrim .shl sticky (.scalar 12) fun jam =>
    widePrim .bitOr top jam fun odd =>
    widePrim (.fp .fromUInt) odd (.scalar 0) fun f => scalarFp .demote [f] k
  | .floatToSmall single bits, [a] =>
    let convert := fun v => floatToUInt64 v fun w =>
      if bits == 64 then k w else
      let limit := AnfAtom.scalar ((1 <<< bits.toUInt64) - 1)
      widePrim .lt limit w fun over =>
      widePrim .sub64 over (.scalar 1) fun mask =>
      widePrim .bitXor w limit fun diff =>
      widePrim .bitAnd diff mask fun keep => widePrim .bitXor keep limit k
    if single then scalarFp .promote [a] convert else convert a
  | .fp op, [a] => widePrim (.fp op) a (.scalar 0) k
  | .fp op, [a,b] =>
    if op.isComparison then bindRhs (.prim (.fp op) a b) k
    else widePrim (.fp op) a b k
  | .floatOfNat, [a] => do
    if let .scalar _ := a then return ← widePrim (.fp .fromUInt) a (.scalar 0) k
    if let .var v := a then
      if wideName (← get) v then return ← widePrim (.fp .fromUInt) a (.scalar 0) k
    modify fun s => { s with needsRuntime := true }
    let x ← freshVar
    markWide x
    return .letVal x (.runtimeCall (.numeric .toFloat) [a]) (← k (.var x))
  | .f32Bits, [a] =>
    -- Lean canonicalizes NaNs at its bit conversion boundary.
    widePrim .bitAnd a (.scalar 0x7fffffff) fun mag =>
    bindRhs (.prim .lt (.scalar 0x7f800000) mag) fun nan =>
    joinBranches true k fun next => do
      return .ifScalar nan (← next (.scalar 0x7fc00000)) (← widePrim .mask32 a (.scalar 0) next)
  | .prevChar, [s,p] => prevUtf8 s p k
  | .floatToF32, [a] => narrowFloat a k
  | .f32ToFloat, [a] => widenFloat a k
  | .floatToUInt, [a] => floatToUInt64 a k
  | .runtime (.bytes .copy), [src,s,dst,d,n] =>
    bindRhs (.runtimeCall (.bytes .copy) [dst,src,s,d,n]) k
  | .runtime (.bytes .charOfNat), [.scalar n] =>
    -- Keep literal character fields visible to closed-object lowering.
    k (.scalar (Char.ofNat n.toNat).toNat.toUInt64)
  | .runtime (.bytes .append), [a,b] => bindRule (Assurance.appendRule a b) k
  | .runtime op, xs => bindRhs (.runtimeCall op xs) k
  | .num op, xs => number op xs k
  | .natLog2, [x] => scanNat false x k
  | .natTrailingZeros, [x] => scanNat true x k
  | .natAdd, xs => number .add xs k
  | .u64Add, [a, b] => bindRhs (Assurance.Rules.wordAdd a b).rhs k
  | .natSub, xs => number .sub xs k
  | .fromUTF8, [a] =>
    bindRhs (.runtimeCall (.bytes .valid) [a]) fun ok => do
      let yes ← bindRhs (.ctorBox 1 [a]) k
      return .ifScalar ok yes (← k (.scalar 0))
  | .narrow bits op, [a,b] => unsignedOp bits op a b k
  | .u64Sub, [a, b] => bindRhs (Assurance.Rules.wordSub a b).rhs k
  | .intNegSucc, xs => number .negSucc xs k
  | .wordNot, [a] => widePrim .bitXor a (.scalar 0xffffffffffffffff) k
  | .intAbs, xs => number .abs xs k
  | .wordNeg, [a] => widePrim .sub64 (.scalar 0) a k
  | .narrowNeg bits, [a] => unsignedOp bits .sub64 (.scalar 0) a k
  | .narrowNot bits, [a] => widePrim .bitXor a (.scalar ((1 <<< bits) - 1)) k
  | .intTDiv, xs => number .tdiv xs k
  | .intTMod, xs => number .tmod xs k
  | .intEDiv, xs => number .ediv xs k
  | .intEMod, xs => number .emod xs k
  | .intLt, xs => number .ilt xs k
  | .intLe, xs => number .ile xs k
  | .toNat, [a] =>
    if let .var v := a then
      if wideName (← get) v then return ← bindRhs (.prim .bitOr a (.scalar 0)) k
    k a
  | .natMul, xs => number .mul xs k
  | .u64Mul, [a, b] => bindRhs (Assurance.Rules.wordMul a b).rhs k
  | .natDiv, xs => number .div xs k
  | .u64Div, [a, b] => bindRhs (Assurance.Rules.wordDiv a b).rhs k
  | .natMod, xs => number .mod xs k
  | .u64Mod, [a, b] => bindRhs (Assurance.Rules.wordMod a b).rhs k
  | .natBeq, xs => number .eq xs k
  | .u64Beq, [a, b] => bindRhs (Assurance.Rules.wordBeq a b).rhs k
  | .natBle, xs => number .le xs k
  | .u64Ule, [a, b] => bindRhs (Assurance.Rules.wordDecLe a b).rhs k
  | .natBlt, xs => number .lt xs k
  | .u64Ult, [a, b] => bindRhs (Assurance.Rules.wordDecLt a b).rhs k
  | .u8OfNat, [a] | .u16OfNat, [a] | .u32OfNat, [a] =>
    let bits := match prim with | .u8OfNat => 8 | .u16OfNat => 16 | _ => 32
    if let .scalar n := a then return ← k (.scalar (n &&& ((2^bits - 1 : Nat).toUInt64)))
    let mask := if bits == 8 then AnfPrimOp.mask8 else if bits == 16 then .mask16 else .mask32
    lowWord a fun x => widePrim mask x (.scalar 0) k
  | .u64OfNat, [a] => lowWord a fun x => widePrim .add x (.scalar 0) k
  | .floatBits, [a] =>
    -- Both Float bit conversions identify every NaN with the positive
    -- quiet NaN. Clearing the sign gives a magnitude strictly above
    -- infinity exactly for NaNs. Select with a mask to retain one copy
    -- of the continuation even when several conversions are nested.
    let qnan : UInt64 := 0x7ff8000000000000
    let inf : UInt64 := 0x7ff0000000000000
    let magnitude : UInt64 := 0x7fffffffffffffff
    if let .scalar x := a then
      return ← widePrim .add (.scalar (if (x &&& magnitude) > inf then qnan else x)) (.scalar 0) k
    widePrim .bitAnd a (.scalar magnitude) fun abs =>
    widePrim .lt (.scalar inf) abs fun nan =>
    widePrim .sub64 (.scalar 0) nan fun mask =>
    widePrim .bitXor a (.scalar qnan) fun delta =>
    widePrim .bitAnd delta mask fun chosen =>
    widePrim .bitXor a chosen k
  | .u64And, [a, b]                   => bindRhs (Assurance.Rules.wordLand a b).rhs k
  | .u64Or,  [a, b]                   => bindRhs (Assurance.Rules.wordLor a b).rhs k
  | .u64Xor, [a, b]                   => bindRhs (Assurance.Rules.wordXor a b).rhs k
  | .u64Shl, [a, b]                   => bindRhs (Assurance.Rules.wordShiftLeft a b).rhs k
  | .u64Shr, [a, b]                   => bindRhs (Assurance.Rules.wordShiftRight a b).rhs k
  | .u32Add, [a,b] => unsignedOp 32 .add a b k
  | .u32Sub, [a,b] => unsignedOp 32 .sub64 a b k
  | .u32Mul, [a,b] => unsignedOp 32 .mul a b k
  | .u32Div, [a,b] => unsignedOp 32 .div a b k
  | .u32Mod, [a,b] => unsignedOp 32 .mod a b k
  | .u32And, [a,b] => unsignedOp 32 .bitAnd a b k
  | .u32Or, [a,b] => unsignedOp 32 .bitOr a b k
  | .u32Xor, [a,b] => unsignedOp 32 .bitXor a b k
  | .u32Shl, [a,b] => unsignedOp 32 .shl a b k
  | .u32Shr, [a,b] => unsignedOp 32 .lshr a b k
  | .listToArray, [xs] =>
    bindRhs (.mkArray []) fun a => arrayLoop .listToArrayAux [xs,a] k
  | .listToArrayAux, [xs,a] => arrayLoop prim [xs,a] k
  | .arrayToList, [a] =>
    atomToVar a fun v => bindRhs (.arrayLen v) fun n => arrayLoop prim [.var v,n,.scalar 0] k
  | .arrayReserve, [cap] => bindRhs (.arrayReserve cap) k
  | .arrayReplicate, [n,v] => bindRhs (.arrayReplicate n v) k
  | .arraySwap, [arr,i,j] => atomToVar arr fun av => bindRhs (.arraySwapCow av i j) k
  | .byteArrayEmpty, [] => bindRhs (.runtimeCall (.bytes .reserve) [.scalar 0]) k
  | .arrayEmpty, [] =>
    bindRhs (.mkArray []) k
  | .arrayUSize, [arr] =>
    atomToVar arr fun av => bindRhs (.arrayLen av) fun x => do
      if let .var v := x then markWide v
      k x
  | .arraySize, [arr] | .byteArraySize, [arr] =>
    atomToVar arr fun av => bindRule (Assurance.sizeRule av) k
  | .arrayPush, [arr, v] =>
    atomToVar arr fun av => bindRule (Assurance.pushRule av v) k
  | .arrayGet, [arr, idx] =>
    atomToVar arr fun av => bindRule (Assurance.getRule av idx none) k
  | .arraySet, [arr, idx, v] =>
    atomToVar arr fun av => bindRule (Assurance.setRule av idx v) k
  | _, _ => k (.scalar 0)

/-- Follow closed, non-extern definitions only. In particular the default
    need not be the first constructor of its inductive. -/
private def unfoldDefault (env : CompileEnv) : Nat → KExpr → KExpr
  | k+1, e@(.const n _) =>
    match env.findDecl? n with
    | some (.defn _ _ _ v none) => unfoldDefault env k v
    | _ => e
  | _, e => e

def arrayDefault? (env : CompileEnv) (elem inst : KExpr) : Option UInt64 := do
  guard (!(storageRep env elem).wide)
  let (.const ctorName _, [ty, value]) := (unfoldDefault env 4 inst).getAppFnArgs | none
  guard (ctorName == .mkStr2 "Inhabited" "mk" && ty == elem)
  let v := unfoldDefault env 4 value
  if let .lit (.natVal n) := v then
    guard (extractHeadConst? elem == some (.mkSimple "Nat") && n < 2^62)
    return n.toUInt64
  let (.const name _, args) := v.getAppFnArgs | none
  let cv ← env.findCtor? name
  guard (cv.numFields == 0 && args.length == cv.numParams &&
    extractHeadConst? elem == some cv.induct)
  return cv.cidx.toUInt64

/-- Emit coercions only at representation boundaries. Identity keeps
the original atom, including its sharing and ownership information. -/
private def coerce (op : Coercion) (a : AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  match op with
  | .identity => k a
  | .tagWord =>
    -- A literal already materializes according to the destination ABI.
    if let .scalar _ := a then k a else bindRhs (.prim .bitOr a (.scalar 0)) k
  | .untagWord => widePrim .bitOr a (.scalar 0) k
  | .boxWord =>
    let dst ← freshVar
    modify fun s => recordSlot s dst (.scannedPtr 1)
    return .letVal dst (boxRhs a) (← k (.var dst))
  | .unboxWord =>
    atomToVar a fun obj => do
      let dst ← freshVar
      modify fun s => recordSlot s dst (.rawWord 64) true
      return .letVal dst (unboxRhs obj) (← k (.var dst))

/-- A polymorphic worker retains its ABI slot when an actual type is
    a proposition. Use the instantiated domain to erase its witness
    (including operational lcProof), leaving untyped arguments live. -/
private def eraseProofActuals (env : CompileEnv) : List Slot → List KExpr → List KExpr
  | s :: ss, a :: as =>
    (if (s.value matches .erased) && isPropProofType env s.ty then .sort .zero else a) ::
      eraseProofActuals env ss as
  | _, as => as

private def storeArgs : List Slot → List AnfAtom → (List AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | s :: ss, a :: rest, k =>
    coerce s.store a fun x => storeArgs ss rest fun xs => k (x :: xs)
  | _, xs, k => k xs

private def loadFields : List Slot → List AnfVar → (List Binding → EraseM AnfExp) → EraseM AnfExp
  | s :: ss, v :: vs, k =>
    coerce s.load (.var v) fun a =>
      atomToVar a fun x => loadFields ss vs fun xs => k (⟨x,s.ty,s.value⟩ :: xs)
  | [], [], k => k []
  | _, _, _ => throw (.illFormedRecursor .anonymous)

private def typeOf? (env : CompileEnv) (locals : List LocalBind) (fvars : List (KName × Binding)) :=
  inferType? env fvars fun i =>
    match locals[i]? with
    | some (.runtime x) => some x.ty
    | _ => none

private def bindingsFor (env : CompileEnv) (locals : List LocalBind) (fvars : List (KName × Binding))
    (vs : List AnfVar) (es : List KExpr) : List Binding :=
  (vs.zip es).map fun (v,e) => bindVar env v ((typeOf? env locals fvars e).getD (.bvar 0))

private def signatureFor (params : List Binding) (result : RepTy) : FieldLayout :=
  { slots := params.map fun x => (x.var,slotRep x.rep,false)
    result := slotRep result }

private def signature (env : CompileEnv) (ty : KExpr) (ps : List AnfVar) : FieldLayout :=
  let ts := filterCompArgs (paramErasureMask env ty) (binderTypes ty)
  signatureFor ((ps.zip ts).map fun (v,t) => bindVar env v t)
    (if ts.length == ps.length then storageRep env (stripForalls ty) else .anyBoxed)

private def isToken (ty : KExpr) : Bool :=
  match ty.getAppFnArgs.1 with
  | .const n _ => n == .mkStr2 "IO" "RealWorld" || n.toString == "ST.Internal.Void"
  | _ => false

/-- The closure protocol omits these binders in world mode. Every
    other binder consumes one argument, even if its value erases. -/
private def omitClosureArg (world : Bool) (dom : KExpr) : Bool :=
  world && (isToken dom || isTypeOrMotiveFormer dom)

private inductive ForwardSlot where
  | pass (value : RepTy) -- present in both calling conventions
  | discard   -- the closure still accepts the proof slot
  | zero      -- a generic worker slot instantiated to a type or token

/-- Compare the named worker's mask against the closure protocol after
    instantiating the supplied arguments. A type or token omitted by
    both sides contributes no slot. -/
private def forwardingMask (env : CompileEnv) (world : Bool) :
    List Bool → KExpr → Option (List ForwardSlot × RepTy)
  | [], ty => some ([], storageRep env ty)
  | erased :: rest, ty => do
    let .forallE _ dom cod := typeHead env 12 ty | none
    let (tail,out) ← forwardingMask env world rest cod
    if omitClosureArg world dom then
      return ((if erased then tail else .zero :: tail),out)
    return ((if erased then .discard else .pass (storageRep env dom)) :: tail,out)

/-- Compare the unfilled slots against the target's direct parameter
    layout. Captures have already been coerced by storeArgs. -/
private def needsForwarding (layout : FieldLayout) :
    List (AnfVar × BorrowMode) → List ForwardSlot → Bool
  | _, [] => false
  | (x,_) :: xs, .pass rep :: rest =>
      (rep.wide && !(layout.rep x).wide) || needsForwarding layout xs rest
  | _, _ => true

/-- Retain the ordinary PAP unless a closure position differs from its
    worker's direct ABI. In particular a dependent recursor motive
    can return a function of (value, proof, index) while its worker
    takes just (value, index). Capture the already evaluated operands
    exactly once. The target can be a recursive placeholder, so depend
    only on its declared parameter and result layouts, never its body. -/
private def closureAdapter? (entry : CompiledFnEntry) (remaining : List Bool)
    (ty : KExpr) (captured : List AnfAtom) (k : AnfAtom → EraseM AnfExp) :
    EraseM (Option AnfExp) := do
  let st ← get
  let some (mask,out) := forwardingMask st.env st.world remaining ty |
    -- A worker without an exposed telescope (e.g. a synthesized
    -- recursor) may already be in the ordinary physical calling convention.
    if remaining.contains true then
      throw (.invalidDirective entry.constName "cannot reconstruct partial application telescope")
    else return none
  let some target := st.outFuncs[entry.anfIdx]? | throw (.unknownConstant entry.constName)
  let adaptOut := out.wide && !target.signature.result.wide
  unless adaptOut || needsForwarding target.signature (target.params.drop captured.length) mask do
    return none
  let arity := captured.length + mask.countP (fun e => !(e matches .zero))
  if arity > 255 then throw (.rawLayoutOverflow arity)
  unless target.params.length == entry.compArity && target.signature.returns.isNone &&
      captured.length + mask.countP (fun e => !(e matches .discard)) == entry.compArity do
    throw (.invalidDirective entry.constName "inconsistent partial application layout")
  -- Instantiating a generic slot to a type can eliminate the last
  -- argument. A saturated PAP has no future caller to trigger execution.
  if arity == captured.length then
    let args := captured ++ List.replicate mask.length (.scalar 0)
    return some (← bindRhs (.directCall entry.anfIdx args) fun r =>
      coerce (if adaptOut then coerceRep .anyBoxed out else .identity) r k)
  if st.outFuncs.size ≥ 65535 then throw (.invalidDirective entry.constName "PAP target index overflow")
  let mut params := #[]
  let mut forwarded := #[]
  -- A formerly abstract field may now be raw. The closure accepts
  -- its concrete representation, but forwards boxed values to a
  -- polymorphic target and converts the result back at the boundary.
  let mut layout : FieldLayout := {
    result := if adaptOut then slotRep out else target.signature.result }
  let mut stores : Array Slot := #[]
  for pos in List.replicate captured.length (ForwardSlot.pass .anyBoxed) ++ mask do
    match pos with
    | .zero =>
      forwarded := forwarded.push (AnfAtom.scalar 0)
      stores := stores.push default
    | .discard => params := params.push (← freshVar, BorrowMode.owned)
    | .pass rep =>
      let (x,mode) := target.params[forwarded.size]!
      let v ← freshVar
      let declared := target.signature.rep x
      let adapt := rep.wide && !declared.wide
      layout := layout.bind v (if adapt then slotRep rep else declared)
      params := params.push (v,mode)
      forwarded := forwarded.push (AnfAtom.var v)
      stores := stores.push (if adapt then ⟨.anyBoxed,.sort .zero,rep⟩ else default)
  let saved ← swapLayout layout
  let body ← storeArgs stores.toList forwarded.toList fun args => do
    if !adaptOut then return .tailCall entry.anfIdx args
    bindRhs (.directCall entry.anfIdx args) fun r =>
      coerce (coerceRep .anyBoxed out) r fun x => pure (.ret x)
  let signature ← swapLayout saved
  let sid ← freshSynthId
  let adapter : AnfFunDecl := {
    name := s!"_lam_{sid}", origin := ← reserveLift "closureABI"
    params := params.toList, signature, nextFreshId := (← get).nextVar, body }
  modify fun s => {s with outFuncs := s.outFuncs.push adapter}
  return some (← bindRhs (.mkPap st.outFuncs.size arity captured) k)

/-- Mirror the lambda case of lowerExprCps. World lowering omits type
    and token binders. Other erased binders still occupy a closure slot,
    but visiting their actuals can demand declarations pruned as proofs.
    Instantiate the next domain with the original argument in either case. -/
private def closureActuals (env : CompileEnv) (world : Bool) : KExpr → List KExpr → List KExpr
  | t, a::args =>
    match typeHead env 12 t with
    | .forallE _ dom cod =>
      let rest := closureActuals env world (substBVar0 0 a cod) args
      if omitClosureArg world dom then rest
      else if isErasedParamType env dom then .sort .zero :: rest
      else a :: rest
    | _ => a :: args
  | _, [] => []

/-- The dispatcher adapts raw arguments with papWord and consumes raw
    results with takeWord. Infer the result from the full telescope,
    even when some arguments have no runtime representation. -/
private def applyClosure
    (lower : List KExpr → (List AnfAtom → EraseM AnfExp) → EraseM AnfExp)
    (fn : AnfAtom) (ty : Option KExpr) (args : List KExpr)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let env := (← get).env
  let world := (← get).world
  let actuals := (ty.map fun t => closureActuals env world t args).getD args
  if actuals.isEmpty then return ← k fn
  lower actuals fun xs => do
    let some t := ty | bindRhs (.applyN fn xs) k
    -- Erasing a type argument can expose a word passed to a generic
    -- closure. Its declared slot still expects a box, even when the
    -- optimizer turns this application into a direct call.
    let (slots, result) := callSlots env t t args
    let runtime := if world then
        slots.filter fun s => !isToken s.ty && !isTypeOrMotiveFormer s.ty
      else slots
    -- A concrete callback can still target a polymorphic worker, e.g.
    -- Array.push at UInt16. Pass narrow words as tagged immediates.
    -- A typed target recovers the raw bits with takeWord, while a
    -- generic target can store the argument directly in a scanned slot.
    let runtime := runtime.map fun s =>
      match s.storage with
      | .uint _ | .f32 => {s with storage := .anyBoxed}
      | _ => s
    storeArgs runtime xs fun ys => do
      let dst ← freshVar
      if result.storage.wide then modify fun s => recordSlot s dst (slotRep result.storage)
      return .letVal dst (.applyN fn ys) (← coerce result.load (.var dst) k)

private def renameBindings (xs : List Binding) (vs : List AnfVar) : List Binding :=
  (xs.zip vs).map fun (x,v) => { x with var := v }

/-- Map ALL captured de Bruijn slots (including distinct indices aliased to the same `AnfVar`
    via `let y := x`) to their corresponding lifted parameter variables. -/
private def buildLiftedLocals (allCaps uniqueCaps : List (Nat × Binding))
    (capParamVars : List AnfVar) : List LocalBind :=
  let varMap := (uniqueCaps.map (·.2.var)).zip capParamVars
  let maxSlot := allCaps.foldl (fun m (idx, _) => Nat.max m (idx + 1)) 0
  (List.range maxSlot).map fun idx =>
    match allCaps.find? (fun p => p.1 == idx) with
    | some (_, origV) =>
      match varMap.lookup origV.var with
      | some cpV => .runtime {origV with var := cpV}
      | none     => .erased
    | none => .erased

/-- Select a single representation throughout the export cone. Keep the
    generic ABI for an unresolved element, and for types whose arrays
    also cross a scanned byte conversion boundary. -/
private def arrayShape (elem : KExpr) (smallWrites : Bool) : EraseM (Option FlatShape) := do
  let st ← get
  unless st.arrays.enabled do return none
  let ty := typeHead st.env 12 elem
  let (.const n _, _) := ty.getAppFnArgs | do
    modify fun s => {s with arrays := {s.arrays with generic := true}}
    return none
  if st.arrays.blocked.contains n then return none
  -- A Nat buffer is private to scalar exports. Any dynamic store or
  -- untyped conversion invalidates the whole choice, including earlier
  -- reads and constructors, via the export-cone replay in eraseRecording.
  let nat := n == .mkSimple "Nat"
  if nat && !smallWrites then
    modify fun s => {s with arrays := s.arrays.exclude n}
    return none
  let candidate := if nat then some (FlatShape.leaf false) else flatShape? st.env ty
  let some shape := candidate | do
    -- A partially instantiated product may share its head with a
    -- concrete instantiation elsewhere in this cone.
    if !closedAt 0 ty && (structureCtor? st.env n).isSome then
      modify fun s => {s with arrays := s.arrays.exclude n}
    return none
  unless st.arrays.used.contains n do
    modify fun s => {s with arrays := {s.arrays with used := n :: s.arrays.used}}
  return some shape

/-- Visit leaves in physical order. Constructor bindings are ordinary
    pure ANF, so case fusion can remove every nonescaping shell. -/
private def packFlat (read : Nat → Bool → (AnfAtom → EraseM AnfExp) → EraseM AnfExp) :
    Nat → FlatShape → Nat → (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _ => throw .fuelExhausted
  | fuel+1, shape, col, k => do
    let .node _ raw fields := shape | read col shape.wide k
    let v ← freshVar
    if raw > 255 then throw (.rawLayoutOverflow raw)
    if raw != 0 then
      modify fun s => recordSlot s v (.scannedPtr raw.toUInt8)
    let finish : Nat → List AnfAtom → EraseM AnfExp := fun _ xs => do
      return AnfExp.letVal v (.ctorBox 0 xs.reverse) (← k (.var v))
    let build := fields.foldr (fun child next i xs =>
      packFlat read fuel child i fun x => next (i + child.words) (x :: xs)) finish
    build col []

private def flatRead (stride : Nat) (arr idx : AnfAtom) (fallback : Option UInt64) :=
  packFlat fun col wide k => do
    let v ← freshVar
    if wide then markWide v
    return .letVal v (.runtimeCall (.flat stride (.read col fallback)) [arr,idx]) (← k (.var v))

/-- The inverse traversal projects through generic boxes only at the
    boundary. Projecting a known constructor forwards its original atoms. -/
private def flatFields : Nat → FlatShape → AnfAtom → (List AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _ => throw .fuelExhausted
  | fuel+1, shape, value, k => do
    let .node _ raw fields := shape | k [value]
    atomToVar value fun obj => do
      let scan := fields.length - raw
      let build := fields.zipIdx.foldr (fun (child,i) next xs => do
        let v ← freshVar
        if i >= scan then
          modify fun s => recordSlot s v (if child.wide then .rawWord 64 else .tagged63) true
        return AnfExp.letVal v (.projField obj i)
          (← flatFields fuel child (.var v) fun ys => next (xs ++ ys))) k
      build []

/-- Lists keep their generic element ABI. Generate a typed conversion
    loop so a list boundary alone does not force scanned array storage. -/
private def flatListLoop (elem : KExpr) (shape : FlatShape) (toList : Bool) (args : List AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let id := (← get).outFuncs.size
  let a ← freshVar
  let b ← freshVar
  let c ← freshVar
  -- Lists tag small words and box full-width words. The flattened
  -- array representation alone cannot distinguish those boundaries.
  let slot := scanned (← get).env elem
  let saved ← swapLayout (.scalars (if toList then [b] else []))
  let body ← if toList then do
      bindRhs (.prim .eq (.var b) (.scalar 0)) fun done => do
        let step ← bindRhs (.prim .sub (.var b) (.scalar 1)) fun i =>
          flatRead shape.words (.var a) i none 10 shape 0 fun x =>
            coerce slot.store x fun hd =>
              bindRhs (.ctorBox 1 [hd,.var c]) fun tail => pure (.tailCall id [.var a,i,tail])
        return AnfExp.ifScalar done (.ret (.var c)) step
    else do
      let tail ← freshVar
      let step ← coerce slot.load (.var c) fun x =>
        flatFields 10 shape x fun vs =>
          bindRhs (.runtimeCall (.flat shape.words .push) (.var b :: vs)) fun dst =>
            pure (.tailCall id [.var tail,dst])
      pure (AnfExp.cases a [.mk 0 true [] (.ret (.var b)), .mk 1 false [c,tail] step] none)
  let layout ← swapLayout saved
  let params := if toList then [a,b,c] else [a,b]
  let d : AnfFunDecl := {
    name := s!"_flat_list_{id}", body, signature := layout
    params := params.map (·, BorrowMode.owned), nextFreshId := (← get).nextVar + 16}
  modify fun s => {s with outFuncs := s.outFuncs.push d}
  bindRhs (.directCall id args) k

private def arrayLiteral (elem : KExpr) (vs : List AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let env := (← get).env
  let some shape ← arrayShape elem (vs.all smallNatural) |
    storeArgs (vs.map fun _ => scanned env elem) vs fun xs => bindRhs (.mkArray xs) k
  let finish := fun xs => bindRhs (.runtimeCall (.flat shape.words .literal) xs) k
  let build := vs.foldr (fun x next xs =>
    flatFields 10 shape x fun ys => next (xs ++ ys)) finish
  build []

def emitArrayBuiltin (elem : KExpr) (prim : BuiltinPrim) (xs : List AnfAtom)
    (k : AnfAtom → EraseM AnfExp) (fallback : Option UInt64 := none) : EraseM AnfExp := do
  if (prim matches .arraySize) || (prim matches .runtime _) then return ← emitBuiltinCall prim xs k
  let smallWrites := match prim, xs with
    | .arrayGet, _ | .arrayEmpty, _ | .arrayReserve, _ | .arraySwap, _ | .arrayToList, _ => true
    | .arrayReplicate, [_,x] | .arrayPush, [_,x] | .arraySet, [_,_,x] => smallNatural x
    | _, _ => false
  if let some shape ← arrayShape elem smallWrites then
    let emit := fun op args => bindRhs (.runtimeCall (.flat shape.words op) args) k
    match prim, xs with
    | .arrayGet, [a,i] => return ← flatRead shape.words a i fallback 10 shape 0 k
    | .arrayEmpty, [] => return ← emit .reserve [.scalar 0]
    | .arrayReserve, [n] => return ← emit .reserve [n]
    | .arrayReplicate, [n,x] => return ← flatFields 10 shape x fun vs => emit .replicate (n::vs)
    | .arrayPush, [a,x] => return ← flatFields 10 shape x fun vs => emit .push (a::vs)
    | .arraySet, [a,i,x] => return ← flatFields 10 shape x fun vs => emit .set (a::i::vs)
    | .arraySwap, [a,i,j] => return ← emit .swap [a,i,j]
    | .listToArray, [ls] =>
      return ← bindRhs (.runtimeCall (.flat shape.words .reserve) [.scalar 0]) fun a =>
        flatListLoop elem shape false [ls,a] k
    | .listToArrayAux, [ls,a] => return ← flatListLoop elem shape false [ls,a] k
    | .arrayToList, [a] =>
      return ← emitBuiltinCall .arraySize [a] fun n => flatListLoop elem shape true [a,n,.scalar 0] k
    | _, _ => throw .fuelExhausted
  match prim, xs with
  | .arrayGet, [a,i] =>
    let t := scanned (← get).env elem
    atomToVar a fun v => bindRule (Assurance.getRule v i fallback) fun x => coerce t.load x k
  | .arrayPush, [_,v] | .arrayReplicate, [_,v] | .arraySet, [_,_,v] =>
    coerce (scanned (← get).env elem).store v fun a => emitBuiltinCall prim (xs.dropLast ++ [a]) k true
  | _, _ => emitBuiltinCall prim xs k true

/-- Collect free computational variables `(localDeBruijnDepth, anfVar)` referenced inside `e`
    so lambda lifting captures the exact lexical environment for `mkPap`! -/
def collectCapturedLocals (depth : Nat) (locals : List LocalBind) (fvars : List (KName × Binding)) :
    KExpr → List (Nat × Binding)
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

private def dedupCaptures (xs : List (Nat × Binding)) : List (Nat × Binding) :=
  (xs.foldl (init := []) fun acc p =>
    if acc.any (fun q => q.2.var == p.2.var) then acc else p :: acc).reverse

/-- Collect free named bindings `(nm, anfVar)` from `fvars` referenced inside `e` so synthesized
    top-level procedures (`_lam_`, `_acc_fix_`, `_rec_`) capture enclosing `fvars`! -/
def collectCapturedFVars (fvars : List (KName × Binding)) : KExpr → List (KName × Binding)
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

private def dedupFVarCaptures (xs : List (KName × Binding)) : List (KName × Binding) :=
  (xs.foldl (init := []) fun acc p =>
    if acc.any (fun q => q.1 == p.1) then acc else p :: acc).reverse

mutual
def promoteSelfTailCall (selfIdx : Nat) : AnfExp → AnfExp
  | .letVal dst (.directCall callee as) (.ret (.var r)) rep =>
    if callee == selfIdx && dst == r then .tailCall selfIdx as
    else .letVal dst (.directCall callee as) (.ret (.var r)) rep
  | .letVal dst rhs rest rep => .letVal dst rhs (promoteSelfTailCall selfIdx rest) rep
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

/-- Only lift the recursor arguments at an actual occurrence. Crossing
    an unrelated binder does not need to copy the entire minor premise. -/
private def matchesPrefix (depth : Nat) (pre : List KExpr) (indices : Nat) (args : List KExpr) :=
  args.length >= pre.length + indices + 1 &&
    args.take pre.length == (if depth == 0 then pre else pre.map (liftBVar 0 depth))

private def hasSelfAt (depth : Nat) : Nat → KName → List KExpr → Nat → KExpr → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, recNm, preArgs, numIdx, e =>
    let (hd, as) := e.getAppFnArgs
    let argsHave := as.any (hasSelfAt depth fuel recNm preArgs numIdx)
    match hd with
    | .const c _ =>
      (c == recNm && matchesPrefix depth preArgs numIdx as) || argsHave
    | .lam _ _ b =>
      hasSelfAt (depth+1) fuel recNm preArgs numIdx b || argsHave
    | .letE _ _ v b =>
      hasSelfAt depth fuel recNm preArgs numIdx v ||
      hasSelfAt (depth+1) fuel recNm preArgs numIdx b || argsHave
    | .proj _ _ x =>
      hasSelfAt depth fuel recNm preArgs numIdx x || argsHave
    | _ => argsHave

def exprHasSelfRecCall := hasSelfAt 0

private def rewriteAt (depth : Nat) : Nat → KName → List KExpr → Nat → KName → List KExpr → KExpr → KExpr
  | 0, _, _, _, _, _, e => e
  | fuel + 1, recNm, preArgs, numIdx, helperNm, capExprs, e =>
    let preLen := preArgs.length
    let (hd, as) := e.getAppFnArgs
    let as' := as.map (rewriteAt depth fuel recNm preArgs numIdx helperNm capExprs)
    match hd with
    | .const c _ =>
      if c == recNm && matchesPrefix depth preArgs numIdx as' then
        let subMaj := as'[preLen + numIdx]!
        let subExtra := as'.drop (preLen + numIdx + 1)
        KExpr.mkApps (.const helperNm []) (capExprs ++ [subMaj] ++ subExtra)
      else
        KExpr.mkApps hd as'
    | .lam n t b =>
      KExpr.mkApps (.lam n t (rewriteAt (depth+1) fuel recNm preArgs numIdx helperNm capExprs b)) as'
    | .letE n t v b =>
      KExpr.mkApps (.letE n t
        (rewriteAt depth fuel recNm preArgs numIdx helperNm capExprs v)
        (rewriteAt (depth+1) fuel recNm preArgs numIdx helperNm capExprs b)) as'
    | .proj s i x =>
      KExpr.mkApps (.proj s i (rewriteAt depth fuel recNm preArgs numIdx helperNm capExprs x)) as'
    | _ => KExpr.mkApps hd as'

def rewriteRecSelfCalls := rewriteAt 0

/-- Recognize the standard instance itself. Replacing every HAdd of a
    particular type would silently ignore local instance overrides. -/
private def standardOp? (s : String) (args : List KExpr) :
    Option (BuiltinPrim × List KExpr) := do
  match s, args with
  | "Nat.cast", [.const ty _, .const inst _, a] =>
    guard (ty == .mkSimple "Int" && inst == .mkSimple "instNatCastInt")
    return (.num .intOfNat,[a])
  | "OfNat.ofNat", [_, n, inst] =>
    let (.const head _, [m]) := inst.getAppFnArgs | none
    guard (n == m)
    match head.toString with
    | "instOfNatFloat" | "Float.instOfNat" => return (.floatOfNat,[n])
    | "instOfNatNat" => return (.toNat,[n])
    | "UInt8.instOfNat" => return (.u8OfNat,[n])
    | "UInt16.instOfNat" => return (.u16OfNat,[n])
    | "UInt32.instOfNat" => return (.u32OfNat,[n])
    | "UInt64.instOfNat" | "USize.instOfNat" => return (.u64OfNat,[n])
    | "instOfNat" =>
      let .const ty _ := args[0]! | none
      guard (ty.toString == "Int")
      return (.num .intOfNat,[n])
    | _ => none
  | "instDecidableEqNat", [a,b] => return (.natBeq,[a,b])
  | "instDecidableEqBool", [a,b]
  | "instDecidableEqUInt8", [a,b] | "instDecidableEqUInt16", [a,b]
  | "instDecidableEqUInt32", [a,b] | "instDecidableEqUInt64", [a,b]
  | "instDecidableEqUSize", [a,b] => return (.u64Beq,[a,b])
  | "Neg.neg", [_,.const inst _,a] =>
    if inst == .mkSimple "instNegFloat32" then return (.neg32,[a])
    if inst == .mkSimple "instNegFloat" then return (.fp .neg,[a])
    guard (["Int.instNeg","Int.instNegInt","instNegInt"].contains inst.toString)
    return (.num .neg,[a])
  | "ToString.toString", [_,.const inst _,a] =>
    guard (inst.toString == "instToStringNat")
    return (.runtime (.bytes .reprNat),[a])
  | "HAppend.hAppend", [_,_,_,inst,a,b] =>
    let (.const cls _, [_,.const impl _]) := inst.getAppFnArgs | none
    guard (cls.toString == "instHAppendOfAppend")
    guard (["instAppendString","ByteArray.instAppend","instAppendByteArray"].contains impl.toString)
    return (.runtime (.bytes .append),[a,b])
  | "BEq.beq", [.const ty _, .app (.app (.const cls _) _)
        (.app (.app (.const middle _) _) (.app (.app (.const last _) _) (.const inst _))),a,b] =>
    guard (cls.toString == "Std.PreorderPackage.toBEq" &&
      middle.toString == "Std.LinearPreorderPackage.toPreorderPackage" &&
      last.toString == "Std.LinearOrderPackage.toLinearPreorderPackage")
    if ty.toString == "String" && inst.toString == "String.instLinearOrderPackage" then
      return (.runtime (.bytes .equal),[a,b])
    guard (["Char","Nat","UInt8","UInt16","UInt32","UInt64","USize","Int"].contains ty.toString)
    guard (inst.toString == "instLinearOrderPackage" ++ ty.toString ||
      inst.toString == ty.toString ++ ".instLinearOrderPackage")
    return (if ty.toString == "Nat" then .natBeq else if ty.toString == "Int" then .num .ieq else .u64Beq,[a,b])
  | "BEq.beq", [_, .app (.app (.const cls _) _) (.const inst _),a,b] =>
    guard (cls == .mkSimple "instBEqOfDecidableEq")
    if inst.toString == "instDecidableEqString" then return (.runtime (.bytes .equal),[a,b])
    guard (["instDecidableEqNat","instDecidableEqBool","instDecidableEqUInt8","instDecidableEqUInt16","instDecidableEqUInt32",
            "instDecidableEqUInt64"].contains inst.toString)
    return (if inst.toString.endsWith "Nat" then .natBeq else .u64Beq,[a,b])
  | "BEq.beq", [_, .const inst _,a,b] =>
    if inst == .mkSimple "instBEqFloat32" then return (.runtime (.scalarFp .eq),[a,b])
    if inst == .mkSimple "instBEqFloat" then return (.fp .eq,[a,b])
    if ["instBEqString","ByteArray.instBEq"].contains inst.toString then
      return (.runtime (.bytes .equal),[a,b])
    guard (["instBEqNat","instBEqBool","instBEqChar","instBEqUInt8","instBEqUInt16","instBEqUInt32","instBEqUInt64"].contains inst.toString)
    return (if inst.toString.endsWith "Nat" then .natBeq else .u64Beq,[a,b])
  | _, [_,_,_,inst,a,b] =>
    let (op,method) ← match s with
      | "HAdd.hAdd" => some ("Add","add")
      | "HSub.hSub" => some ("Sub","sub")
      | "HMul.hMul" => some ("Mul","mul")
      | "HDiv.hDiv" => some ("Div","div")
      | "HMod.hMod" => some ("Mod","mod")
      | "HShiftLeft.hShiftLeft" => some ("ShiftLeft","shiftLeft")
      | "HShiftRight.hShiftRight" => some ("ShiftRight","shiftRight")
      | "HAnd.hAnd" => some ("AndOp","land")
      | "HOr.hOr" => some ("OrOp","lor")
      | "HXor.hXor" => some ("XorOp","xor")
      | _ => none
    let (.const cls _, [_,.const impl _]) := inst.getAppFnArgs | none
    let clsName := match op with
      | "AndOp" => "instHAndOfAndOp"
      | "OrOp" => "instHOrOfOrOp"
      | "XorOp" => "instHXorOfXorOp"
      | "ShiftLeft" | "ShiftRight" => "instH" ++ op ++ "Of" ++ op
      | _ => "instH" ++ op
    guard (cls.toString == clsName)
    let some ty := ["Nat","UInt8","UInt16","UInt32","UInt64","USize","Int","Float","Float32"].find? (fun ty =>
      impl.toString == "inst" ++ op ++ ty || impl.toString == ty ++ ".inst" ++ op) | none
    let fn := if ty == "Int" && (op == "Div" || op == "Mod") then "e" ++ method else method
    return (← lookupBuiltinByName? (.mkStr2 ty fn), [a,b])
  | _,_ => none

/-- Keep the element argument of an array worker in its specialization
    key, including through the indexed Vector wrapper used by sorting.
    A recursive call with that same argument reuses the worker. -/
private def arrayParam (i : Nat) : KExpr → Bool
  | .app (.const (.str .anonymous owner) _) (.bvar j) =>
    i == j && (owner == "Array" || owner == "Vector" || owner == "Subarray")
  | .forallE _ dom ty => arrayParam i dom || arrayParam (i+1) ty
  | .app f a => arrayParam i f || arrayParam i a
  | _ => false

/-- A concrete method record indexed by a higher-kinded parameter can
    close a second method call after inlining. Mark that parameter in
    de Bruijn order. Ordinary motives do not request this treatment. -/
private def hasEffectActual (env : CompileEnv) (formers : List Bool) :
    List KExpr → KExpr → Bool
  | a::rest, .forallE _ dom ty =>
    let former := dom matches .forallE _ (.sort _) (.sort _)
    let (head,args) := if formers.contains true then dom.getAppFnArgs else (dom,[])
    let hit := args.any fun | .bvar i => formers[i]?.getD false | _ => false
    (hit && closedAt 0 a && (extractHeadConst? head).any fun owner =>
      (structureCtor? env owner).any (methodRecord env) && (concreteWith? true env owner a).isSome) ||
    hasEffectActual env ((former && closedAt 0 a)::formers) rest ty
  | _, _ => false

/-- The worker request has already established that the argument is closed.
    Only array element selection needs to inspect the rest of the type. -/
private def staticArgument (env methods : CompileEnv) (arrays effect : Bool) :
    WorkerRequest.Policy := fun dom tail a =>
    let dict := (extractHeadConst? dom).any fun c =>
      (concreteWith? effect methods c a).isSome && (structureCtor? env c).any fun cv =>
        (fieldTypes cv).any (fun t => !(binderTypes t).isEmpty) || (effect && methodRecord env cv)
    let elem := arrays && isTypeOrMotiveFormer dom && (flatShape? env a).isSome && arrayParam 0 (tail ())
    let former := effect && isTypeOrMotiveFormer dom && projectionBudget a 128 != 0
    former || elem || dict || match a with
      | .lam .. => !isErasedParamType env dom
      -- Substitute a full-word type into the telescope and body together.
      -- The worker key must distinguish different instantiations of the
      -- same callback, including recursive calls through erased parameters.
      | .const name _ => (isTypeOrMotiveFormer dom && ((storageRep env a).wide ||
            name == .mkSimple "IO" || name == .mkSimple "BaseIO")) ||
          (!isErasedParamType env dom && !(binderTypes dom).isEmpty &&
            ((storageRep env (stripForalls dom)).wide || (binderTypes dom).any fun t => (storageRep env t).wide)) ||
          (name == .mkSimple "instInhabitedUInt32" &&
            extractHeadConst? dom == some (.mkSimple "Inhabited"))
      | _ => false

/-- #tooth. Reject a callback closing over a local or an opened field. -/
theorem tooth_callback_capture :
    closedAt 0 (.lam .anonymous (.sort .zero) (.bvar 0)) = true ∧
    closedAt 0 (.lam .anonymous (.sort .zero) (.bvar 1)) = false ∧
    closedAt 0 (.lam .anonymous (.sort .zero) (.fvar .anonymous)) = false :=
  ⟨rfl,rfl,rfl⟩

/-! Standard Nat lists use the same first-order loop shapes as Uplift.
The frontend knows their element type before erasure and can select
checked numerical operations for the loop and its accumulator. -/
namespace Lists
open Uplift

private def nat := KExpr.const (.mkSimple "Nat") []
private def lit (n : Nat) := KExpr.lit (.natVal n)

private def number? : KExpr → Option UInt64
  | .lit (.natVal n) => if n < 2^62 then some n.toUInt64 else none
  | e => do
    let (.const n _,args) := e.getAppFnArgs | none
    let (.toNat,[.lit (.natVal k)]) ← standardOp? n.toString args | none
    guard (k < 2^62)
    return k.toUInt64

private def binary? (e : KExpr) : Option (AnfPrimOp × KExpr × KExpr) := do
  let (.const n _,args) := e.getAppFnArgs | none
  let (op,[a,b]) ← standardOp? n.toString args <|>
    (lookupBuiltinByName? n).map (·,args) | none
  let prim ← match op with
    | .natAdd => some AnfPrimOp.add
    | .natSub => some .sub
    | .natMul => some .mul
    | .natDiv => some .div
    | .natMod => some .mod
    | .natBeq => some .eq
    | .natBle => some .le
    | .natBlt => some .lt
    | _ => none
  return (prim,a,b)

/-- A pure, first-order Nat pipeline. Keep the callback expressions so
    arithmetic is lowered by the ordinary exact numeric path. -/
inductive Action where
  | map (fn : KExpr)
  | filter (fn : KExpr)
  | reverse

def backward : List Action → Bool
  | [] => false
  | .reverse :: rest => !backward rest
  | _ :: rest => backward rest

/-- Compile one element in source order. The callback result type
    includes the back edge in the emitter and the updated state in the
    fold law below. Only the selected branch evaluates the next stage. -/
def runItem {α β : Type} (apply : KExpr → α → (α → β) → β)
    (test : KExpr → α → (Unit → β) → β → β) (skip : β) (emit : α → β) :
    List Action → α → β
  | [], x => emit x
  | .reverse :: rest, x => runItem apply test skip emit rest x
  | .map f :: rest, x => apply f x (runItem apply test skip emit rest)
  | .filter f :: rest, x => test f x (fun _ => runItem apply test skip emit rest x) skip

section
variable (mapFn : KExpr → Nat → Nat) (pred : KExpr → Nat → Bool)

def materialize : List Action → List Nat → List Nat
  | [], xs => xs
  | .reverse :: rest, xs => materialize rest xs.reverse
  | .map f :: rest, xs => materialize rest (xs.map (mapFn f))
  | .filter f :: rest, xs => materialize rest (xs.filter (pred f))

private def selectItem : List Action → Nat → Option Nat
  | [], x => some x
  | .reverse :: rest, x => selectItem rest x
  | .map f :: rest, x => selectItem rest (mapFn f x)
  | .filter f :: rest, x => if pred f x then selectItem rest x else none

private theorem normalize (steps : List Action) (xs : List Nat) :
    materialize mapFn pred steps xs =
      let ys := xs.filterMap (selectItem mapFn pred steps)
      if backward steps then ys.reverse else ys := by
  induction steps generalizing xs with
  | nil => simp [materialize,backward,show selectItem mapFn pred [] = some by funext; rfl]
  | cons a rest ih =>
    cases a with
    | reverse =>
      simp only [materialize,ih,List.filterMap_reverse,backward]
      rw [show selectItem mapFn pred (.reverse :: rest) = selectItem mapFn pred rest by rfl]
      by_cases h : backward rest = true <;> simp [h]
    | map f =>
      rw [materialize,ih,List.filterMap_map]
      rfl
    | filter f =>
      rw [materialize,ih,List.filterMap_filter]
      rfl

/-- For any interpretation of the pure callbacks, eliminating all
    intermediate lists leaves the fold order and answer unchanged.
    The accumulator need not be commutative or associative. -/
theorem runItem_foldl {σ : Type} (step : σ → Nat → σ) (seed : σ) (xs : List Nat)
    (actions : List Action) (forward : backward actions = false) :
    (materialize mapFn pred actions xs).foldl step seed =
      xs.foldl (fun s x => runItem (fun f a k => k (mapFn f a))
        (fun f a yes no => if pred f a then yes () else no) s (step s) actions x) seed := by
  simp only [normalize,forward,Bool.false_eq_true,↓reduceIte,List.foldl_filterMap]
  congr 1
  funext s x
  clear forward
  induction actions generalizing x with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> simp only [selectItem,runItem]
    · exact ih _
    · rename_i f
      by_cases h : pred f x = true
      · simpa [h] using ih x
      · simp [h]
    · exact ih _
end

private def arithmetic : Nat → KExpr → Bool
  | 0, _ => false
  | fuel+1, e =>
    if e == .bvar 0 || (number? e).isSome then true else
    match binary? e with
    | some (op,a,b) => (op matches .add | .sub | .mul | .div | .mod) &&
        arithmetic fuel a && arithmetic fuel b
    | none => false

private def predicate (e : KExpr) : Bool := Id.run do
  let e := match e.getAppFnArgs with
    | (.const (.mkSimple "bne") _,args) => KExpr.mkApps (.const (.mkStr2 "BEq" "beq") []) args
    | _ => e
  let some (op,a,b) := binary? e | return false
  return (op matches .eq | .lt | .le) && arithmetic 12 a && arithmetic 12 b

private def stages : Nat → KExpr → List Action → Option (KExpr × List Action)
  | 0, _, _ => none
  | fuel+1, e, acc => do
    match e.getAppFnArgs with
    | (.const (.mkStr2 "List" "map") _,[a,b,f@(.lam _ _ body),xs]) =>
      guard (a == nat && b == nat && arithmetic 12 body)
      stages fuel xs (.map f :: acc)
    | (.const (.mkStr2 "List" "filter") _,[a,f@(.lam _ _ body),xs]) =>
      guard (a == nat && predicate body)
      stages fuel xs (.filter f :: acc)
    | (.const (.mkStr2 "List" "reverse") _,[a,xs]) =>
      guard (a == nat)
      stages fuel xs (.reverse :: acc)
    | _ => return (e,acc)

/-- Each intermediate list must be the next operation's input, used
    nowhere else. Do not move a shared binding into a callback. -/
private def feedsNext (body : KExpr) : Bool := Id.run do
  let input ← match body with
    | .letE _ _ value _ => pure value
    | e =>
      let (.const (.mkStr2 "List" "foldl") _,[_,_,_,_,xs]) := e.getAppFnArgs | return false
      pure xs
  let some (base,_) := stages 32 input [] | return false
  return base == .bvar 0

private def unary? (e : KExpr) : Option (AnfPrimOp × UInt64) := do
  if e == .bvar 0 then return (.add,0)
  let (op,.bvar 0,b) ← binary? e | none
  return (op,← number? b)

private def maps? (fn : KExpr) : Option (List Stage) := do
  let body := betaApps (liftBVar 0 1 fn) [.bvar 0]
  if let some (op,k) := unary? body then return [.map op k]
  let (op,a,b) ← binary? body
  let (prev,k) ← unary? a
  return [.map prev k,.map op (← number? b)]

private def filter? (fn : KExpr) : Option Stage := do
  let body := betaApps (liftBVar 0 1 fn) [.bvar 0]
  let (op,a,b) ← binary? body
  let c ← number? b
  if op == .eq then
    let (prev,k) ← unary? a
    return .filter prev k c
  guard (a == .bvar 0 && (op == .lt || op == .le))
  return .filter op c 1

structure Stream where
  n : KExpr
  start : KExpr
  stride : UInt64
  stages : List Stage
  inputList : Bool := false

private def producer : Nat → KExpr → List Stage → Option Stream
  | 0, _, _ => none
  | fuel+1, e, stages => do
    let existing := if stages.isEmpty then none else some (Stream.mk e (lit 0) 0 stages true)
    let (.const name _,args) := e.getAppFnArgs | existing
    match name.toString,args with
    | "List.range",[n] => return ⟨n,lit 0,1,stages,false⟩
    | "List.range'",[start,n,step] => return ⟨n,start,← number? step,stages,false⟩
    | "List.replicate",[t,n,x] =>
      guard (t == nat)
      return ⟨n,x,0,stages,false⟩
    | "List.map",[a,b,fn,xs] =>
      guard (a == nat && b == nat)
      producer fuel xs ((← maps? fn) ++ stages)
    | "List.filter",[a,fn,xs] =>
      guard (a == nat)
      producer fuel xs ((← filter? fn)::stages)
    | _,_ => existing

def stream? (nm : KName) (args : List KExpr) : Option (Stream × Sink × KExpr) := do
  match nm.toString,args with
  | "List.foldl",[a,b,g,z,xs] =>
    guard (a == nat && b == nat)
    let (op,.bvar 1,.bvar 0) ← binary? (betaApps (liftBVar 0 2 g) [.bvar 1,.bvar 0]) | none
    return (← producer 64 xs [],.fold op,z)
  | "List.sum",[t,.const add _,zero,xs] =>
    guard (t == nat && add == .mkSimple "instAddNat")
    let (.const z _,[ty,inst]) := zero.getAppFnArgs | none
    guard (z == .mkStr2 "Zero" "ofOfNat0" && ty == nat &&
      inst == .app (.const (.mkSimple "instOfNatNat") []) (lit 0))
    return (← producer 64 xs [],.fold .add,lit 0)
  | "List.length",[t,xs] =>
    guard (t == nat)
    return (← producer 64 xs [],.length,lit 0)
  | "List.all",[t,xs,fn] | "List.any",[t,xs,fn] =>
    guard (t == nat)
    let all := nm == .mkStr2 "List" "all"
    return (← producer 64 xs (← maps? fn),.fold (if all then .bitAnd else .bitOr),
      lit (if all then 1 else 0))
  | "List.map",_ | "List.filter",_ =>
    return (← producer 64 (KExpr.mkApps (.const nm []) args) [],.collect,lit 0)
  | _,_ => none

def helper (name : String) (ps : List Nat) (body : Nat → AnfExp)
    (scalarParams : List Nat := []) (scalarResult := false) : EraseM Nat := do
  let i := (← get).outFuncs.size
  let code := body i
  let decl : AnfFunDecl := {
    name := s!"_list_{name}_{i}", params := ps.map (·,.owned), body := code
    signature := .scalars scalarParams scalarResult }
  modify fun st => { st with outFuncs := st.outFuncs.push decl }
  return i

/-- Only applied to the Nat stream templates below. In particular an
    input or accumulator may be boxed even when every literal is small. -/
private def numericSteps : AnfExp → AnfExp
  | .letVal x rhs rest rep =>
    let rhs := match rhs with
      | .prim op a b =>
        let num : Option NumOp := match op with
          | .add => some .add
          | .sub => some .sub
          | .mul => some .mul
          | .div => some .div
          | .mod => some .mod
          | .lt => some .lt
          | .le => some .le
          | .eq => some .eq
          | _ => none
        match num with
        | some n => AnfRhs.runtimeCall (.numeric n) [a,b]
        | none => rhs
      | _ => rhs
    .letVal x rhs (numericSteps rest) rep
  | .ifScalar c t e => .ifScalar c (numericSteps t) (numericSteps e)
  | e => e

def stream (p : Stream) (s : Sink) : EraseM Nat := do
  let stages := p.stages.map fun stage => (0,stage)
  if p.inputList then
    helper "scan" [0,4,2] fun i =>
      listCases 0 1 3 (.ret (.var 2)) (numericSteps (Uplift.emit i s stages 7 (.var 1)))
  else
    helper "chain" [0,1,2] fun i => numericSteps (Uplift.fused i p.stride stages s)

def appendArgs? (nm : KName) (args : List KExpr) : Option (KExpr × KExpr) := do
  match nm.toString,args with
  | "List.append",[_,x,y] => return (x,y)
  | "HAppend.hAppend",[a,b,c,inst,x,y] =>
    let (.const cls _,[t,dict]) := inst.getAppFnArgs | none
    let (.const impl _,[ty]) := dict.getAppFnArgs | none
    guard (a == b && b == c && c == t && cls == .mkSimple "instHAppendOfAppend" &&
      impl == .mkStr2 "List" "instAppend")
    let (.const list _,[elt]) := t.getAppFnArgs | none
    guard (list == .mkSimple "List" && elt == ty)
    return (x,y)
  | _,_ => none

private def appended? (e : KExpr) : Option (KExpr × KExpr) := do
  let (.const name _,as) := e.getAppFnArgs | none
  appendArgs? name as

def appendChain? (x : KExpr) := appended? x

private def unfoldStep? (env : CompileEnv) (e : KExpr) : Option KExpr := do
  let (.const nm _,as) := e.getAppFnArgs | none
  let some (.defn _ _ _ body none) := env.findDecl? nm | none
  return reduceMinor 8 (betaApps body as)

/-- Inspect both actual arms of the equation compiler's Nat matcher.
    Only a direct IH projection on the predecessor is admitted. The
    symbolic indices distinguish the bound, history, accumulator and i. -/
def builder? (env : CompileEnv) (nm : KName) (args : List KExpr) :
    Option (KExpr × KExpr × Option KExpr) := do
  let (n,acc,zero,succ,ih) : KExpr × KExpr × KExpr × KExpr × KExpr ← match nm.toString,args with
    | "Nat.brecOn",[_,n,step,acc] => do
      let m ← unfoldStep? env (KExpr.mkApps (liftBVar 0 4 step) [.bvar 2,.bvar 1,.bvar 0])
      let casesExpr ← unfoldStep? env m
      let (.const c _,[_,.bvar 2,z,s,.bvar 1]) := casesExpr.getAppFnArgs | none
      guard (c == .mkStr2 "Nat" "casesOn")
      pure (n,acc,reduceMinor 8 (betaApps z [.bvar 1]),reduceMinor 8 (betaApps s [.bvar 3,.bvar 1]),
        KExpr.proj (.mkSimple "PProd") 0 (.bvar 1))
    | "Nat.rec",[_,z,s,n,acc] => do
      let z := liftBVar 0 4 z
      let s := liftBVar 0 4 s
      pure (n,acc,reduceMinor 8 (betaApps z [.bvar 0]),
        reduceMinor 8 (betaApps s [.bvar 3,.bvar 1,.bvar 0]),KExpr.bvar 1)
    | _,_ => none
  guard (zero == .bvar 0)
  let .app recFn arg := succ | none
  guard (recFn == ih)
  let (.bvar 0,chunk) ← appended? arg | none
  -- Variables above the four symbolic binders are loop-invariant captures.
  if let .bvar j := chunk then
    guard (j ≥ 4)
    return (n,acc,some (.bvar (j-4)))
  let (.const cons _,[ty,.bvar 3,tail]) := chunk.getAppFnArgs | none
  let (.const nil _,[ty']) := tail.getAppFnArgs | none
  guard (cons == .mkStr2 "List" "cons" && nil == .mkStr2 "List" "nil" && ty == nat && ty' == nat)
  return (n,acc,none)

end Lists

/-- Respect local GetElem instances, including a custom bang lookup. -/
private def standardByteRead (bang : Bool) (inst : KExpr) : Bool :=
  let direct := fun e => extractHeadConst? e == some (.mkStr2 "ByteArray" "instGetElemNatUInt8LtSize")
  if !bang then direct inst else
  match inst.getAppFnArgs with
  | (.const c _, [_,_,_,_,getElem,_]) =>
    c == .mkSimple "instGetElem?OfGetElemOfDecidable" && direct getElem
  | _ => false

/-- A syntactic list spine can initialize an array in one allocation.
    The tail must really be nil. Open tails use the dynamic conversion.
    Large array literals can have let-bound list tails. When crossing a
    let, accept only closed numeric literals with standard dictionaries.
    This preserves evaluation order for all computational elements and
    prevents moving any de Bruijn reference outside its scope. -/
private def listLiteral? (tails : List (List KExpr)) (closed : Bool) : KExpr → Option (List KExpr)
  | .bvar i => tails[i]?
  | .letE _ _ v body => do
    let xs ← listLiteral? tails true v
    listLiteral? (xs :: tails) true body
  | .app (.const n _) _ => if n == .mkStr2 "List" "nil" then some [] else none
  | .app (.app (.app (.const n _) _) x) xs => do
    guard (n == .mkStr2 "List" "cons")
    if closed && !(x matches .lit (.natVal _)) then
      let (.const name _,args) := x.getAppFnArgs | none
      guard (name == .mkStr2 "OfNat" "ofNat" && closedAt 0 x)
      let (_, [.lit (.natVal _)]) ← standardOp? name.toString args | none
    return x :: (← listLiteral? tails closed xs)
  | _ => none

private def projectionBody? : Nat → KExpr → Option (KName × Nat)
  | 0, .proj name i (.bvar 0) => some (name,i)
  | n+1, .lam _ _ b => projectionBody? n b
  | _, _ => none

/-- Bounded straight-line Float kernels can return directly into the
    caller's SIMD expression. Exclude calls, branches and heap operations.
    Incomplete recursive placeholders have no arithmetic result. -/
private def floatKernel : Nat → AnfExp → Bool
  | 0, _ => false
  | _+1, .letVal x (.prim (.fp op) _ _) (.ret (.var y)) _ => x == y && !op.isComparison
  | n+1, .letVal _ (.prim ..) rest _ => floatKernel n rest
  | _, _ => false

private def inlineKernel (layout : FieldLayout) (k : AnfAtom → EraseM AnfExp)
    (args : List (Nat × AnfAtom)) : AnfExp → EraseM AnfExp
  | .letVal v (.prim op a b) body _ => do
    let x ← freshVar
    if layout.wide.contains v then markWide x
    let subst := fun (a : AnfAtom) => match a with
      | .var y => (args.lookup y).getD a
      | .scalar _ => a
    return .letVal x (.prim op (subst a) (subst b))
      (← inlineKernel layout k ((v,.var x)::args) body)
  | .ret (.var y) => k ((args.lookup y).getD (.var y))
  | _ => throw .fuelExhausted

/-- A list producer built entirely from empty lists, singletons and
    appends of independent recursive results can build onto a suffix.
    By append associativity, go l (go r zs) = (f l ++ f r) ++ zs.
    This removes the growing prefix traversal on a left-deep tree. -/
private def suffixWorker? (self worker suffix : Nat) (table : List CompiledFnEntry)
    (body : AnfExp) : Option AnfExp := do
  let .cases scrut alts none := body | none
  let mut joined := false
  let mut arms := []
  for .mk tag scalar fields arm in alts do
    let result : AnfExp ← match arm with
      | .ret (.scalar 0) => pure (AnfExp.ret (.var suffix))
      | .letVal v (.ctorBox 1 [x,.scalar 0]) (.ret (.var r)) _ => do
        guard (v == r)
        pure (.letVal v (.ctorBox 1 [x,.var suffix]) (.ret (.var v)))
      | .letVal l (.directCall f xs) (.letVal r (.directCall g ys)
          (.letVal z (.directCall h [.var a,.var b]) (.ret (.var out)) _) _) _ => do
        guard (self == f && self == g && l == a && r == b && z == out &&
          !ys.any (atomTouchesVar l) && table.any (fun e =>
            e.anfIdx == h && e.constName == .mkStr2 "List" "append"))
        pure (.letVal r (.directCall worker (ys ++ [.var suffix]))
          (.tailCall worker (xs ++ [.var r])))
      | _ => none
    if let .letVal _ (.directCall ..) _ _ := result then joined := true
    arms := AnfAlt.mk tag scalar fields result :: arms
  guard joined
  return .cases scrut arms.reverse none

/-- The equation compiler can use an induction hypothesis both as a
    callback argument and as the history component of a below pair.
    Share only calls to this recursor on identical atoms. Fresh ANF
    names and a single let spine guarantee dominance. RC runs later. -/
private def shareIH (self : Nat) (seen : List (List AnfAtom × AnfVar)) : AnfExp → AnfExp
  | .letVal x rhs body rep =>
    if let .directCall f args := rhs then
      if f == self then
        match seen.lookup args with
        | some y => .letVal x (.atom (.var y)) (shareIH self seen body) rep
        | none => .letVal x rhs (shareIH self ((args,x)::seen) body) rep
      else .letVal x rhs (shareIH self seen body) rep
    else .letVal x rhs (shareIH self seen body) rep
  | .ifScalar a t e => .ifScalar a (shareIH self seen t) (shareIH self seen e)
  | e => e

/-- Direct values for ST and BaseIO. EST, EIO and IO carry a single
    payload under tag 0 (ok) or 1 (error). The state is never a field. -/
private def result (fallible : Bool) (a : AnfAtom) (k : AnfAtom → EraseM AnfExp) :=
  if fallible then bindRhs (World.pack false a) k else k a

/-- C strings need a sentinel even when byte capacity equals length.
The COW push consumes this edge, preserving other aliases. The port
excludes the sentinel from the byte count passed alongside the pointer. -/
private def terminateStrings : List (ForeignAbi.Kind × AnfAtom) →
    (List AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | [], k => k []
  | (kind,a)::xs, k =>
    let next := fun v => terminateStrings xs fun vs => k (v::vs)
    if kind == .string then bindRhs (.runtimeCall (.bytes .push) [a,.scalar 0]) next
    else next a

private def foreignBody (slot : Nat) (sig : ForeignAbi.Signature) (ty : KExpr)
    (params : List AnfVar) : EraseM AnfExp := do
  modify fun st => {st with needsRuntime := true}
  let rty := stripForalls ty
  let payload := if sig.io then rty.getAppFnArgs.2.headD rty else rty
  let env := (← get).env
  let invoke := fun args => do
    let v ← freshVar
    modify fun st => recordSlot st v (slotRep (storageRep env payload))
    let body ← if sig.io then
        coerce (scanned env payload).store (.var v) fun a => result true a fun x => pure (.ret x)
      else pure (AnfExp.ret (.var v))
    return AnfExp.letVal v (.runtimeCall (.process (.foreign slot)) args) body
  if params.isEmpty then return ← invoke []
  terminateStrings (sig.args.zip (params.map AnfAtom.var)) fun xs => do
    let packet ← freshVar
    modify fun st => recordSlot st packet (.scannedPtr (sig.raw.count true).toUInt8)
    return .letVal packet (.ctorBox 0 (orderFields sig.raw xs)) (← invoke [.var packet])

private def twoArms (a : AnfAtom) (left right : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  atomToVar a fun v => do
    let x ← freshVar
    let y ← freshVar
    let l ← left (.var x)
    let r ← right (.var y)
    return .cases v (World.arms x y l r) none

/-- A polymorphic monad dictionary may carry the unsaturated kernel
    methods. Match the saturated world ABI, including its one-field
    result constructors and already boxed polymorphic payloads. -/
private def worldWorker? (nm : KName) (ps : List AnfVar) : Option (EraseM AnfExp) :=
  let ret := fun a => (pure (AnfExp.ret a) : EraseM AnfExp)
  let wrap := fun err a => bindRhs (World.pack err a) ret
  let run := fun f a => bindRhs (.applyN (.var f) [a]) ret
  match nm.toString, ps with
  | "EST.bind", [x,f] => some (twoArms (.var x) (run f) (wrap true))
  | "EST.tryCatch", [x,f] => some (twoArms (.var x) (wrap false) (run f))
  | "EST.pure", [x] => some (wrap false (.var x))
  | "EST.throw", [x] => some (wrap true (.var x))
  | "ST.bind", [x,f] => some (run f (.var x))
  | "ST.pure", [x] => some (ret (.var x))
  | _, _ => none

private def headName (e : KExpr) : String :=
  match e.getAppFnArgs.1 with
  | .const n _ => n.toString
  | _ => ""

private def standardLift : Nat → KExpr → Bool
  | 0, _ => false
  | fuel+1, e =>
    match e.getAppFnArgs with
    | (.const i _, [_]) => i.toString == "instMonadLiftT"
    | (.const i _, [_,_,_,inst,rest]) =>
      i.toString == "instMonadLiftTOfMonadLift" &&
      ["instMonadLiftBaseIOEIO","IO.instMonadLiftSTRealWorldBaseIO",
       "instMonadLiftSTEST"].contains (headName inst) && standardLift fuel rest
    | _ => false

private def standardExcept (e : KExpr) : Bool :=
  let inst := if headName e == "instMonadExceptOfMonadExceptOf" then
      e.getAppFnArgs.2.getLast?.map headName
    else some (headName e)
  inst.any (fun n => ["instMonadExceptOfEIO","instMonadExceptOfEST"].contains n)

private def world? (e : KExpr) : Option Bool :=
  match headName e with
  | "IO" | "EIO" | "EST" => some true
  | "ST" | "BaseIO" => some false
  | "EStateM" => if e.getAppFnArgs.2[1]?.any isToken then some true else none
  | _ => none

private def standardMonad (m inst : KExpr) : Bool :=
  match headName m, inst.getAppFnArgs with
  | "ST", (.const i _, [w]) => i.toString == "instMonadST" && m.getAppFnArgs.2 == [w]
  | "BaseIO", (.const i _, []) => i.toString == "instMonadBaseIO"
  | "IO", (.const i _, [e]) => i.toString == "instMonadEIO" && headName e == "IO.Error"
  | "EIO", (.const i _, [e]) => i.toString == "instMonadEIO" && m.getAppFnArgs.2 == [e]
  | "EStateM", (.const i _, [e,w]) =>
    i.toString == "EStateM.instMonad" && m.getAppFnArgs.2 == [e,w] && isToken w
  | "EST", (.const i _, [e,w]) => i.toString == "instMonadEST" && m.getAppFnArgs.2 == [e,w]
  | _, _ => false

private def worldMethod? (op : World.BindOp) (m dict : KExpr) : Option Bool := do
  let fallible ← world? m
  let (.const method _, [ty,base]) := dict.getAppFnArgs | none
  guard (m == ty)
  if op == .bindCall then
    guard (method.toString == "Monad.toBind" && standardMonad m base)
  else
    guard (method.toString == (if op == .pureCall then "Applicative.toPure" else "Applicative.toSeqRight"))
    let (.const app _, [t,i]) := base.getAppFnArgs | none
    guard (app.toString == "Monad.toApplicative" && t == m && standardMonad m i)
  return fallible

private abbrev LowerExpr := List LocalBind → List (KName × Binding) → KExpr →
  (AnfAtom → EraseM AnfExp) → EraseM AnfExp

private def withAtom (lower : LowerExpr) (locals : List LocalBind) (fvars : List (KName × Binding))
    (f : KExpr) (a : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  atomToVar a fun v => do
    let n := KName.mkSimple s!"_value_{v}"
    let ty : KExpr := match f with | .lam _ t _ => t | _ => .bvar 0
    lower locals ((n,bindVar (← get).env v ty)::fvars) (betaApps f [.fvar n]) k

private def processCall (op : ProcessOp) (xs : List AnfAtom) (k : AnfAtom → EraseM AnfExp) :
    EraseM AnfExp := do
  modify fun st => { st with needsRuntime := true }
  unless (← get).process do throw .processRequired
  bindRhs (.runtimeCall (.process op) xs) k

/-- Short inputs fit in the port's checked accumulator. For longer
    strings consume one packed byte at a time through the numeric ABI. -/
private def parseDecimal (a : AnfAtom) (k : AnfAtom → EraseM AnfExp)
    (checked := false) (signed : Option Bool := none) : EraseM AnfExp := do
  unless (← get).process do throw .processRequired
  let key := match signed with | some true => 6 | some false => 5 | none => if checked then 4 else 3
  let i := ((← get).loops.lookup key).getD (← get).outFuncs.size
  if i == (← get).outFuncs.size then
    let invalid := if checked then AnfExp.ret (.scalar 0) else
      .letVal 13 (.runtimeCall (.process .parseNat) [.var 0]) (.ret (.var 13))
    let wrap := fun x => AnfExp.letVal 14 (.ctorBox 1 [x]) (.ret (.var 14))
    let finish := match signed with
      | none => wrap (.var 2)
      | some neg =>
        .letVal 15 (.runtimeCall (.numeric .intOfNat) [.var 2]) <|
          if neg then .letVal 16 (.runtimeCall (.numeric .neg) [.var 15]) (wrap (.var 16))
          else wrap (.var 15)
    let done := if checked then
        AnfExp.letVal 17 (.prim .lt (.scalar (if signed == some true then 1 else 0)) (.var 3))
          (.ifScalar (.var 17) finish invalid)
      else .ret (.var 2)
    let parse : AnfFunDecl := {
      name := s!"_parse_decimal_{key}", params := [(0,.owned),(1,.owned),(2,.owned)], nextFreshId := 18
      body := .letVal 3 (.arrayLen 0) <|
        .letVal 4 (.prim .lt (.var 3) (.scalar (if checked then 0 else 19))) <|
        .ifScalar (.var 4)
          (.letVal 5 (.runtimeCall (.process .parseNat) [.var 0]) (.ret (.var 5))) <|
        .letVal 6 (.prim .lt (.var 1) (.var 3)) <|
        .ifScalar (.var 6)
          (.letVal 7 (.runtimeCall (.bytes .get) [.var 0,.var 1]) <|
           .letVal 8 (.prim .sub64 (.var 7) (.scalar 48)) <|
           .letVal 9 (.prim .lt (.var 8) (.scalar 10)) <|
           .ifScalar (.var 9)
             (.letVal 10 (.runtimeCall (.numeric .mul) [.var 2,.scalar 10]) <|
              .letVal 11 (.runtimeCall (.numeric .add) [.var 10,.var 8]) <|
              .letVal 12 (.prim .add (.var 1) (.scalar 1)) <|
              .tailCall i [.var 0,.var 12,.var 11])
             invalid)
          done }
    modify fun st => { st with
      outFuncs := st.outFuncs.push parse
      needsRuntime := true
      loops := (key,i) :: st.loops }
  bindRhs (.directCall i [a,.scalar (if signed == some true then 1 else 0),.scalar 0]) k

private def decimalInt (a : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  -- Interpolation can format many signed fields. Share the rest of the
  -- string construction across both signs instead of cloning it per field.
  joinBranches false k fun next =>
    number .ilt [a,.scalar 0] fun neg =>
      number .abs [a] fun mag =>
        decimalNat mag fun ds => do
          let signed ← bindRhs (.runtimeCall (.literal "-".toUTF8.toList) []) fun minus =>
            processCall .append [minus,ds] next
          return .ifScalar neg signed (← next ds)

/-- Only intercept primitive dictionaries. Other instances use ordinary
    projection reduction, including user definitions and nested instances. -/
private def stringRenderer? (inst : KExpr) :
    Option (AnfAtom → (AnfAtom → EraseM AnfExp) → EraseM AnfExp) :=
  match headName inst with
  | "instToStringString" | "System.instToStringFilePath" => some fun a k => k a
  | "IO.Error.instToString" => some fun a k => joinBranches false k fun next => do
    let fallback ← bindRhs (.runtimeCall (.literal "I/O error".toUTF8.toList) []) next
    let message ← bindRhs (.runtimeCall .objectTag [a]) fun tag =>
      bindRhs (.prim .eq tag (.scalar 11)) fun missing => do
        let text ← atomToVar a fun obj => bindRhs (.projField obj 0) fun path =>
          bindRhs (.runtimeCall (.literal "no such file or directory (error code: 2)\n  file: ".toUTF8.toList) [])
            fun msg => processCall .append [msg,path] next
        return .ifScalar missing text (← next a)
    return .ifScalar a message fallback
  | "instToStringNat" => some decimalNat
  | "instToStringInt" | "Int.instToString" => some decimalInt
  | "instToStringUInt64" | "instToStringUInt32" | "instToStringUInt8" | "instToStringUInt16" =>
    some fun a k => number .fromWord [a] fun n => decimalNat n k
  | "instToStringBool" => some fun a k => joinBranches false k fun next => do
    let t ← bindRhs (.runtimeCall (.literal "true".toUTF8.toList) []) next
    let f ← bindRhs (.runtimeCall (.literal "false".toUTF8.toList) []) next
    return .ifScalar a t f
  | _ => none

private def printString (fd a : AnfAtom) (newline : Bool) (k : AnfAtom → EraseM AnfExp) :=
  if newline then
    bindRhs (.runtimeCall (.literal "\n".toUTF8.toList) []) fun nl =>
      processCall .append [a,nl] fun line => processCall .write [fd,line] k
  else processCall .write [fd,a] k

private def lowerRef (lower : LowerExpr) (locals : List LocalBind) (fvars : List (KName × Binding))
    (op : String) (args : List KExpr) (fallible : Bool) (k : AnfAtom → EraseM AnfExp)
    (valTy : KExpr := .bvar 0) (retTy : KExpr := .bvar 0) :
    EraseM AnfExp := do
  modify fun st => { st with needsRuntime := true }
  let env := (← get).env
  let valSlot := scanned env valTy
  let retSlot := scanned env retTy
  let finish := fun a => result fallible a k
  let visit := lower locals fvars
  let call := fun what xs => bindRhs (.runtimeCall (.ref what) xs)
  let invalid : EraseM AnfExp := throw (.unknownConstant (.mkSimple op))
  match op,args with
  | "mkRef",[v] => visit v fun a => coerce valSlot.store a fun a' => call .new [a'] finish
  | "get",[r] | "take",[r] =>
    visit r fun a => call (if op == "get" then .get else .take) [a] fun raw =>
      if fallible then result true raw k else coerce valSlot.load raw k
  | "modify",[r,f] | "modifyGet",[r,f] =>
    visit r fun cell => call .take [cell] fun old =>
      coerce valSlot.load old fun old' =>
        withAtom lower locals fvars f old' fun val => do
          if op == "modify" then coerce valSlot.store val fun val' => call .put [cell,val'] finish
          else atomToVar val fun pair => do
            let ret ← freshVar
            let new ← freshVar
            let rest ← call .put [cell,.var new] fun _ =>
              if fallible then result true (.var ret) k else coerce retSlot.load (.var ret) k
            return .cases pair [.mk 0 false [ret,new] rest] none
  | _,[r,v] =>
    let what ← match op with
      | "set" => pure RefOp.set
      | "put" => pure .put
      | "swap" => pure .swap
      | "ptrEq" => pure .ptrEq
      | _ => return ← invalid
    visit r fun a => visit v fun b =>
      match what with
      | .ptrEq => call .ptrEq [a,b] finish
      | .swap => coerce valSlot.store b fun b' => call .swap [a,b'] fun old =>
          if fallible then result true old k else coerce valSlot.load old k
      | _ => coerce valSlot.store b fun b' => call what [a,b'] finish
  | _,_ => invalid

/-- Expose the ordinary list and Nat range iterators before type erasure.
    This avoids materializing the iterator's proof and access dictionaries. -/
private inductive Iteration where
  | loop
  | array (xs : KExpr) (bytes : Bool)
  | chars (xs : KExpr)
  | list (xs : KExpr)
  | range (lo hi step : KExpr) (inclusive : Bool)

private def iteration? (dict xs : KExpr) : Option Iteration := do
  if headName dict == "Std.HashMap.instForInProdOfMonad" then
    -- Preserve bucket and chain order using the forward fold. The
    -- reverse fold builds a native stack frame for each bucket.
    let [a,b,eq,hash,_,_] := dict.getAppFnArgs.2 | none
    return .array (KExpr.mkApps (.const (.mkStr3 "Std" "HashMap" "toArray") []) [a,b,eq,hash,xs]) false
  if headName dict == "Lean.instForInLoopUnitOfMonad" && headName xs == "Lean.Loop.mk" then return .loop
  if headName dict == "instForInOfForIn'" then
    let inst ← dict.getAppFnArgs.2.getLast?
    if headName inst == "List.instForIn'InferInstanceMembershipOfMonad" then return .list xs
    if headName inst == "Array.instForIn'InferInstanceMembershipOfMonad" then
      let [elem,_,_] := inst.getAppFnArgs.2 | none
      return .list (KExpr.mkApps (.const (.mkStr2 "Array" "toList") []) [elem,xs])
    if headName inst == "Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad" then
      let (.const n _, [a,b,c,_]) := xs.getAppFnArgs | none
      guard (n.toString == "Std.Legacy.Range.mk")
      return .range a b c false
  let (range,step) ← if headName xs == "Std.Iter.stepSize" then do
      guard (headName dict == "Std.instForInIterOfMonadOfIteratorLoopId")
      let [_,_,_,_,it,k] := xs.getAppFnArgs.2 | none
      let [_,range] := it.getAppFnArgs.2 | none
      guard (["Std.Rcc.iter","Std.Rco.iter"].contains (headName it))
      let step := KExpr.mkApps (.const (.mkStr2 "Nat" "max") []) [k,.lit (.natVal 1)]
      pure (range,step)
    else pure (xs,KExpr.lit (.natVal 1))
  let (.const rc _, [ty,a,b]) := range.getAppFnArgs | none
  guard (headName ty == "Nat" && ["Std.Rcc.mk","Std.Rco.mk"].contains rc.toString)
  return .range a b step (rc.toString == "Std.Rcc.mk")

/-- Require the actual standard dictionaries before replacing a traversal
    by joins. A custom ForIn instance may change the traversal order. -/
private def standardIteration? (m dict xs : KExpr) (stateMonad : Option KExpr := none) :
    Option Iteration := do
  let (.const inst _, args) := dict.getAppFnArgs | none
  let standard := fun (t : KExpr) => match stateMonad with
    | some inst => t == inst
    | none => match m,t with
      | .const (.mkSimple "Id") _, .const (.mkStr2 "Id" "instMonad") _
      | .const (.mkSimple "Option") _, .const (.mkSimple "instMonadOption") _ => true
      | .app (.const (.mkSimple "Except") _) err, .app (.const (.mkStr2 "Except" "instMonad") _) e =>
        err == e
      | _, _ => false
  if inst == .mkStr2 "Lean" "instForInLoopUnitOfMonad" then
    let [ty,d] := args | none
    guard (ty == m && standard d && headName xs == "Lean.Loop.mk")
    return .loop
  -- Match the standard String instance before projection reduction.
  -- Neither the collection type nor the method name alone fixes the order.
  if inst == .mkStr2 "String" "instForInCharOfMonad" then
    let [ty,d] := args | none
    guard (ty == m && standard d)
    return .chars xs
  if inst == .mkStr2 "ByteArray" "instForInUInt8OfMonad" then
    let [ty,d] := args | none
    guard (ty == m && standard d)
    return .array xs true
  guard (inst == .mkSimple "instForInOfForIn'")
  let [ty,_,_,_,inner] := args | none
  if let (.const n _, [a,b,d]) := inner.getAppFnArgs then
    guard (ty == m && standard d)
    -- List quantifies the monad before the element, Array after it.
    if n == .mkStr2 "Array" "instForIn'InferInstanceMembershipOfMonad" && b == m then
      return .array xs false
    if n == .mkStr2 "List" "instForIn'InferInstanceMembershipOfMonad" && a == m then
      return .list xs
  let (.const n _, [monad,d]) := inner.getAppFnArgs | none
  guard (ty == m && monad == m && standard d &&
    n == .str (.mkStr3 "Std" "Legacy" "Range") "instForIn'NatInferInstanceMembershipOfMonad")
  iteration? dict xs

/-- Look through the standard iterator dictionary to its monad argument.
    Type aliases can hide StateT, but custom implementations of either
    layer must still go through the ordinary method call. -/
private def stateIteration? (env : CompileEnv) (m dict xs : KExpr) :
    Option (Iteration × KExpr × Bool) := do
  let owner ← if headName dict == "instForInOfForIn'" then dict.getAppFnArgs.2.getLast?
    else some dict
  let monad ← owner.getAppFnArgs.2.getLast?
  let (.const inst _, [ty, .const base _, .const impl _]) := monad.getAppFnArgs | none
  guard (inst == .mkStr2 "StateT" "instMonad" && !isErasedParamType env ty)
  let optional := base == .mkSimple "Option" && impl == .mkSimple "instMonadOption"
  guard (optional || (base == .mkSimple "Id" && impl == .mkStr2 "Id" "instMonad"))
  return (← standardIteration? m dict xs (some monad),ty,optional)

/-- Generic products have two scanned fields. Other fixed-size records
    use exactly the same physical order as typed array rows. -/
private inductive LoopShape where
  | leaf (slot : Slot)
  | pair (left right : LoopShape)
  | record (shape : FlatShape)

private def loopShape (env : CompileEnv) (records : Bool) : Nat → KExpr → LoopShape
  | 0, ty => .leaf (scanned env ty)
  | n+1, ty => Id.run do
    if let (.const name _, [l,r]) := (typeHead env 12 ty).getAppFnArgs then
      if name == .mkSimple "MProd" || name == .mkSimple "Prod" then
        return .pair (loopShape env records n l) (loopShape env records n r)
      if name == .mkSimple "Sigma" then
        if let .lam _ _ t := r then
          if closedAt 0 t then return .pair (loopShape env records n l) (loopShape env records n t)
    if records then
      if let some shape@(.node ..) := flatShape? env ty then return .record shape
    return .leaf (scanned env ty)

private def LoopShape.leaves : LoopShape → List Bool
  | .leaf s => [s.value.wide]
  | .pair l r => l.leaves ++ r.leaves
  | .record shape => shape.lanes

private def loopParams (wide : List Bool) : EraseM (List AnfVar) :=
  wide.mapM fun w => do
    let v ← freshVar
    if w then markWide v
    return v

/-- Reconstitute the value only for consumers that actually observe a
    product. The local reduction below cancels matching reads, including
    unboxing reads, before ownership inference sees the constructor. -/
private def packState : LoopShape → Bool → List AnfVar →
    (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | .leaf s, boxed, [v], k =>
    if boxed then coerce s.store (.var v) k else k (.var v)
  | .record shape, _, vs, k =>
    packFlat (fun i _ next => do
      let some v := vs[i]? | throw (.illFormedRecursor .anonymous)
      next (.var v)) 10 shape 0 k
  | .pair l r, _, vs, k =>
    let n := l.leaves.length
    packState l true (vs.take n) fun a =>
      packState r true (vs.drop n) fun b => bindRhs (.ctorBox 0 [a,b]) k
  | _, _, _, _ => throw (.illFormedRecursor .anonymous)

private def unpackState : LoopShape → Bool → AnfAtom →
    (List AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | .leaf s, boxed, a, k =>
    if boxed then coerce s.load a fun v => k [v] else k [a]
  | .record shape, _, a, k => flatFields 10 shape a k
  | .pair l r, _, a, k => atomToVar a fun v => do
    let x ← freshVar
    let y ← freshVar
    let arm ← unpackState l true (.var x) fun xs =>
      unpackState r true (.var y) fun ys => k (xs ++ ys)
    return .cases v [.mk 0 false [x,y] arm] none

/-- Only fresh frontend binders occur here. Facts flow down the lexical
    tree, never from a jump into its target. Keep any constructor still
    referenced by a whole-value use, and never discard an effectful RHS. -/
private def reduceLoop (edge : Option (Nat × (AnfAtom → EraseM AnfExp))) :
    Nat → List (Nat × AnfRhs) → AnfExp → EraseM AnfExp
  | 0, _, _ => throw .fuelExhausted
  | fuel+1, fs, e => do
    let go := reduceLoop edge fuel
    match e with
    | .jmp j [a] =>
      if let some (target, k) := edge then
        if j == target then return ← reduceLoop none fuel fs (← k a)
      return e
    | .letVal x rhs body rep =>
      let r := match rhs with
        | .projField p i => Id.run do
          let some (.ctorBox _ fields) := fs.lookup p | return rhs
          return (fields[i]?.map AnfRhs.atom).getD rhs
        | _ => rhs
      let known := match r with
        | .ctorBox .. => some r
        | .atom (.var y) => fs.lookup y
        | _ => none
      let rest ← go (match known with | some v => (x,v)::fs | none => fs) body
      match r with
      | .ctorBox .. | .atom .. =>
        if !expMentionsVar x rest then return rest
      | _ => pure ()
      return .letVal x r rest rep
    | .cases v alts d =>
      if let some (.ctorBox tag vs) := fs.lookup v then
        if let some (ps, arm) := UnboxContify.selectArm tag vs.length alts then
          let layout := (← get).layout
          return ← go fs (Sinter.Core.Pass.copies layout ps vs arm)
      let arms ← alts.mapM fun (.mk t sc ps b) => do
        return AnfAlt.mk t sc ps (← go fs b)
      return .cases v arms (← d.mapM (go fs))
    | .ifScalar c t f => return .ifScalar c (← go fs t) (← go fs f)
    | .jp j ps jb b => return .jp j ps (← go fs jb) (← go fs b)
    | _ => return e

/-- Use exact comparisons in the preheader. Canonical Nats below 2^60
    are necessarily immediate. Even the last inclusive increment stays
    below 2^61. A boxed input always takes the exact arithmetic path. -/
private def smallRange : List AnfAtom → AnfAtom → (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | [], acc, k => k acc
  | .scalar x :: xs, acc, k =>
    if x < 2^60 then smallRange xs acc k else k (.scalar 0)
  | a :: xs, acc, k =>
    bindRhs (.runtimeCall (.numeric .lt) [a,.scalar (2^60)]) fun c =>
      if acc == .scalar 1 then smallRange xs c k
      else bindRhs (.prim .bitAnd acc c) fun both => smallRange xs both k

private def boundVar? (locals : List LocalBind) (fvars : List (KName × Binding)) :
    KExpr → Option AnfVar
  | .bvar i => do
    let .runtime x ← locals[i]? | none
    return x.var
  | .fvar x => (lookupFVarBind fvars x).map (·.var)
  | _ => none

private def lowerTailEdge (visit : KExpr → (AnfAtom → EraseM AnfExp) → EraseM AnfExp)
    (jump : List KExpr → EraseM AnfExp) (finish : AnfAtom → EraseM AnfExp) :
    NatTail.Edge → EraseM AnfExp
  | .next xs => jump xs
  | .done e => visit e finish
  | .branch test yes no => visit test fun c => do
    let a ← lowerTailEdge visit jump finish yes
    let b ← lowerTailEdge visit jump finish no
    return .ifScalar c a b

/-- A saturated tail use of a function-valued IH is a descending loop.
    Build no intermediate functions. Use the same product convention on
    the initial edge, every recursive call and the zero minor. -/
private def lowerNatTail (lower : LowerExpr) (locals : List LocalBind)
    (fvars : List (KName × Binding)) (plan : NatTail.Plan) (major : KExpr)
    (extra : List KExpr) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let env := (← get).env
  let shapes := plan.types.map (loopShape env true 12)
  let shapes := if (shapes.flatMap LoopShape.leaves).length ≤ 12 then shapes
    else plan.types.map fun t => LoopShape.leaf (scanned env t)
  let loop ← freshSynthId
  let count ← freshVar
  let pred ← freshVar
  let test ← freshVar
  let groups ← shapes.mapM fun shape => loopParams shape.leaves
  let params := groups.flatten
  let jump := fun ctx i (args : List KExpr) =>
    let build := (shapes.zip args).foldr (fun (shape,e) next vs =>
      lower ctx fvars e fun a => unpackState shape false a fun xs => next (vs ++ xs))
      (fun vs => pure (AnfExp.jmp loop (i :: vs)))
    build []
  let enter := ((shapes.zip groups).zip plan.types).foldr (fun ((shape,vs),ty) next binds =>
    packState shape false vs fun a => atomToVar a fun v =>
      next (LocalBind.runtime (bindVar env v ty) :: binds)) fun binds => do
        let index := bindVar env pred (.const (.mkSimple "Nat") [])
        let ctx := binds ++ .erased :: .runtime index :: locals
        let step ← lowerTailEdge (lower ctx fvars) (jump ctx (.var pred)) k plan.step
        let zero ← lower (binds ++ locals) fvars plan.zero k
        return (Assurance.natRule (.var count) test pred step zero).code
  let body ← enter []
  let entry ← lower locals fvars major fun n => jump locals n extra
  let out := AnfExp.jp loop (count :: params) body entry
  if params.length == extra.length then return out
  reduceLoop none 4096 [] out

/-- Rejected items jump back with the unmodified accumulator. Each map
    binds its result once, even if the next callback uses it twice. -/
private def streamItem (lower : LowerExpr) (locals : List LocalBind)
    (fvars : List (KName × Binding)) (skip : EraseM AnfExp)
    (yieldItem : AnfVar → EraseM AnfExp) :=
  Lists.runItem (withAtom lower locals fvars)
    (fun f item next reject => withAtom lower locals fvars f item fun keep => do
      return .ifScalar keep (← next ()) (← reject))
    skip (fun a => atomToVar a yieldItem)

private def forInWorker (lower : LowerExpr) (locals : List LocalBind) (fvars : List (KName × Binding))
    (fallible fold : Bool) (it : Iteration) (itemTy stateTy initial f : KExpr) (k : AnfAtom → EraseM AnfExp)
    (optional := false) (thread : Option (KExpr × KExpr) := none)
    (exceptResult := false) (steps : List Lists.Action := []) : EraseM AnfExp := do
  let visit := lower locals fvars
  let env := (← get).env
  -- The standard list iterator consumes the range in ascending order.
  let it : Iteration := match it with
    | .list xs =>
      match xs.getAppFnArgs with
      | (.const (.mkStr2 "List" "range") _, [n]) => .range (.lit (.natVal 0)) n (.lit (.natVal 1)) false
      | _ => it
    | _ => it
  -- StateT carries an additional state word alongside the accumulator.
  -- Keep it last on the entry edge, back edges and both normal exits.
  let extra := thread.toList.map fun (ty,_) => scanned env ty
  let limit := (match it with | .chars _ => 254 | _ => 12) - extra.length
  let shape := loopShape env true limit stateTy
  -- A flat array callback also has the row, source, length and index
  -- live. If opening records would exceed the loop budget, preserve
  -- reusable record shells and still split the surrounding tuples.
  let live := match it with
    | .array _ false => 3 + ((flatShape? env itemTy).map FlatShape.words).getD 1
    | _ => 0
  let shape := if shape.leaves.length + live ≤ limit then shape
    else loopShape env false limit stateTy
  let shape := if shape.leaves.length ≤ limit then shape else .leaf (scanned env stateTy)
  let slots := shape.leaves
  let exitId ← freshSynthId
  let out ← loopParams (slots ++ extra.map (·.value.wide))
  let resultId ← freshSynthId
  let finish := fun v => pure (AnfExp.jmp resultId [v])
  let success := fun a =>
    if optional || exceptResult then bindRhs (.ctorBox 1 [a]) finish
    else if fallible then result true a finish else k a
  let exit ← packState shape (fallible || optional || exceptResult || thread.isSome) (out.take slots.length) fun a =>
    match extra, out.drop slots.length with
    | [slot], [v] => coerce slot.store (.var v) fun b => bindRhs (.ctorBox 0 [a,b]) success
    | _, _ => success a
  let exit ← if slots.length > 1 then reduceLoop none 4096 [] exit else pure exit
  let build := fun (start stop stride source : AnfAtom) (init : List AnfAtom) (fast : Bool) => do
    let loopId ← freshSynthId
    let index ← freshVar
    let state ← loopParams (slots ++ extra.map (·.value.wide))
    let element ← match it with | .range .. | .loop => pure index | _ => freshVar
    let tail ← freshVar
    let width ← freshVar
    let done := AnfExp.jmp exitId (state.map AnfAtom.var)
    let advance := fun (vs : List AnfAtom) => do
      let jump := fun a => pure (AnfExp.jmp loopId (a :: vs))
      match it with
      | .chars .. => bindRhs (.prim .add (.var index) (.var width)) jump
      | .array .. => bindRhs (.prim .add (.var index) (.scalar 1)) jump
      | .range .. =>
        let add := if fast then AnfRhs.prim .add (.var index) stride
          else .runtimeCall (.numeric .add) [.var index,stride]
        bindRhs add jump
      | .list .. => jump (.var tail)
      | .loop => jump (.scalar 0)
    let stepResult := fun a (suffix : List AnfAtom) =>
      if fold then unpackState shape false a advance
      else twoArms a (fun b => unpackState shape true b fun vs => pure (.jmp exitId (vs ++ suffix)))
        (fun b => unpackState shape true b fun vs => advance (vs ++ suffix))
    let dispatch : AnfAtom → EraseM AnfExp := fun a =>
      match extra with
      | [slot] => atomToVar a fun pair => do
        let step ← freshVar
        let next ← freshVar
        let arm ← coerce slot.load (.var next) fun b => stepResult (.var step) [b]
        return .cases pair [.mk 0 false [step,next] arm] none
      | _ => stepResult a []
    let edge := fun a =>
      if optional then atomToVar a fun v => do
        let x ← freshVar
        return .cases v [.mk 0 true [] (← finish (.scalar 0)),
          .mk 1 false [x] (← dispatch (.var x))] none
      else if exceptResult then
        twoArms a (fun err => bindRhs (.ctorBox 0 [err]) finish) dispatch
      else if fallible then twoArms a dispatch (fun err => bindRhs (World.pack true err) finish)
      else dispatch a
    let stepWith := fun (item : Binding) => do
      -- A unary jump is transparent to joinBranches and recursor lowering.
      -- Install the step continuation only at the actual producing edges.
      let target ← freshSynthId
      let step ← packState shape false (state.take slots.length) fun a => atomToVar a fun v => do
        let x := KName.mkSimple s!"_item_{element}"
        let z := KName.mkSimple s!"_state_{v}"
        let args := if fold then [KExpr.fvar z,.fvar x] else [.fvar x,.fvar z]
        let bindings := (x,item)::(z,bindVar env v stateTy)::fvars
        let yieldStep : AnfAtom → EraseM AnfExp := fun r => pure (.jmp target [r])
        if let some (ty,_) := thread then
          let w := state.getLast!
          let name := KName.mkSimple s!"_thread_{w}"
          lower locals ((name,bindVar env w ty)::bindings) (betaApps f (args ++ [.fvar name])) yieldStep
        else if steps.isEmpty then lower locals bindings (betaApps f args) yieldStep
        else
          streamItem lower locals bindings (yieldStep a) (fun u =>
            lower locals ((x,bindVar env u itemTy)::(z,bindVar env v stateTy)::fvars) (betaApps f args) yieldStep)
            steps (.var item.var)
      reduceLoop (some (target,edge)) 4096 [] step
    let step ← match it with
      | .chars _ => do
        let j ← freshSynthId
        -- Decode one complete character before entering the callback.
        -- Carry the width from the lead test instead of classifying it twice.
        let read ← decodeUtf8Step source (.var index) fun cp n => pure (.jmp j [cp,.scalar n])
        let step ← stepWith (bindVar env element itemTy)
        pure (.jp j [element,width] step read)
      | .array _ bytes =>
        let op : BuiltinPrim := if bytes then .runtime (.bytes .get) else .arrayGet
        emitArrayBuiltin itemTy op [source,.var index] fun a =>
          atomToVar a fun v => stepWith (bindVar env v itemTy)
      | .list _ =>
        loadFields [scanned env itemTy] [element] fun uxs =>
          stepWith (uxs.headD (bindVar env element itemTy))
      | .range _ hi _ false => do
        let saved := (← get).byteRanges
        if let (.const c _,[a]) := hi.getAppFnArgs then
          if c == .mkStr2 "ByteArray" "size" then
            if let some v := boundVar? locals fvars a then
              modify fun s => {s with byteRanges := (index,v) :: saved}
        let code ← stepWith (bindVar env element itemTy)
        modify fun s => {s with byteRanges := saved}
        pure code
      | _ => stepWith (bindVar env element itemTy)
    let body ← match it with
      | .loop => pure step
      | .list _ => pure (AnfExp.cases index [.mk 0 true [] done,.mk 1 false [element,tail] step] none)
      | _ => do
        let incl := match it with | .range _ _ _ b => b | _ => false
        let test := if fast then AnfRhs.prim (if incl then .le else .lt) (.var index) stop
          else .runtimeCall (.numeric (if incl then .le else .lt)) [.var index,stop]
        bindRhs test fun c => pure (.ifScalar c step done)
    return AnfExp.jp loopId (index :: state) body (.jmp loopId (start :: init))
  let initializeLoop := fun b (next : List AnfAtom → EraseM AnfExp) => unpackState shape false b fun vs =>
    match thread with
    | some (_,input) => visit input fun a => next (vs ++ [a])
    | none => next vs
  let invoke := fun start stop stride source => visit initial fun b =>
    initializeLoop b fun init => do
      let version := build start stop stride source init
      -- A unit-stride strict traversal of an actual slab cannot outgrow
      -- its length. Leave one exact loop for join lowering, avoiding the
      -- older range guard and a duplicate cold copy on this common path.
      if let .range _ hi _ false := it then
        if start == .scalar 0 && stride == .scalar 1 &&
            (headName hi == "Array.size" || headName hi == "ByteArray.size") then
          return ← version true
        -- Let the SSA pass choose the representation once for [:n].
        if start == .scalar 0 && stride == .scalar 1 && (boundVar? locals fvars hi).isSome then
          let saved ← get
          let exactLoop ← version false
          if let .jp j ps body entry := exactLoop then
            if (Sinter.Core.NatLoopUnswitch.analyze? (← get).layout.index j ps body entry).isSome then
              return exactLoop
          -- The old range lowering can still exploit a small bound
          -- across a nest that the single-header transform declined.
          set saved
      if let .range .. := it then
        -- Under an outer fallback there is no need to duplicate the
        -- entire nest. Repeated bounds on the hot path are already known.
        let some known := (← get).smallBounds | return ← version false
        let bounds := [start,stop,stride].filter fun
          | .var v => !known.contains v
          | _ => true
        return ← smallRange bounds (.scalar 1) fun ok => do
          if let .scalar b := ok then return ← version (b != 0)
          let more := bounds.filterMap fun | .var v => some v | _ => none
          modify fun st => {st with smallBounds := some (more ++ known)}
          let hot ← version true
          modify fun st => {st with smallBounds := none}
          let cold ← version false
          modify fun st => {st with smallBounds := some known}
          return .ifScalar ok hot cold
      version true
  let body ← match it with
    | .loop => invoke (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0)
    | .chars xs =>
      visit xs fun a => emitBuiltinCall .byteArraySize [a] fun len => invoke (.scalar 0) len (.scalar 1) a
    | .array xs bytes =>
      visit xs fun a =>
        emitBuiltinCall (if bytes then .byteArraySize else .arraySize) [a] fun len =>
          invoke (.scalar 0) len (.scalar 1) a
    | .list xs => visit xs fun a => invoke a (.scalar 0) (.scalar 0) (.scalar 0)
    | .range lo hi stride _ => visit lo fun a => visit hi fun b => visit stride fun c => invoke a b c (.scalar 0)
  let body ← if slots.length > 1 then reduceLoop none 4096 [] body else pure body
  let loop := AnfExp.jp exitId out exit body
  if !fallible && !optional && !exceptResult then return loop
  let v ← freshVar
  let rest ← k (.var v)
  -- Option.bind immediately consumes the wrapper. Only the exit join
  -- supplies some, and all early failures jump with none. Route the
  -- success payload straight into its arm, keeping one shared failure.
  if optional && (it matches .chars _) then
    if let .cases x [.mk 0 true [] no, .mk 1 false [p] yes] none := rest then
      if x == v && !expMentionsVar v yes then
        let consume := fun a => atomToVar a fun box =>
          pure (AnfExp.cases box [.mk 1 false [p] yes] none)
        let success ← reduceLoop (some (resultId,consume)) 4096 [] exit
        return .jp resultId [v] no (.jp exitId out success body)
  return .jp resultId [v] rest loop

private def natPow (a b : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  if a == .scalar 2 then return ← number .shl [.scalar 1,b] k
  let i := (← get).outFuncs.size
  let d : AnfFunDecl := { name := s!"_pow_{i}", params := [(0,.owned),(1,.owned),(2,.owned)]
                          nextFreshId := 8
                          body := .ifScalar (.var 1)
                            (.letVal 3 (.runtimeCall (.numeric .sub) [.var 1,.scalar 1])
                             (.letVal 4 (.runtimeCall (.numeric .mul) [.var 0,.var 2])
                              (.tailCall i [.var 0,.var 3,.var 4]))) (.ret (.var 2)) }
  modify fun s => { s with outFuncs := s.outFuncs.push d }
  bindRhs (.directCall i [a,b,.scalar 1]) k

/-- Recognize the standard character search dictionary. An arbitrary
    searcher may give the same character a different interpretation. -/
private def charSearch? (args : List KExpr) : Option (KExpr × KExpr) := do
  let [ty,_,.lam _ _ iter,.lam _ _ loop,s,c,dict] := args | none
  let (inst,[pat]) := dict.getAppFnArgs | none
  let base := "String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher."
  guard (headName ty == "Char" && c == pat &&
    headName inst == "String.Slice.Pattern.Char.instToForwardSearcherCharDefaultForwardSearcherForallBoolBeq" &&
    headName iter == base ++ "instIteratorIdSearchStepOfForwardPattern" &&
    headName loop == base ++ "instIteratorLoopIdSearchStep")
  return (s,c)

/-- Scan packed UTF-8. An ASCII needle cannot occur inside a multibyte
    code point. Otherwise decode only at character boundaries. -/
private def containsChar (s c : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  emitBuiltinCall .byteArraySize [s] fun size =>
    joinBranches false k fun next => do
      let j ← freshSynthId
      let i ← freshVar
      let found ← next (.scalar 1)
      let test := fun x step => bindRhs (.prim .eq x c) fun ok =>
        pure (AnfExp.ifScalar ok found step)
      let advance := fun w => bindRhs (.prim .add (.var i) w) fun pos => pure (.jmp j [pos])
      let ascii : Bool := match c with | .scalar n => n < 128 | _ => false
      let step ← if ascii then do
          let skip ← advance (.scalar 1)
          bindRhs (.runtimeCall (.bytes .get) [s,.var i]) fun b => test b skip
        else do
          let ready ← freshSynthId
          let x ← freshVar
          let w ← freshVar
          let check ← test (.var x) (← advance (.var w))
          let read ← decodeUtf8Step s (.var i) fun cp n => pure (.jmp ready [cp,.scalar n])
          pure (.jp ready [x,w] check read)
      let body ← bindRhs (.prim .lt (.var i) size) fun more => do
        return .ifScalar more step (← next (.scalar 0))
      return .jp j [i] body (.jmp j [.scalar 0])

/-- A chain ending in a copy needs only byte offsets. Keep escaping
    slices and unknown slice producers on their normal constructor ABI. -/
private inductive Cut where
  | trim (back : Bool)
  | drop (back : Bool) (count : KExpr)

private def cuts? : Nat → KExpr → Option (KExpr × List Cut)
  | 0, _ => none
  | fuel+1, e => do
    let (.const n _, args) := e.getAppFnArgs | none
    let .str owner op := n | none
    let (s,steps) ← match op,args with
      | "trimAscii",[s] => some (s,[Cut.trim false,.trim true])
      | "trimAsciiStart",[s] => some (s,[Cut.trim false])
      | "trimAsciiEnd",[s] => some (s,[Cut.trim true])
      | "drop",[s,n] => some (s,[Cut.drop false n])
      | "dropEnd",[s,n] => some (s,[Cut.drop true n])
      | _,_ => none
    if owner == .mkSimple "String" then return (s,steps)
    guard (owner == .mkStr2 "String" "Slice")
    let (root,prior) ← cuts? fuel s
    return (root,prior ++ steps)

/-- Walk one end of the interval. Count lead bytes, never continuation
    bytes. A forward drop finishes the last code point before stopping.
    The four whitespace bytes are exactly Char.isWhitespace. -/
private def cutBound (s lo hi : AnfAtom) (back : Bool) (count : Option AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let exit ← freshSynthId
  let j ← freshSynthId
  let result ← freshVar
  let i ← freshVar
  let left ← freshVar
  let done := AnfExp.jmp exit [.var i]
  let more := if back then AnfRhs.prim .lt lo (.var i) else .prim .lt (.var i) hi
  let scan ← bindRhs (.prim (if back then .sub else .add) (.var i) (.scalar 1)) fun next =>
    bindRhs (.runtimeCall (.bytes .get) [s,if back then next else .var i]) fun byte => do
      let advance := fun n => AnfExp.jmp j [next,n]
      if count.isNone then
        let skip := advance (.scalar 0)
        let test := fun n tail => bindRhs (.prim .eq byte (.scalar n)) fun yes =>
          pure (AnfExp.ifScalar yes skip tail)
        return ← test 32 (← test 9 (← test 10 (← test 13 done)))
      bindRhs (.prim .bitAnd byte (.scalar 192)) fun bits =>
        bindRhs (.prim .eq bits (.scalar 128)) fun cont => do
          let lead ← number .sub [.var left,.scalar 1] fun rem => pure (advance rem)
          let step := AnfExp.ifScalar cont (advance (.var left))
            (if back then lead else .ifScalar (.var left) lead done)
          return if back then .ifScalar (.var left) step done else step
  let body ← bindRhs more fun ok => pure (.ifScalar ok scan done)
  return .jp exit [result] (← k (.var result)) <|
    .jp j [i,left] body (.jmp j [if back then hi else lo,count.getD (.scalar 0)])

private def copyCuts (visit : KExpr → (AnfAtom → EraseM AnfExp) → EraseM AnfExp)
    (s : AnfAtom) (k : AnfAtom → EraseM AnfExp) : List Cut → AnfAtom → AnfAtom → EraseM AnfExp
  | [], lo, hi => emitBuiltinCall (.runtime (.bytes .extract)) [s,lo,hi] k
  | op :: rest, lo, hi =>
    let go := fun back count => cutBound s lo hi back count fun x =>
      copyCuts visit s k rest (if back then lo else x) (if back then x else hi)
    match op with
    | .trim back => go back none
    | .drop back n => visit n fun count => go back (some count)

private def joinPath (root name : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  joinBranches false k fun next =>
    emitBuiltinCall .byteArraySize [name] fun n => do
      let relative ← bindRhs (.runtimeCall (.literal "/".toUTF8.toList) []) fun slash =>
        processCall .append [root,slash] fun dir => processCall .append [dir,name] next
      let nonempty ← bindRhs (.runtimeCall (.bytes .get) [name,.scalar 0]) fun first =>
        bindRhs (.prim .eq first (.scalar 47)) fun absolute => do
          return .ifScalar absolute (← next name) relative
      return .ifScalar n nonempty relative

private def parseIntString (v : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  atomToVar v fun x => joinBranches false k fun k =>
      bindRhs (.arrayLen x) fun n => do
        let nonempty ← bindRhs (.runtimeCall (.bytes .get) [v,.scalar 0]) fun b =>
          bindRhs (.prim .eq b (.scalar 45)) fun neg => do
            return .ifScalar neg (← parseDecimal v k true (some true)) (← parseDecimal v k true (some false))
        return .ifScalar n nonempty (← k (.scalar 0))

-- Keep the worker construction outside the continuation that installs
-- it. Inlining the whole term at every use can overflow register IDs.
private def splitWorker (i : Nat) : AnfFunDecl :=
    -- 2 is the candidate start, 3 the matched prefix length, 4 the
    -- current token start. A mismatch advances the candidate by just one.
    let advance := AnfExp.letVal 17 (.prim .add (.var 2) (.scalar 1)) <|
      .tailCall i [.var 0,.var 1,.var 17,.scalar 0,.var 4,.var 5]
    let emit := fun stop rest =>
      AnfExp.letVal 10 (.runtimeCall (.bytes .extract) [.var 0,.var 4,stop]) <|
      .letVal 11 (.arrayPushCow 5 (.var 10)) rest
    {
      name := "_split_utf8", params := (List.range 6).map (·, BorrowMode.owned)
      nextFreshId := 22
      body := .letVal 6 (.arrayLen 0) <|
        .letVal 7 (.arrayLen 1) <|
        .letVal 8 (.prim .add (.var 2) (.var 3)) <|
        .letVal 9 (.prim .eq (.var 3) (.var 7)) <|
        .ifScalar (.var 9)
          (emit (.var 2) (.tailCall i [.var 0,.var 1,.var 8,.scalar 0,.var 8,.var 11])) <|
        .letVal 13 (.prim .lt (.var 8) (.var 6)) <|
        .ifScalar (.var 13)
          (.letVal 18 (.runtimeCall (.bytes .get) [.var 0,.var 8]) <|
           .letVal 19 (.runtimeCall (.bytes .get) [.var 1,.var 3]) <|
           .letVal 20 (.prim .eq (.var 18) (.var 19)) <|
           .ifScalar (.var 20)
             (.letVal 21 (.prim .add (.var 3) (.scalar 1)) <|
              .tailCall i [.var 0,.var 1,.var 2,.var 21,.var 4,.var 5]) advance)
          (emit (.var 6) (.ret (.var 11))) }

/-- Match a nonempty UTF-8 delimiter at successive byte offsets. A valid
    delimiter starts on a character boundary. Keep the whole input for
    the empty delimiter, and keep empty fields at either end. -/
private def splitProcessString (s sep : AnfAtom) (k : AnfAtom → EraseM AnfExp) :
    EraseM AnfExp := do
  let key := 7
  let i := ((← get).loops.lookup key).getD (← get).outFuncs.size
  if i == (← get).outFuncs.size then
    let worker := splitWorker i
    modify fun st => { st with outFuncs := st.outFuncs.push worker, needsRuntime := true, loops := (key,i) :: st.loops }
  atomToVar sep fun y => bindRhs (.arrayLen y) fun n => joinBranches false k fun k => do
    let split ← bindRhs (.mkArray []) fun acc =>
      bindRhs (.directCall i [s,.var y,.scalar 0,.scalar 0,.scalar 0,acc]) fun a =>
        emitBuiltinCall .arrayToList [a] k
    return .ifScalar n split (← bindRhs (.ctorBox 1 [s,.scalar 0]) k)

-- Keep the handlers in separate workers. Expanding one large string
-- matcher under the file dispatcher can exhaust the SSA register space.
private def lowerWorldBind? (lower : LowerExpr) (locals : List LocalBind) (fvars : List (KName × Binding))
    (op : World.BindOp) (args : List KExpr) (k : AnfAtom → EraseM AnfExp) : Option (EraseM AnfExp) := do
  let visit := lower locals fvars
  let apply := withAtom lower locals fvars
  let failed := fun e => bindRhs (World.pack true e) k
  let ok := fun a => result true a k
  let packOk := fun (ty : KExpr) (est : Bool) (v : AnfAtom) =>
    if est then do coerce (scanned (← get).env ty).store v ok else k v
  let packErr := fun (ty : KExpr) (e : AnfAtom) => do
    coerce (scanned (← get).env ty).store e failed
  match op, args with
  | .pureCall,[m,dict,ty,a] =>
    let est ← worldMethod? op m dict
    return visit a fun v => packOk ty est v
  | .bindCall,[m,dict,tyA,_,a,f] | .seqRight,[m,dict,tyA,_,a,f] =>
    let est ← worldMethod? op m dict
    let next := fun v =>
      if op == .bindCall then
        if est then do coerce (scanned (← get).env tyA).load v fun v' => apply f v' k
        else apply f v k
      else apply f (.scalar 0) k
    return visit a fun v => if est then twoArms v next failed else next v
  | .tryCatch,[errTy,m,inst,_,a,h] | .tryCatchOf,[errTy,m,inst,_,a,h] =>
    guard (world? m == some true && standardExcept inst)
    return visit a fun v => joinBranches false k fun next =>
      twoArms v (fun x => result true x next) fun e => do
        coerce (scanned (← get).env errTy).load e fun e' => apply h e' next
  | .throwError,[errTy,m,inst,_,e] | .throwErrorOf,[errTy,m,inst,_,e] =>
    guard (world? m == some true && standardExcept inst)
    return visit e (packErr errTy)
  | .liftM,[src,dst,inst,ty,a] | .liftT,[src,dst,inst,ty,a] =>
    guard (world? src == some false && standardLift 4 inst)
    let est ← world? dst
    return visit a fun v => packOk ty est v
  -- Single-threaded BaseIO uses the reference implementation of
  -- asTask (Task.pure <$> act). A finished Task holds its value.
  | .asTask,[ty,a,prio] =>
    return visit a fun v => visit prio fun _ => do
      coerce (scanned (← get).env ty).store v k
  | .taskPure,[ty,a] =>
    return visit a fun v => do coerce (scanned (← get).env ty).store v k
  | .taskGet,[ty,t] =>
    return visit t fun v => do coerce (scanned (← get).env ty).load v k
  | .eioToBase,[_,_,a] =>
    return visit a fun v => joinBranches false k fun next =>
      twoArms v (fun x => bindRhs (.ctorBox 1 [x]) next) (fun e => bindRhs (.ctorBox 0 [e]) next)
  | .baseToIO,[ty,a] | .baseToEIO,[_,ty,a] =>
    return visit a fun v => packOk ty true v
  | .earlyReturn,[retTy,m,valTy,inst,a] | .earlyPure,[retTy,m,valTy,inst,a] =>
    let est ← world? m
    guard (standardMonad m inst)
    let payloadTy := if op == .earlyReturn then retTy else valTy
    return visit a fun v => do
      coerce (scanned (← get).env payloadTy).store v fun v' =>
        bindRhs (.ctorBox (if op == .earlyReturn then 0 else 1) [v'])
          fun b => result est b k
  | .runEarly,[retTy,valTy,_,a,f,g] =>
    return visit a fun v => twoArms v
      (fun x => do coerce (scanned (← get).env retTy).load x fun x' => apply f x' k)
      (fun x => do coerce (scanned (← get).env valTy).load x fun x' => apply g x' k)
  | .stepYield,[ty,a] | .stepDone,[ty,a] =>
    return visit a fun v => do
      coerce (scanned (← get).env ty).store v fun v' =>
        bindRhs (.ctorBox (if op == .stepDone then 0 else 1) [v']) k
  | .newIORef,[ty,a] => return lowerRef lower locals fvars "mkRef" [a] false k ty
  | .newPrimRef,[_,ty,a] => return lowerRef lower locals fvars "mkRef" [a] false k ty
  | .newRef, [_,m,inst,ty,a] =>
    guard (standardLift 4 inst)
    return lowerRef lower locals fvars "mkRef" [a] (← world? m) k ty
  | .makeOut,[_,_,a,_] | .outValue,[_,_,a] => return visit a k
  | .stateOk,[errTy,w,valTy,a,_] | .stateError,[errTy,w,valTy,a,_] =>
    guard (isToken w)
    return visit a (if op == .stateOk then packOk valTy true else packErr errTy)
  | .estOk,[_,_,valTy,a,_] => return visit a (packOk valTy true)
  | .estError,[errTy,_,_,a,_] => return visit a (packErr errTy)
  | .estCases,[errTy,_,valTy,_,a,l,r] | .stateCases,[errTy,_,valTy,_,a,l,r] =>
    guard (op == .estCases || isToken args[1]!)
    let arm := fun (f : KExpr) (fallbackTy : KExpr) v => do
      let ty : KExpr := match f with | .lam _ t _ => t | _ => fallbackTy
      coerce (scanned (← get).env ty).load v fun v' => atomToVar v' fun id => do
        let n := KName.mkSimple s!"_res_{id}"
        lower locals ((n,bindVar (← get).env id ty)::fvars) (betaApps f [.fvar n,.sort .zero]) k
    return visit a fun v => twoArms v (arm l valTy) (arm r errTy)
  | _,_ => none

private def lowerWorldFile? (lower : LowerExpr) (locals : List LocalBind) (fvars : List (KName × Binding))
    (op : World.FileOp) (args : List KExpr) (k : AnfAtom → EraseM AnfExp) : Option (EraseM AnfExp) := do
  let visit := lower locals fvars
  let ok := fun a => result true a k
  match op with
  | .process arity action =>
    guard (args.length == arity)
    if action == .realPath then
      let [path] := args | none
      -- Lean 4.37 reports a failed realpath as noFileOrDirectory path 2 "".
      -- Preserve the original spelling and the raw UInt32 after both strings.
      return visit path fun v => processCall .realPath [v] fun r =>
        joinBranches false k fun next => twoArms r (fun resolved => result true resolved next)
          fun _ => bindRhs (.runtimeCall (.literal []) []) fun details => do
            let err ← freshVar
            modify fun st => recordSlot st err (.scannedPtr 1)
            return .letVal err (.ctorBox 11 [v,details,.scalar 2])
              (← bindRhs (World.pack true (.var err)) next)
    if action == .chmod then
      let [path,mode] := args | none
      return visit path fun v => visit mode fun w =>
        coerce .tagWord w fun bits => processCall action [v,bits] k
    match args with
    | [a] => return visit a fun v => processCall action [v] k
    | [a,b] => return visit a fun v => visit b fun w => processCall action [v,w] k
    | _ => none
  | .scalar n =>
    guard args.isEmpty
    return k (.scalar n)
  | .field slot raw =>
    let [a] := args | none
    return visit a fun v => atomToVar v fun obj => do
      let dst ← freshVar
      if let some ty := raw then markField dst (.const (.mkSimple ty) [])
      return .letVal dst (.projField obj slot) (← k (.var dst))
  | _ => pure ()
  match op, args with
  | .erased,_ | .voidMk,_ => return k (.scalar 0)
  | .userError,[a] | .pathMk,[a]
  | .pathString,[a] => return visit a k
  | .pid,[] => return processCall .getpid [] fun v => coerce .untagWord v k
  | .millis,[] =>
    return processCall .nanos [] fun ns => number .div [ns,.scalar 1000000] k
  | .nanos,[] => return processCall .nanos [] k
  | .ofHandle,[h] => return visit h k
  | .flush,[h] =>
    -- Output is unbuffered. Each write already loops until fully delivered.
    return visit h fun _ => ok (.scalar 0)
  | .dirEntryPath,[a] =>
    return visit a fun v => atomToVar v fun obj =>
      bindRhs (.projField obj 0) fun root => bindRhs (.projField obj 1) fun name =>
        joinPath root name k
  | .joinPath,[a,b] =>
    return visit a fun root => visit b fun name => joinPath root name k
  | .hDiv,[_,_,_,inst,a,b] =>
    guard (headName inst == "System.FilePath.instHDivString" ||
      (headName inst == "instHDiv" &&
       inst.getAppFnArgs.2.getLast?.any (fun i => headName i == "System.FilePath.instDiv")))
    return visit a fun root => visit b fun name => joinPath root name k
  | .fileTypeCases,[_,a,d,f,l,o] =>
    return visit a fun v => atomToVar v fun obj => do
      let alts ← [d,f,l,o].zipIdx.mapM fun (body,i) => do
        return AnfAlt.mk i.toUInt16 true [] (← visit body k)
      return .cases obj alts none
  | .beq,[ty,inst,a,b] =>
    guard (headName ty == "IO.FS.FileType" && headName inst == "IO.FS.instBEqFileType")
    return visit a fun v => visit b fun w => bindRhs (.prim .eq v w) k
  | .listHead,[_,xs] =>
    return visit xs fun a => atomToVar a fun list => joinBranches false k fun next => do
      let x ← freshVar
      let rest ← freshVar
      let nil ← next (.scalar 0)
      let cons ← bindRhs (.ctorBox 1 [.var x]) next
      return .cases list [.mk 0 true [] nil,.mk 1 false [x,rest] cons] none
  | .optionGetD,[ty,x,d] =>
    return visit x fun a => atomToVar a fun opt => do
      let env := (← get).env
      joinBranches (storageRep env ty).wide k fun next => do
        let v ← freshVar
        let nil ← visit d next
        let someArm ← coerce (scanned env ty).load (.var v) next
        return .cases opt [.mk 0 true [] nil,.mk 1 false [v] someArm] none
  | .putStrLn,[stream,a] =>
    return visit stream fun fd => visit a fun v => printString fd v true k
  | _,_ => none

private def lowerWorldValue? (lower : LowerExpr) (locals : List LocalBind) (fvars : List (KName × Binding))
    (op : World.ValueOp) (args : List KExpr) (k : AnfAtom → EraseM AnfExp) : Option (EraseM AnfExp) := do
  let visit := lower locals fvars
  match op, args with
  -- The other UTF-8 operations share the packed builtin table with library code.
  | .stringEmpty,[a] =>
    return visit a fun v => atomToVar v fun x =>
      bindRhs (.arrayLen x) fun n => bindRhs (.prim .eq n (.scalar 0)) k
  | .print,_ | .println,_ | .eprint,_ | .eprintln,_ =>
    guard (args.length == 3)
    let fd := if op == .eprint || op == .eprintln then 2 else 1
    let text := KExpr.mkApps (.const (.mkStr2 "ToString" "toString") []) args
    return visit text fun v => printString (.scalar fd) v (op == .println || op == .eprintln) k
  | .toStringCall,[_,inst,a] =>
    let render ← stringRenderer? inst
    return visit a fun v => render v k
  | .splitOn,[a,b] => return visit a fun v => visit b fun w => splitProcessString v w k
  | .toIntOpt,[a] =>
    return visit a fun v => parseIntString v k
  | .toNatOpt,[a] => return visit a fun v => parseDecimal v k true
  | .toNatBang,[a] => return visit a fun v => parseDecimal v k
  | .length,[a] => return visit a fun v => processCall .length [v] k
  | .natMax,[a,b] =>
    return visit a fun v => visit b fun w =>
      number .lt [v,w] fun c => joinBranches false k fun next => do
        return .ifScalar c (← next w) (← next v)
  | .hPow,[_,_,_,inst,a,b] =>
    guard (headName inst == "instHPow" &&
      inst.getAppFnArgs.2.getLast?.any (fun i => headName i == "instPowNat" &&
        i.getAppFnArgs.2.getLast?.any (fun j => headName j == "instNatPowNat")))
    return visit a fun v => visit b fun w => natPow v w k
  | .ref prim name,_ =>
    let est ← if prim then pure false else do
      let _ :: m :: inst :: _ := args | none
      guard (standardLift 4 inst)
      world? m
    let skip := (if prim then 2 else 4) + (if name == "modifyGet" then 1 else 0)
    let valTy := args[if prim then 1 else 3]?.getD (.bvar 0)
    let retTy := if name == "modifyGet" then args[if prim then 2 else 4]?.getD (.bvar 0) else .bvar 0
    return lowerRef lower locals fvars name (args.drop skip) est k valTy retTy
  | _,_ => none

/-- The normalizer only handles saturated operations. In particular it
    never evaluates the continuation or handler before selecting an arm. -/
private def lowerWorld? (lower : LowerExpr) (locals : List LocalBind) (fvars : List (KName × Binding))
    (s : String) (args : List KExpr) (k : AnfAtom → EraseM AnfExp) : Option (EraseM AnfExp) :=
  match World.lookup? s with
  | some (.bind op) => lowerWorldBind? lower locals fvars op args k
  | some (.file op) => lowerWorldFile? lower locals fvars op args k
  | some (.value op) => lowerWorldValue? lower locals fvars op args k
  | none => none

/-- At an explicit unsigned conversion the low word of a literal is
    known statically. Keep all 64 bits without allocating an intermediate
    Nat that the scalar interpreter or arena-free caller cannot represent. -/
private def wordLiteral? (op : BuiltinPrim) (args : List KExpr) : Option AnfAtom := do
  let [.lit (.natVal n)] := args | none
  match op with
  | .u8OfNat | .u16OfNat | .u32OfNat | .u64OfNat => return .scalar n.toUInt64
  | _ => none

private def wordMotive (env : CompileEnv) : KExpr → Bool
  | .lam _ _ body => wordMotive env body
  | ty => (storageRep env ty).wide

private def wordType (n : KName) :=
  ["UInt8","UInt16","UInt32","UInt64","USize"].contains n.toString

/-- Machine words and their BitVec projections share the raw register ABI. -/
private def wordToBits (_ty : KName) (a : AnfAtom) (k : AnfAtom → EraseM AnfExp) := k a
private def bitsToWord := wordToBits

/-- Count uses of the binder to avoid duplicating local continuations. -/
private def binderUses (depth : Nat) : KExpr → Nat
  | .bvar i => if i == depth then 1 else 0
  | .app a b => binderUses depth a + binderUses depth b
  | .lam _ _ b => binderUses (depth + 1) b
  | .letE _ _ a b => binderUses depth a + binderUses (depth + 1) b
  | .proj _ _ e => binderUses depth e
  | _ => 0

/-- Inline only a single-use producer spine ending at a standard fold.
    An odd number of reversals would require a descending traversal. -/
private def rangeFold? : Nat → KExpr → Option (KExpr × KExpr × KExpr × KExpr × List Lists.Action)
  | 0, _ => none
  | fuel+1, .letE _ ty value body => do
    guard (headName ty == "List" && Lists.feedsNext body && binderUses 0 body == 1)
    rangeFold? fuel (substBVar0 0 value body)
  | _, e => do
    let (.const (.mkStr2 "List" "foldl") _,[ty,item,f@(.lam _ _ (.lam ..)),z,xs]) := e.getAppFnArgs | none
    guard (item == .const (.mkSimple "Nat") [] &&
      (ty == item || ty == .const (.mkSimple "UInt64") []))
    let (base,steps) ← Lists.stages 32 xs []
    guard (!steps.isEmpty && !Lists.backward steps)
    let (.const (.mkStr2 "List" "range") _,[_]) := base.getAppFnArgs | none
    return (ty,f,z,base,steps)

/-- Respect explicit operational overrides and replacement lemmas. -/
private def defaultLists (st : EraseSt) :=
  ["range","map","filter","reverse","foldl"].all fun name =>
    let n := KName.mkStr2 "List" name
    (st.csimpMap.find? n).isNone && (st.operational.implementedBy n).isNone

/-- Match the same standard dictionaries as ordinary numeric lowering.
    Keep operands as expressions until a complete tree has matched. -/
private def natBinary? (e : KExpr) : Option (NumOp × KExpr × KExpr) := do
  let (.const n _,xs) := e.getAppFnArgs | none
  let (op,[a,b]) ← standardOp? n.toString xs <|>
    (lookupBuiltinByName? n).map (·,xs) | none
  let num ← match op with
    | .natMul => some NumOp.mul
    | .natAdd => some .add
    | .natSub => some .sub
    | .natMod => some .mod
    | .natBeq => some .eq
    | .num op => some op
    | _ => none
  return (num,a,b)

/-- Discard array construction only for closed literal string elements.
    In particular, computing a size must not discard an element producer
    with an effect or a diverging call. -/
private def constantStrings? (env : CompileEnv) (ty xs : KExpr) :
    Option (KName × List String) := do
  guard (ty == .const (.mkSimple "String") [])
  let (.const name []) := xs | none
  let some (.defn _ [] _ body none) := env.findDecl? name | none
  let (.const ctor _, [t,list]) := body.getAppFnArgs | none
  guard (ctor == .mkStr2 "List" "toArray" && t == ty && projectionBudget list 512 != 0)
  let items ← listLiteral? [] false list
  guard (!items.isEmpty && items.length ≤ 64)
  let texts ← items.mapM fun | .lit (.strVal v) => some v | _ => none
  return (name,texts)

private def literalIndex? (dict : KExpr) (ty : KExpr) : Option Bool := do
  let instNat := fun (x : KExpr) => match x.getAppFnArgs with
    | (.const n _,[t]) => n == .mkStr2 "Array" "instGetElemNatLtSize" && t == ty
    | _ => false
  if instNat dict then return false
  let (.const inst _,[_,t,_,_,sub]) := dict.getAppFnArgs | none
  guard (inst == .mkStr2 "Fin" "instGetElemFinVal" && t == ty && instNat sub)
  return true

private def unchangedStrings (st : EraseSt) (table head : KName) :=
  [table, head, .mkStr2 "List" "toArray", .mkStr2 "Array" "size",
   .mkStr2 "Array" "instGetElemNatLtSize", .mkStr2 "Fin" "instGetElemFinVal"].all fun n =>
    (st.csimpMap.find? n).isNone && (st.operational.implementedBy n).isNone

/-- A closed literal array read at `i % xs.size` cannot miss. Evaluate
    the index once and materialize only the selected string. Restrict the
    rewrite to standard dictionaries, transparent literal definitions and
    a small table so its branches cannot grow with an arbitrary array. -/
private def stringTable? (env : CompileEnv) (args : List KExpr) :
    Option (KName × KExpr × List String) := do
  let [_,_,elem,_,dict,_,xs,i] := args | none
  guard (elem == .const (.mkSimple "String") [] &&
    extractHeadConst? dict == some (.mkStr2 "Array" "instGetElem?NatLtSize"))
  let (.const name []) := xs | none
  let (.mod,n,size) ← natBinary? i | none
  let (.const op _, [ty,ys]) := size.getAppFnArgs | none
  guard (op == .mkStr2 "Array" "size" && ty == elem && ys == xs)
  let (_,texts) ← constantStrings? env elem xs
  return (name,n,texts)

private def selectString (i : AnfAtom) (next : AnfAtom → EraseM AnfExp) :
    Nat → Nat → List String → EraseM AnfExp
  | _, _, [s] => bindRhs (.runtimeCall (.literal s.toUTF8.toList) []) next
  | fuel+1, lo, ss => do
    let half := ss.length / 2
    let mid := lo + half
    bindRhs (.prim .lt i (.scalar mid.toUInt64)) fun lt => do
      let left ← selectString i next fuel lo (ss.take half)
      let right ← selectString i next fuel mid (ss.drop half)
      return .ifScalar lt left right
  | 0, _, _ => throw .fuelExhausted

/-- Lean may name a shared continuation for a guard in a loop. Leaving it
    as a closure hides the step constructors from the edge reducer. -/
private def stepContinuation : KExpr → Bool
  | .forallE _ _ b => stepContinuation b
  | t =>
    let (h,as) := t.getAppFnArgs
    headName h == "ForInStep" ||
      (["Option","Except","Id"].contains (headName h) && as.any (fun a => headName a == "ForInStep"))

/-- Closed natural constants, including transparent declarations and
    arithmetic on literals. Do not evaluate arbitrary dictionary code. -/
private def constantNat? (env : CompileEnv) : Nat → KExpr → Option Nat
  | 0, _ => none
  | fuel+1, e => do
    let e := unfoldDefault env 16 e
    if let some v := staticNat? 16 e then return v
    let (op,x,y) ← natBinary? e
    let a ← constantNat? env fuel x
    let b ← constantNat? env fuel y
    guard (a < 2^128 && b < 2^128)
    match op with
    | .add => return a+b
    | .sub => return a-b
    | .mul => return a*b
    | .shl => guard (b ≤ 128); return a <<< b
    | _ => none

/-- Recognize a single conditional correction with a literal modulus.
    In particular, do not speculate a general expression from the untaken
    subtraction arm. The comparison must use the ordinary Nat decision. -/
private def correction? (env : CompileEnv) (body : KExpr) :
    Option (NumOp × List KExpr) := do
  let (sum,cond) := match body with
    | .letE _ _ s c => (some s,c)
    | _ => (none,body)
  let (.const iteName _,[_,_,test,yes,no]) := cond.getAppFnArgs | none
  guard (iteName == .mkSimple "ite")
  let (.const cmp _,[y,x]) := test.getAppFnArgs | none
  guard (cmp == .mkStr2 "Nat" "decLe")
  let (.sub,l,r) ← natBinary? yes | none
  guard (x == l && y == r)
  let literal := fun (e : KExpr) =>
    let v := match e with
      | .const n _ => match env.findDecl? n with
        | some (.defn _ _ _ value none) => value
        | _ => e
      | _ => e
    (staticNat? 16 v).isSome
  if let some s := sum then
    guard (x == .bvar 0 && no == x && literal y)
    let (.add,a,b) ← natBinary? s | none
    return (.addOnce,[a,b,y])
  let (.sub,m,diff) ← natBinary? no | none
  let (.sub,b,a) ← natBinary? diff | none
  guard (a == x && b == y && literal m)
  return (.subWrap,[a,b,m])

private def maskIndex? (env : CompileEnv) (e : KExpr) : Option KExpr := do
  if let some (.shl,one,k) := natBinary? e then
    guard (Lists.number? one == some 1)
    return k
  -- A transparent unary wrapper must be exactly fun k => 1 <<< k.
  let (.const fn _,[k]) := e.getAppFnArgs | none
  let some (.defn _ _ _ (.lam _ _ body) none) := env.findDecl? fn | none
  let (.shl,one,.bvar 0) ← natBinary? body | none
  guard (Lists.number? one == some 1)
  return k

private def maskOperands? (env : CompileEnv) (s mask : KExpr) : Option (List KExpr) :=
  (maskIndex? env mask).map (fun i => [s,i]) <|> (maskIndex? env s).map (fun i => [mask,i])

private def fusedNat? (env : CompileEnv) (n : KName) (xs : List KExpr) :
    Option (NumOp × List KExpr × Bool) := do
  guard (["Nat.mod","Nat.land","Nat.lor","Nat.beq","Nat.decEq","instDecidableEqNat",
    "HMod.hMod","HAnd.hAnd","HOr.hOr","BEq.beq"].contains n.toString)
  let (op,x,y) ← natBinary? (KExpr.mkApps (.const n []) xs)
  match op with
  | .mod =>
    let (inner,a,b) ← natBinary? x
    guard (inner == .mul || inner == .add)
    return (if inner == .mul then .mulMod else .addMod,[a,b,y],false)
  | .band | .bor =>
    return (if op == .bor then .setBit else .maskBit,← maskOperands? env x y,false)
  | .eq =>
    let lhs ← if Lists.number? y == some 0 then some x
      else if Lists.number? x == some 0 then some y else none
    let (.band,s,mask) ← natBinary? lhs | none
    return (.testBit,← maskOperands? env s mask,true)
  | _ => none

-- Signed words are one-field structures around UInt32 or UInt64.
-- Biasing both operands by the sign bit turns signed order into unsigned
-- order. For a right shift, unbias the shifted sign bit by subtraction.
private def signedOp? (env : CompileEnv) (nm : KName) (args : List KExpr)
    (visit : KExpr → (AnfAtom → EraseM AnfExp) → EraseM AnfExp)
    (k : AnfAtom → EraseM AnfExp) : Option (EraseM AnfExp) := do
  let .str (.str .anonymous ty) op := nm | none
  guard (ty == "Int32" || ty == "Int64")
  let cv ← env.findCtor? (.mkStr2 ty ("ofU" ++ ty))
  let width : UInt64 := if ty == "Int32" then 32 else 64
  let mask := AnfAtom.scalar (if width == 32 then 0xffffffff else 0xffffffffffffffff)
  let sign := AnfAtom.scalar (1 <<< (width - 1))
  let read := fun x next => visit x fun obj => atomToVar obj fun v =>
    bindProjection (.mkSimple ty) v 0 next
  let finish := fun x => widePrim .bitAnd x mask fun bits => bindConstructor cv [bits] k
  match op,args with
  | "neg",[x] => return read x fun a => widePrim .sub64 (.scalar 0) a finish
  | "complement",[x] => return read x fun a => widePrim .bitXor a mask finish
  | "div",[x,y] | "mod",[x,y] =>
    let magnitude := fun a next =>
      widePrim .lshr a (.scalar (width - 1)) fun bit =>
      widePrim .sub64 (.scalar 0) bit fun neg =>
      widePrim .bitXor a neg fun flipped =>
      widePrim .sub64 flipped neg fun u => widePrim .bitAnd u mask (next neg)
    return read x fun a => read y fun b =>
      magnitude a fun sa ma => magnitude b fun sb mb =>
      widePrim (if op == "div" then .div else .mod) ma mb fun q =>
      widePrim .bitXor sa (if op == "div" then sb else .scalar 0) fun neg =>
      widePrim .bitXor q neg fun biased => widePrim .sub64 biased neg finish
  | "shiftRight",[x,y] =>
    return read x fun a => read y fun b =>
      widePrim .bitAnd b (.scalar (width-1)) fun shift =>
      widePrim .bitXor a sign fun biased =>
      widePrim .lshr biased shift fun value =>
      widePrim .lshr sign shift fun bias => widePrim .sub64 value bias finish
  | "decLt",[x,y] | "decLe",[x,y] =>
    return read x fun a => read y fun b =>
      widePrim .bitXor a sign fun u => widePrim .bitXor b sign fun v =>
      bindRhs (.prim (if op == "decLt" then .lt else .le) u v) k
  | _,[x,y] =>
    let code ← match op with
      | "add" => some AnfPrimOp.add
      | "sub" => some .sub64
      | "mul" => some .mul
      | "land" => some .bitAnd
      | "lor" => some .bitOr
      | "xor" => some .bitXor
      | "shiftLeft" => some .shl
      | _ => none
    return read x fun a => read y fun b =>
      if code == .shl then widePrim .bitAnd b (.scalar (width-1)) fun n => widePrim code a n finish
      else widePrim code a b finish
  | _,_ => none

namespace Bits

private abbrev Cont := AnfAtom → EraseM AnfExp

def limbs (w : Nat) := (w + 63) / 64

/-- Little-endian unscanned words. The slab header is the sole length tag. -/
def pack (xs : List AnfAtom) (k : Cont) : EraseM AnfExp := do
  if xs.length > 255 then throw (.rawLayoutOverflow xs.length)
  let dst ← freshVar
  modify fun s => { s with
    needsRuntime := true
    layout := s.layout.bind dst (.scannedPtr xs.length.toUInt8) }
  return .letVal dst (.ctorBox 0 xs) (← k (.var dst))

def read (a : AnfAtom) (i : Nat) (k : Cont) : EraseM AnfExp :=
  atomToVar a fun obj => do
    let dst ← freshVar
    modify fun s => recordSlot s dst (.rawWord 64) true
    return .letVal dst (.projField obj i) (← k (.var dst))

def mask (w : Nat) (a : AnfAtom) (k : Cont) : EraseM AnfExp :=
  if w == 64 then k a else widePrim .bitAnd a (.scalar ((2^w - 1 : Nat).toUInt64)) k

private abbrev Collect := List AnfAtom → EraseM AnfExp

private def gather (f : Nat → Cont → EraseM AnfExp) : List Nat → Collect → EraseM AnfExp
  | [], k => k []
  | i::is, k => f i fun x => gather f is fun xs => k (x :: xs)

private def unpack (w : Nat) (x : AnfAtom) (k : Collect) :=
  if w ≤ 64 then k [x] else gather (read x) (List.range (limbs w)) k

/-- Every producer goes through the same final-word truncation. -/
private def finish (w : Nat) (xs : List AnfAtom) (k : Cont) :=
  if w ≤ 64 then mask w (xs.headD (.scalar 0)) k
  else mask (w - 64 * (limbs w - 1)) (xs.getLast?.getD (.scalar 0)) fun last =>
    pack (xs.dropLast ++ [last]) k

private def splitWords : Nat → AnfAtom → (List AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, k => k []
  | n+1, a, k => lowWord a fun x =>
    if n == 0 then k [x] else number .shr [a,.scalar 64] fun rest =>
      splitWords n rest fun xs => k (x::xs)

private def concatWords : List Nat → AnfAtom → AnfAtom → Cont → EraseM AnfExp
  | [], _, acc, k => k acc
  | i::is, obj, acc, k => read obj i fun w =>
    number .fromWord [w] fun n =>
    number .shl [acc,.scalar 64] fun hi =>
    number .bor [hi,n] fun x => concatWords is obj x k

/-- In a dependent context a Fin payload is already bounded. Dispatch
    by limb count to match the storage of its static instantiation. -/
private def dynamic (toNat : Bool) (w a : AnfAtom) (k : Cont) : List Nat → EraseM AnfExp
  | [] => k a
  | n::ns => number .le [w,.scalar (64*n).toUInt64] fun fits => do
    let yes ← if toNat then concatWords (List.range n).reverse a (.scalar 0) k
      else splitWords n a fun xs => pack xs k
    return .ifScalar fits yes (← dynamic toNat w a k ns)

def convert (toNat : Bool) (width : Option Nat) (w a : AnfAtom) (k : Cont) : EraseM AnfExp := do
  if let some n := width then
    if n > 512 then return ← k a
    if n ≤ 64 then
      if toNat then return ← number .fromWord [a] k
      return ← lowWord a fun x => mask n x k
    if toNat then return ← concatWords (List.range (limbs n)).reverse a (.scalar 0) k
    return ← splitWords (limbs n) a fun xs => finish n xs k
  joinBranches false k fun next =>
    number .le [w,.scalar 64] fun small => do
      let narrow ← if toNat then coerce .unboxWord a fun x => number .fromWord [x] next
        else lowWord a fun x => coerce .boxWord x next
      return .ifScalar small narrow (← dynamic toNat w a next (List.range' 2 7))

def fromFin (width : Option Nat) (w a : AnfAtom) (k : Cont) : EraseM AnfExp :=
  atomToVar a fun f => bindProjection (.mkSimple "Fin") f 0 fun v => convert false width w v k

def toFin (width : Option Nat) (w a : AnfAtom) (k : Cont) : EraseM AnfExp := do
  let some fin := (← get).env.findCtor? (.mkStr2 "Fin" "mk") |
    throw (.unknownConstant (.mkStr2 "Fin" "mk"))
  convert true width w a fun n => bindConstructor fin [n,.scalar 0] k

private def pointwise (op : AnfPrimOp) (a b : AnfAtom) (unary : Bool) :
    List Nat → (List AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | [], k => k []
  | i::is, k =>
    read a i fun x =>
    let apply := fun y => widePrim op x y fun r => pointwise op a b unary is fun rs => k (r::rs)
    if unary then apply (.scalar 0xffffffffffffffff) else read b i apply

private def allZero : List AnfAtom → AnfAtom → Cont → EraseM AnfExp
  | [], a, k => bindRhs (.prim .eq a (.scalar 0)) k
  | x::xs, a, k => widePrim .bitOr x a fun r => allZero xs r k

def binary (w : Nat) (op : AnfPrimOp) (a b : AnfAtom) (k : Cont) : EraseM AnfExp :=
  if w > 64 then
    pointwise (if op == .eq then .bitXor else op) a b false (List.range (limbs w)) fun xs =>
      if op == .eq then allZero xs (.scalar 0) k else finish w xs k
  else if op == .eq then
    match a,b with
    | .scalar x,.scalar y => k (.scalar (if x == y then 1 else 0))
    | _,_ => bindRhs (.prim .eq a b) k
  else if let some ring := ringOp? op then
    if w == 64 then widePrim op a b k else maskedArithmetic false w ring a b k
  else widePrim op a b k

def complement (w : Nat) (a : AnfAtom) (k : Cont) : EraseM AnfExp :=
  if w > 64 then pointwise .bitXor a a true (List.range (limbs w)) fun xs => finish w xs k
  else widePrim .bitXor a (.scalar ((2^w - 1 : Nat).toUInt64)) k

/-- An arbitrary Nat count cannot be truncated before a comparison or
    a non-power-of-two modulus. In particular shifting by 64 yields zero. -/
def shift (w : Nat) (op : AnfPrimOp) (a b : AnfAtom) (k : Cont) : EraseM AnfExp :=
  number .lt [b,.scalar w.toUInt64] fun fits =>
    lowWord b fun count =>
    widePrim op a count fun shifted =>
    widePrim .sub64 (.scalar 0) fits fun valid =>
    widePrim .bitAnd shifted valid fun result => mask w result k

def rotate (w : Nat) (a b : AnfAtom) (k : Cont) : EraseM AnfExp :=
  if w == 0 then k (.scalar 0) else
  let width := AnfAtom.scalar w.toUInt64
  let apply := fun r =>
    widePrim .sub64 width r fun back =>
    widePrim .shl a r fun left =>
    widePrim .lshr a back fun right =>
    widePrim .bitOr left right fun result => mask w result k
  if w == 64 then lowWord b apply else number .mod [b,width] apply

private def atWord (xs : List AnfAtom) (i : Nat) := xs[i]?.getD (.scalar 0)

private def combine (x y : AnfAtom) (k : Cont) :=
  if x == .scalar 0 then k y else if y == .scalar 0 then k x else widePrim .bitOr x y k

/-- Read a zero-extended 64-bit window. A negative start pads the low
    end. Exact word offsets forward the corresponding register. -/
private def window (xs : List AnfAtom) (start : Int) (k : Cont) : EraseM AnfExp :=
  if start ≤ -64 || start ≥ Int.ofNat (64 * xs.length) then k (.scalar 0)
  else if start < 0 then widePrim .shl (atWord xs 0) (.scalar start.natAbs.toUInt64) k
  else
    let i := start.toNat / 64
    let b := start.toNat % 64
    let x := atWord xs i
    if b == 0 then k x else
    widePrim .lshr x (.scalar b.toUInt64) fun lo =>
      if i+1 ≥ xs.length then k lo else
      widePrim .shl (atWord xs (i+1)) (.scalar (64-b).toUInt64) fun hi => combine lo hi k

private def slice (w : Nat) (xs : List AnfAtom) (start : Int) (wrap : Option Int) (k : Cont) :=
  let lane := fun (i : Nat) (next : Cont) =>
    let pos := Int.ofNat (64*i)
    window xs (pos + start) fun x => match wrap with
      | none => next x
      | some other => window xs (pos + other) fun y => combine x y next
  gather lane (List.range (limbs w)) fun ys => finish w ys k

private def append (n r : Nat) (a b : AnfAtom) (k : Cont) :=
  unpack n a fun hi => unpack r b fun lo =>
    let lane := fun (i : Nat) (next : Cont) =>
      window hi (Int.ofNat (64*i) - Int.ofNat r) fun x => combine x (atWord lo i) next
    gather lane (List.range (limbs (n+r))) fun xs => finish (n+r) xs k

/-- Variable counts use a barrel shifter over raw words. Each stage
    selects a whole-limb displacement, then the final pair of shifts
    carries across the limb boundary without ever shifting by 64. -/
private def stages (left : Bool) (count : AnfAtom) (n : Nat) :
    List Nat → List AnfAtom → Collect → EraseM AnfExp
  | [], xs, k => k xs
  | step::rest, xs, k =>
    widePrim .lshr count (.scalar (6+step).toUInt64) fun bit =>
    widePrim .bitAnd bit (.scalar 1) fun test =>
    widePrim .sub64 (.scalar 0) test fun sel =>
      let lane := fun (i : Nat) (next : Cont) =>
        let x := atWord xs i
        let d := 2^step
        let y := if left then (if i < d then .scalar 0 else atWord xs (i-d)) else atWord xs (i+d)
        widePrim .bitXor x y fun diff => widePrim .bitAnd diff sel fun v => widePrim .bitXor x v next
      gather lane (List.range n) fun ys => stages left count n rest ys k

private def moveWords (left : Bool) (xs : List AnfAtom) (count : AnfAtom) (k : Collect) :=
  let n := xs.length
  -- Only distances below n can contribute. A shift by the full
  -- width is masked out, or duplicates the unrotated operand.
  let levels := if n ≤ 1 then 0 else (n-1).log2 + 1
  stages left count n (List.range levels) xs fun words =>
    let op := if left then AnfPrimOp.shl else .lshr
    let opposite := if left then AnfPrimOp.lshr else .shl
    widePrim .bitXor count (.scalar 63) fun back =>
      let lane := fun (i : Nat) (next : Cont) =>
        widePrim op (atWord words i) count fun x =>
          if (left && i == 0) || (!left && i+1 == n) then next x else
          let other := atWord words (if left then i-1 else i+1)
          widePrim opposite other (.scalar 1) fun y =>
          widePrim opposite y back fun z => combine x z next
      gather lane (List.range n) k

private def variableShift (w out : Nat) (left rot : Bool) (a b : AnfAtom) (k : Cont) :=
  let width := AnfAtom.scalar w.toUInt64
  unpack w a fun xs =>
    if rot then number .mod [b,width] fun r =>
      widePrim .sub64 width r fun back =>
      moveWords left xs r fun x => moveWords (!left) xs back fun y =>
        gather (fun i => combine (atWord x i) (atWord y i)) (List.range (limbs w)) fun zs =>
          finish w zs k
    else
      number .lt [b,width] fun fits => lowWord b fun count =>
      widePrim .sub64 (.scalar 0) fits fun valid =>
      moveWords left xs count fun ys =>
        gather (fun i => widePrim .bitAnd (atWord ys i) valid) (List.range (limbs out)) fun zs =>
          finish out zs k

/-- Flatten any aligned append tree in evaluation order. -/
private def lanes? (env : CompileEnv) : Nat → Nat → KExpr → Option (List KExpr)
  | 0, _, _ => none
  | fuel+1, n, e => do
    if n == 64 then return [e]
    let (.const head _,[u,v,x,y]) := (normalizeCore env 12 e).getAppFnArgs | none
    guard (head == .mkStr2 "BitVec" "append")
    let l ← staticNat? 16 u
    let r ← staticNat? 16 v
    guard (l + r == n && l > 0 && r > 0)
    return (← lanes? env fuel l x) ++ (← lanes? env fuel r y)

private def op? (s : String) (n : Nat) : Option AnfPrimOp :=
  match s with
  | "BitVec.xor" => some .bitXor
  | "BitVec.and" => some .bitAnd
  | "BitVec.or" => some .bitOr
  | "BitVec.decEq" | "instDecidableEqBitVec" => some .eq
  | "BitVec.add" => if n ≤ 64 then some .add else none
  | "BitVec.sub" => if n ≤ 64 then some .sub64 else none
  | "BitVec.mul" => if n ≤ 64 then some .mul else none
  | _ => none

def lower? (env : CompileEnv) (s : String) (args : List KExpr)
    (lower : KExpr → Cont → EraseM AnfExp)
    (lowerList : List KExpr → (List AnfAtom → EraseM AnfExp) → EraseM AnfExp)
    (k : Cont) : Option (EraseM AnfExp) := do
  let w::xs := args | none
  let size := staticNat? 16 w
  if s == "BitVec.ofFin" || s == "BitVec.toFin" || s == "BitVec.toNat" then
    let [a] := xs | none
    let apply := fun width => lower a fun x =>
      if s == "BitVec.ofFin" then fromFin size width x k
      else if s == "BitVec.toFin" then toFin size width x k
      else convert true size width x k
    return if size.isSome then apply (.scalar 0) else lower w apply
  let n ← size
  if s == "BitVec.append" then
    let [m,x,y] := xs | none
    let r ← staticNat? 16 m
    guard (n+r ≤ 512)
    if let some words := (lanes? env 8 n x).bind (fun ls => (lanes? env 8 r y).map (ls ++ ·)) then
      return lowerList words fun ws => finish (n+r) ws.reverse k
    return lower x fun a => lower y fun b => append n r a b k
  guard (n ≤ 512)
  match s,xs with
  | "BitVec.ofNat",[x] | "BitVec.ofNatLT",[x,_] =>
    if let some v := staticNat? 16 x then
      if n ≤ 64 then return k (.scalar (v % 2^n).toUInt64)
      return do
        let dst ← freshVar
        modify fun st => {st with
          needsRuntime := true
          layout := st.layout.bind dst (.scannedPtr (limbs n).toUInt8)}
        return (Assurance.wideBitsRule n v dst (← k (.var dst))).code
    return lower x fun a => convert false size (.scalar 0) a k
  | "BitVec.not",[x] => return lower x fun a => complement n a k
  | "BitVec.rotateLeft",[x,y] | "BitVec.rotateRight",[x,y]
  | "BitVec.shiftLeft",[x,y] | "BitVec.ushiftRight",[x,y] =>
    let left := s.endsWith "Left"
    let rot := s.startsWith "BitVec.rotate"
    -- A closed count fixes both complementary shifts at compile time,
    -- including the one-word case. Keep the saturation test for shifts.
    if let some c := staticNat? 16 y then
      if n == 0 || (!rot && c ≥ n) then
        return lower x fun _ => finish n (List.replicate (limbs n) (.scalar 0)) k
      let r := if rot then c % n else c
      if r == 0 then return lower x k
      let count := Int.ofNat r
      let start := if left then -count else count
      let wrap := if rot then some (if left then start + n else start - n) else none
      return lower x fun a => unpack n a fun ws => slice n ws start wrap k
    if n ≤ 64 then
      return lower x fun a => lower y fun b =>
        if !rot then shift n (if left then .shl else .lshr) a b k
        else if left || n == 0 then rotate n a b k
        else number .mod [b,.scalar n.toUInt64] fun r =>
          widePrim .sub64 (.scalar n.toUInt64) r fun back =>
          widePrim .lshr a r fun lo => widePrim .shl a back fun hi =>
          combine lo hi fun v => mask n v k
    return lower x fun a => lower y fun b => variableShift n n left rot a b k
  | "BitVec.extractLsb'",[start,len,x] =>
    let bits ← staticNat? 16 len
    guard (bits ≤ 512)
    if let some off := staticNat? 16 start then
      if n > 64 && bits ≤ 64 && off < n && off % 64 == 0 then
        return lower x fun a => read a (off/64) fun v => mask bits v k
      return lower x fun a => unpack n a fun ws => slice bits ws (Int.ofNat off) none k
    return lower start fun b => lower x fun a => variableShift n bits false false a b k
  | _,[x,y] =>
    let op ← op? s n
    return lower x fun a => lower y fun b => binary n op a b k
  | _,_ => none

end Bits

-- Capture the build toolchain at elaboration. Otherwise the self-hosted
-- eraser would itself have to call the Lean version metadata externs.
local macro "sinterToolchainVersion%" : term => return Lean.Syntax.mkStrLit Lean.versionString

/-- WellFounded.Nat.fix unfolds to an eager Nat.rec over the measure.
    By Sinter.Core.NatFix.correct its observable recursive argument is
    exactly the predecessor function of the accessibility worker.
    Keep the identity measure, constant boxed/tagged motive and a
    visible step only. No user-supplied measure is discarded. -/
private def natWF? (env : CompileEnv) (α motive measure body : KExpr) :
    Option (KExpr × KExpr) := do
  guard (α == .const (.mkSimple "Nat") [])
  let .lam _ _ (.bvar 0) := measure | none
  let .lam _ _ result := motive | none
  guard (closedAt 0 result)
  let rep := storageRep env result
  guard (!rep.wide && !(rep matches .arrow .. | .erased))
  let .lam x t step@(.lam ..) := body | none
  let mot := KExpr.lam x α (.lam .anonymous (.sort .zero) result)
  let intro := KExpr.lam x t (.lam .anonymous (.sort .zero) (liftBVar 0 1 step))
  return (mot,intro)

/-- Lean emits a function-valued application for a declaration defined
    by well-founded recursion. Expose its final binder in the worker ABI. -/
private def etaNatWF (env : CompileEnv) : KExpr → KExpr
  | .lam n t b => .lam n t (etaNatWF env b)
  | e => Id.run do
    let (.const name _, [α,m,h,f]) := e.getAppFnArgs | return e
    unless name == .mkStr3 "WellFounded" "Nat" "fix" && (natWF? env α m h f).isSome do return e
    return .lam .anonymous α (.app (liftBVar 0 1 e) (.bvar 0))

-- An eta-expanded state argument can be hidden behind a type alias.
-- Derive the ABI and erasure mask from the same binders that enter scope.
private def peelTopLambdas (env : CompileEnv) (ctx : List KExpr) (ty : KExpr) : KExpr →
    EraseM (List LocalBind × KExpr × RepTy)
  | .lam _ t body => do
    let (dom, cod) := match typeHead env 12 ty with
      | .forallE _ d c => (d,c)
      | _ => (t,.bvar 0)
    let rep := if boundProof env ctx dom then RepTy.erased else storageRep env dom
    let x ← if ((← get).world && isToken dom) || (rep matches .erased) then pure LocalBind.erased
      else do pure (.runtime ⟨← freshVar, dom, rep⟩)
    let (xs,e,r) ← peelTopLambdas env (dom :: ctx) cod body
    return (x :: xs, e, r)
  | core => return ([], core, storageRep env ty)

namespace FieldOrder

/-- Swap the two strict arguments at an evaluation boundary. The second
    application restores the constructor ABI, including erased slots. -/
def exchange {α : Type} : Nat → List α → List α
  | 0, x::y::xs => y::x::xs
  | i+1, x::xs => x :: exchange i xs
  | _, xs => xs

theorem restore {α : Type} (i : Nat) (xs : List α) :
    exchange i (exchange i xs) = xs := by
  induction i generalizing xs with
  | zero => match xs with | [] | [_] | _::_::_ => rfl
  | succ i ih => cases xs <;> simp [exchange, ih]

private def accessor : KExpr → Nat → Option (KName × Nat)
  | .proj n i (.bvar 0), 0 => some (n,i)
  | .lam _ _ b, k+1 => accessor b k
  | _, _ => none

/-- A saturated projection of a local value. The caller supplies the
    filtered method view so an executable override cannot be floated. -/
private def field? (env : CompileEnv) (owner : KName) (params : Nat) (e : KExpr) :
    Option (Nat × Nat) := do
  match e with
  | .proj n i (.bvar x) => guard (n == owner); return (x,i)
  | .app _ (.bvar x) =>
    let (.const n _, args) := e.getAppFnArgs | none
    guard (args.length == params+1)
    -- A helper with the body of a projection can still evaluate extra
    -- arguments. Never move a computed argument across another field.
    guard (args.all fun a => a matches .bvar .. | .lit .. | .sort ..)
    let some (.defn _ _ _ v none) := env.findDecl? n | none
    let (ty,i) ← accessor v args.length
    guard (ty == owner)
    return (x,i)
  | _ => none

/-- Look for a record update followed by a sibling observation. Moving
    the read ahead of the update can release the original parent before
    a mutating call tests uniqueness of the updated field. -/
def at? (env : CompileEnv) (owner : KName) (params : Nat) : List KExpr → Option Nat
  | a::b::xs => do
    if a matches .app .. then
      if let some (src,j) := field? env owner params b then
        if a.getAppFnArgs.2.any (fun arg =>
            (field? env owner params arg).any fun (v,i) => v == src && i != j) then
          return 0
    return (← at? env owner params (b::xs))+1
  | _ => none

end FieldOrder

namespace SharedBound

/-- The final argument is open over one array that was evaluated earlier
in the same strict argument list. Replaying this let binding must recover
the original argument spine, including all untouched arguments. -/
structure Plan (input : KExpr) (args : List KExpr) where
  before : List KExpr
  ty : KExpr
  body : KExpr
  replay : before ++ [substBVar0 0 input body] = args

private def size? : KExpr → Option (KExpr × KExpr)
  | .app (.app (.const name us) ty) _ =>
    if name == .mkStr2 "Array" "size" then
      some (.app (.const (.mkSimple "Array") us) ty,
        .app (.app (.const name us) (liftBVar 0 1 ty)) (.bvar 0))
    else none
  | .app (.const name us) _ =>
    if name == .mkStr2 "ByteArray" "size" then
      some (.const (.mkSimple "ByteArray") [],.app (.const name us) (.bvar 0))
    else none
  | _ => none

private def bound? (stop : KExpr) : Option (KExpr × KExpr) := do
  if let some p := size? stop then return p
  let .app (.app sub n) offset := stop | none
  let some name := extractHeadConst? sub | none
  guard (name == .mkStr2 "Nat" "sub" || name == .mkStr2 "HSub" "hSub")
  let (ty,b) ← size? n
  return (ty,.app (.app (liftBVar 0 1 sub) b) (liftBVar 0 1 offset))

private def capture? (input : KExpr) (pre : List KExpr) (stop : KExpr) :
    Option (Plan input (pre ++ [stop])) := do
  let (ty,body) ← bound? stop
  if h : substBVar0 0 input body = stop then
    some ⟨pre,ty,body,congrArg (fun x => pre ++ [x]) h⟩
  else none

/-- Handle default bounds after a source, start and optional comparator.
    The caller already skips arrays that are just local variables. -/
def plan? (input : KExpr) : (args : List KExpr) → Option (Plan input args)
  | [stop] => capture? input [] stop
  | [x,stop] => capture? input [x] stop
  | [x,y,stop] => capture? input [x,y] stop
  | _ => none

end SharedBound

/-- Every step yields the next state and failure short-circuits the
    iteration. The direct character loop implements the same contract. -/
theorem charFold_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (step : α → Char → m α) (init : α) (s : String) :
    s.toList.foldlM step init = ForIn.forIn s init
      (fun c a => ForInStep.yield <$> step a c) := by
  rw [String.forIn_eq_forIn_toList]
  have h := List.forIn_yield_eq_foldlM (l := s.toList)
    (fun c a => step a c) (fun _ _ x => x) init
  have same : (fun a c => (fun x => x) <$> step a c) = step := by funext; simp
  rw [same] at h
  exact h.symm

/-- Only the standard Except operation, a named string value and a
    callback already in value form can enter direct iteration. -/
def charFold? (env : CompileEnv) (args : List KExpr) :
    Option (KExpr × KExpr × KExpr × KExpr) := do
  let [m,inst,ty,elem,f,z,.app (.const toList _) xs] := args | none
  guard (toList == .mkStr2 "String" "toList" && elem == .const (.mkSimple "Char") [])
  guard (xs matches .bvar .. | .fvar ..)
  let .app (.const except _) err := m | none
  let .app (.const dict _) err' := inst | none
  guard (except == .mkSimple "Except" && dict == .mkStr2 "Except" "instMonad" && err == err')
  guard (closedAt 0 ty && !(storageRep env ty).wide && !isErasedParamType env ty)
  match f with
  | .lam _ _ (.lam ..) => pure ()
  | .const n _ =>
    let some (.defn _ _ _ (.lam _ _ (.lam ..)) none) := env.findDecl? n | none
  | _ => none
  return (ty,f,z,xs)

mutual
/-- CPS lowering of a Lean 4 kernel expression `KExpr` into `ANF-Perceus` -/
def lowerExprCps : Nat → List LocalBind → List (KName × Binding) → KExpr →
    (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _, _ => throw .fuelExhausted
  | fuel + 1, locals, fvars, expr, k => do
    observeFuel fuel
    let env := (← get).env
    -- Immediate erasure of any Sort or Forall type expression to `.scalar 0`!
    match expr with
    | .sort _ | .forallE .. => k (.scalar 0)
    | .bvar i =>
      match locals[i]? with
      | some (.runtime v) => k (.var v.var)
      | _                 => k (.scalar 0)
    | .fvar nm =>
      match lookupFVarBind fvars nm with
      | some v => k (.var v.var)
      | none   => k (.scalar 0)
    | .lit (.natVal n) =>
      if n < 2^62 then return ← k (.scalar n.toUInt64)
      modify fun st => { st with needsRuntime := true }
      bindRule (Assurance.natLiteralRule n) k
    | .lit (.strVal s) =>
      modify fun st => { st with needsRuntime := true }
      bindRule (Assurance.literalRule s) k
    | .letE _ valTy valExpr bodyExpr =>
      if (← get).allowPartial && headName valTy == "List" then
        if let some (ty,f,z,xs,steps) := rangeFold? 32 expr then
          if defaultLists (← get) then
            return ← forInWorker (lowerExprCps fuel) locals fvars false true (.list xs)
              (.const (.mkSimple "Nat") []) ty z f k (steps := steps)
      if (← get).world && (world? valTy).isSome then
        return ← lowerExprCps fuel locals fvars (substBVar0 0 valExpr bodyExpr) k
      if valTy == .const (.mkSimple "Nat") [] && binderUses 0 bodyExpr == 1 then
        if let some v := constantNat? env 16 valExpr then
          return ← lowerExprCps fuel locals fvars (substBVar0 0 (.lit (.natVal v)) bodyExpr) k
      -- Lean's do elaborator creates local continuations taking unboxed
      -- arguments. Beta reduction avoids a tagged closure round trip.
      if (← get).allowPartial || stepContinuation valTy then
        if let .lam _ ty _ := valExpr then
          let uses := binderUses 0 bodyExpr
          if ((← get).allowPartial && ((storageRep env ty).wide || uses ≤ 1)) ||
              (stepContinuation valTy && uses ≤ 2 && projectionBudget valExpr 1024 != 0) then
            return ← lowerExprCps fuel locals fvars (substBVar0 0 valExpr bodyExpr) k
      if isErasedParamType env valTy then
        -- `.zero`-qty `let` (`Prop` proof or `Type` alias): skip `valExpr` completely!
        lowerExprCps fuel (.erased :: locals) fvars bodyExpr k
      else
        lowerExprCps fuel locals fvars valExpr fun valAtom =>
          atomToVar valAtom fun valVar => do
            let x := bindVar env valVar valTy
            if x.rep.wide then
              if let .scalar _ := valAtom then markWide valVar
            lowerExprCps fuel (.runtime x :: locals) fvars bodyExpr k
    | .proj structNm idx structExpr =>
      if idx == 0 && structNm == .mkSimple "BitVec" then
        let some ty := typeOf? env locals fvars structExpr | throw (.unknownConstant structNm)
        let (_, [w]) := (typeHead env 12 ty).getAppFnArgs | throw (.unknownConstant structNm)
        lowerConstApp fuel locals fvars (.mkStr2 "BitVec" "toFin") [w,structExpr] k
      else if idx == 0 && (structNm == .mkSimple "Float32" || structNm == .mkSimple "Float") then
        lowerConstApp fuel locals fvars (.str structNm "toModel") [structExpr] k
      else if idx == 0 && wordType structNm then
        lowerExprCps fuel locals fvars structExpr fun a => wordToBits structNm a k
      else if idx == 0 && structNm == .mkStr2 "System" "FilePath" && (← get).process then
        lowerExprCps fuel locals fvars structExpr k
      else if idx == 0 && structNm.toString == "ByteArray" then
        lowerExprCps fuel locals fvars structExpr fun a => emitBuiltinCall (.runtime (.bytes .unpack)) [a] k
      else if idx == 0 && structNm.toString == "Array" then
        let ty := (typeOf? env locals fvars structExpr).map (typeHead env 12)
        lowerExprCps fuel locals fvars structExpr fun a =>
          match ty.map KExpr.getAppFnArgs with
          | some (.const n _,[elem]) =>
            if n == .mkSimple "Array" then emitArrayBuiltin elem .arrayToList [a] k
            else emitBuiltinCall (.runtime (.bytes .arrayList)) [a] k
          | _ => emitBuiltinCall (.runtime (.bytes .arrayList)) [a] k
      else if idx == 0 && structNm.toString == "Char" then
        lowerExprCps fuel locals fvars structExpr fun a => coerce .untagWord a k
      else if idx == 0 && ["String","Decidable"].contains structNm.toString then
        lowerExprCps fuel locals fvars structExpr k
      else if isPropInductive env structNm then
        k (.scalar 0)
      else
        let methods := (← get).methods
        if let some e := reduceProjection? methods expr then
          return ← lowerExprCps fuel locals fvars (normalizeCore methods 16 e) k
        let field := (typeOf? env locals fvars structExpr).bind
          (projectionSlot? env structNm idx structExpr)
        lowerExprCps fuel locals fvars structExpr fun sAtom =>
          atomToVar sAtom fun sVar =>
            bindProjection structNm sVar idx (coerce ((field.map Slot.load).getD .identity) · k)
    | .lam _ domTy bodyExpr =>
      if omitClosureArg (← get).world domTy then
        return ← lowerExprCps fuel (.erased::locals) fvars bodyExpr k
      -- Lift computational (or erased-parameter) lambda into a top-level `AnfFunDecl` + `mkPap`!
      let sid ← freshSynthId
      let isDomErased := isErasedParamType env domTy
      let allLocalCaps := collectCapturedLocals 1 locals fvars bodyExpr
      let rawCaps := dedupCaptures allLocalCaps
      let fvarCaps := dedupFVarCaptures (collectCapturedFVars fvars bodyExpr)
      let captures := rawCaps.map Prod.snd ++ fvarCaps.map Prod.snd
      let slots := captures.map fun x => Slot.mk .anyBoxed x.ty x.rep
      let capParams ← captures.mapM fun _ => freshVar
      let param := bindVar env (← freshVar) domTy
      let fIdx := (← get).outFuncs.size
      let (origin,outer) := (← get).lifts.reserve "lam"
      let placeholder : AnfFunDecl := {
        name := s!"_lam_{sid}"
        origin
        params := (capParams ++ [param.var]).map (·, .owned)
        body := .ret (.scalar 0) }
      modify fun s => { s with lifts := {parent := origin}, outFuncs := s.outFuncs.push placeholder }
      let result := (typeOf? env locals fvars expr).map fun t =>
        match inferRepTy env t with
        | .arrow _ cod => cod
        | _ => .erased
      let saved ← swapLayout (signatureFor [param] (result.getD .anyBoxed))
      let lamBody ← loadFields slots capParams fun inner => do
        let lifted := buildLiftedLocals allLocalCaps rawCaps (inner.map (·.var))
        let innerLocals := (if isDomErased then LocalBind.erased else .runtime param) :: lifted
        let innerFVars := (fvarCaps.map Prod.fst).zip (inner.drop rawCaps.length)
        lowerExprCps fuel innerLocals innerFVars bodyExpr fun a => do
          -- Synthetic fixtures may omit primitive declarations.
          if result.isNone then
            if let .var v := a then
              if wideName (← get) v then
                modify fun s => { s with layout := { s.layout with result := s.layout.rep v } }
          return .ret a
      let layout ← swapLayout saved
      let nextFresh := (← get).nextVar + 16
      modify fun s => { s with
        lifts := outer
        outFuncs := s.outFuncs.set! fIdx { placeholder with signature := layout, body := lamBody, nextFreshId := nextFresh } }
      storeArgs slots (captures.map fun x => .var x.var) fun capAtoms =>
        bindRhs (.mkPap fIdx (capParams.length + 1) capAtoms) k
    | _ =>
      -- General application spine `head args` (including bare `.const nm us` when `args = []`!)
      let (head, args) := expr.getAppFnArgs
      match head with
      | .const rawNm us =>
        let nm ← resolveCsimp rawNm
        if let [a,b,c,dict,x,y] := args then
          if NatMethod.sparse env nm a b c then
            -- A supplied dictionary cannot fall back to the builtin
            -- selected by its spelling if projection failed.
            let some fn := NatMethod.project? env nm us a b c dict | throw (.unknownConstant nm)
            if let .const target _ := fn then
              return ← lowerConstApp fuel locals fvars (← resolveCsimp target) [x,y] k
            return ← lowerExprCps fuel locals fvars (.app (.app fn x) y) k
        -- charFold_eq keeps both the callback order and the first error.
        if rawNm == .mkStr2 "List" "foldlM" &&
            (nm == rawNm || nm == .str rawNm "_unsafe_rec") then
          if let some (ty,f,z,xs) := charFold? env args then
            let source := KName.mkStr2 "String" "toList"
            let dict := KName.mkStr2 "Except" "instMonad"
            let st ← get
            if !st.process && st.operational.foreignSlots.isEmpty &&
                (← resolveCsimp source) == source && (← resolveCsimp dict) == dict then
              return ← forInWorker (lowerExprCps fuel) locals fvars false true
                (.chars xs) (.const (.mkSimple "Char") []) ty z f k false none true
        -- Preserve the saturated fold until range fusion has seen its
        -- producer. Respect any explicit replacement of the combinator.
        if rawNm == .mkStr2 "List" "foldl" && nm == .str rawNm "_unsafe_rec" then
          if let [_,_,_,_,xs] := args then
            if headName xs == "List.range" then
              return ← lowerConstApp fuel locals fvars rawNm args k
        lowerConstApp fuel locals fvars nm args k
      | .lam name ty body =>
        -- Substituting a nested application into several uses of a raw
        -- word makes a chain of bit steps grow exponentially. Share its
        -- value before lowering the branches of the next step.
        if let [a@(.app ..)] := args then
          if (storageRep env ty).wide && binderUses 0 body > 1 then
            return ← lowerExprCps fuel locals fvars (.letE name ty a body) k
        lowerExprCps fuel locals fvars (betaApps head args) k
      | _ =>
        if let .proj .. := head then
          let methods := (← get).methods
          if let some e := reduceProjection? methods expr then
            return ← lowerExprCps fuel locals fvars (normalizeCore methods 16 e) k
        lowerExprCps fuel locals fvars head fun fnAtom =>
          applyClosure (lowerExprListCps fuel locals fvars) fnAtom (typeOf? env locals fvars head) args k

def lowerExprListCps : Nat → List LocalBind → List (KName × Binding) → List KExpr →
    (List AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | _, _, _, [], k => k []
  | 0, _, _, _ :: _, _ => throw .fuelExhausted
  | fuel + 1, locals, fvars, e :: es, k =>
    lowerExprCps fuel locals fvars e fun a => do
      -- An elaborated default stop can repeat the entire array producer.
      -- Keep the size observation in its original argument position.
      -- Process calls and foreign code can observe repeated evaluation.
      if let .var v := a then
        if e matches .app .. | .proj .. then
          let st ← get
          if !st.process && st.operational.foreignSlots.isEmpty then
            if let some plan := SharedBound.plan? e es then
              let scope := .runtime (bindVar st.env v plan.ty) :: locals
              return ← lowerExprListCps fuel locals fvars plan.before fun pre =>
                lowerExprCps fuel scope fvars plan.body fun stop =>
                  k (a :: pre ++ [stop])
      lowerExprListCps fuel locals fvars es fun as =>
        k (a :: as)

/-- Lower a constant reference or constant-headed application `nm args` across ALL 8 kernel kinds! -/
def lowerConstApp : Nat → List LocalBind → List (KName × Binding) → KName → List KExpr →
    (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, locals, fvars, nm, args, k => do
    observeFuel fuel'
    let env := (← get).env
    let s := nm.toString
    let code := constOp s
    let process := (← get).process
    if nm == .mkStr2 "Array" "size" then
      if let [ty,xs] := args then
        if let some (table,ss) := constantStrings? env ty xs then
          if unchangedStrings (← get) table nm then
            return ← k (.scalar ss.length.toUInt64)
    -- Standard GetElem consumes an in-range proof, so a modulo or
    -- default is unnecessary. A Fin still carries a single payload.
    if nm == .mkStr2 "GetElem" "getElem" then
      if let [_,_,ty,_,dict,xs,index,_] := args then
        if let some fin := literalIndex? dict ty then
          if let some (table,ss) := constantStrings? env ty xs then
            if unchangedStrings (← get) table nm then
              modify fun st => {st with needsRuntime := true}
              return ← lowerExprCps fuel' locals fvars index fun a => do
                let read := fun v => joinBranches false k fun next => selectString v next 6 0 ss
                if fin then
                  atomToVar a fun f => bindProjection (.mkSimple "Fin") f 0 read
                else read a

    -- Match the extern as well as its declaration. The string is a
    -- borrowed C string on the reference side. Unsupported arguments
    -- must retain the ordinary unregistered-extern failure.
    if nm == .mkSimple "dbgTraceIfShared" && process then
      if let some (.defn _ _ _ _ (some "lean_dbg_trace_if_shared")) := env.findDecl? nm then
        if let [ty,.lit (.strVal text),v] := args then
          if closedAt 0 ty && !(storageRep env ty).wide then
            let label := "shared RC " ++ (text.splitOn "\x00").headD "" ++ "\n"
            return ← lowerExprCps fuel' locals fvars v fun atom =>
              bindRhs (.runtimeCall (.literal label.toUTF8.toList) []) fun msg =>
                processCall .traceIfShared [msg,atom] k
    -- Only the pure, homogeneous maps with closed representations and
    -- visible functions can transfer a slot this way. Clear the original
    -- reference before invoking the callback, then fill the same cell.
    -- The normal copy-on-write check protects every retained alias.
    if process && (s == "Array.map" || s == "Array.mapIdx" || s == "Array.mapFinIdx") &&
        (env.findDecl? nm).any (fun | .defn .. => true | _ => false) then
      if let [α,β,a,b] := args then
        let fin := s == "Array.mapFinIdx"
        let (arr,fn) := if fin then (a,b) else (b,a)
        if α == β && closedAt 0 α && !(storageRep env α).wide &&
            (fn matches .lam ..) && (← arrayShape α false).isNone then
          return ← lowerExprCps fuel' locals fvars arr fun init =>
            emitBuiltinCall .arraySize [init] fun size => do
              let j ← freshSynthId
              let i ← freshVar
              let xs ← freshVar
              let finish ← k (.var xs)
              let body ← number .lt [.var i,size] fun ok => do
                let step ← emitArrayBuiltin α .arrayGet [.var xs,.var i] fun elt =>
                  atomToVar elt fun x =>
                    emitBuiltinCall .arraySet [.var xs,.var i,.scalar 0] fun cleared => do
                      let elemKey := KName.mkSimple s!"_element_{x}"
                      let idxKey := KName.mkSimple s!"_index_{i}"
                      let scope := (elemKey,bindVar env x α) ::
                        (idxKey,bindVar env i (.const (.mkSimple "Nat") [])) :: fvars
                      let actuals := if fin then [KExpr.fvar idxKey,.fvar elemKey,.sort .zero]
                        else if s == "Array.mapIdx" then [.fvar idxKey,.fvar elemKey] else [.fvar elemKey]
                      lowerExprCps fuel' locals scope (betaApps fn actuals) fun v =>
                        emitArrayBuiltin α .arraySet [cleared,.var i,v] fun updated =>
                          number .add [.var i,.scalar 1] fun ix =>
                            pure (.jmp j [ix,updated])
                return .ifScalar ok step finish
              return .jp j [i,xs] body (.jmp j [.scalar 0,init])
    -- A kernel quotation retains a terminal marker in place of the
    -- formatting arguments of a panic. Never fabricate its result.
    if ((ColdPanic.arity? nm).isSome || nm == .mkSimple "lcUnreachable") &&
        args.isEmpty && (env.findDecl? nm).isNone then
      return ColdPanic.trap (← freshVar)
    if nm == .mkStr2 "False" "rec" && args.length ≥ 2 then
      return ColdPanic.trap (← freshVar)
    if nm == .mkStr3 "String" "Internal" "append" && args.length == 2 then
      return ← lowerExprListCps fuel' locals fvars args fun xs =>
        emitBuiltinCall (.runtime (.bytes .append)) xs k
    if nm == .mkStr3 "System" "Platform" "getNumBits" then
      if let [unit] := args then
        return ← lowerExprCps fuel' locals fvars unit fun _ =>
          bindRhs (.ctorBox 0 [.scalar 64,.scalar 0]) k
    -- A saturated cold call is terminal, including an over-application.
    -- A partial application must still allocate an ordinary closure.
    let fastPanic := (← get).operational.fastPanic
    if fastPanic then
      if let some ar := ColdPanic.arity? nm then
        if ar ≤ args.length && coldPanic (← get) nm then
          return ColdPanic.trap (← freshVar)
    -- Version metadata describes the Lean toolchain used to compile
    -- Sinter. Standalone programs have no Lean shared library to query.
    if process && nm == .mkStr2 "Lean" "versionString" && args.isEmpty then
      return ← lowerExprCps fuel' locals fvars (.lit (.strVal sinterToolchainVersion%)) k
    -- A partially applied FilePath.mk (e.g. searchPaths.map FilePath.mk)
    -- must use the same unboxed string as the saturated process ABI.
    if process && args.isEmpty && (s == "System.FilePath.mk" || s == "System.FilePath.toString") then
      return ← lowerExprCps fuel' locals fvars
        (.lam .anonymous (.const (.mkSimple "String") []) (.bvar 0)) k
    -- Float and Float32 are raw, but their logical models have a
    -- normal record layout, including the erased validity proof.
    if let [x] := args then
      if let .str (.str .anonymous owner) meth := nm then
        if owner == "Float32" || owner == "Float" then
          let model := KName.mkStr2 owner "Model"
          if meth == "toModel" then
            if let some cv := env.findCtor? (.str model "mk") then
              return ← lowerExprCps fuel' locals fvars x fun a =>
                emitBuiltinCall (if owner == "Float32" then .f32Bits else .floatBits) [a] fun bits =>
                  bindConstructor cv [bits,.scalar 0] k
          if meth == "ofModel" then
            return ← lowerExprCps fuel' locals fvars x fun a =>
              atomToVar a fun v => bindProjection model v 0 k
    if s == "Float.toInt32" || s == "Float32.toInt32" then
      if let [x] := args then
        if let some cv := env.findCtor? (.mkStr2 "Int32" "ofUInt32") then
          -- Truncate the magnitude, then clamp it to 2^31 for negatives
          -- and 2^31-1 otherwise. floatToUInt64 maps NaNs to zero.
          let convert := fun a =>
            widePrim .lshr a (.scalar 63) fun neg =>
            widePrim .bitAnd a (.scalar 0x7fffffffffffffff) fun mag =>
            floatToUInt64 mag fun w =>
            widePrim .add (.scalar 0x7fffffff) neg fun limit =>
            widePrim .lt limit w fun over =>
            widePrim .sub64 over (.scalar 1) fun keep =>
            widePrim .bitXor limit w fun diff =>
            widePrim .bitAnd diff keep fun delta =>
            widePrim .bitXor limit delta fun capped =>
            widePrim .sub64 (.scalar 0) neg fun mask =>
            widePrim .bitXor capped mask fun flipped =>
            widePrim .sub64 flipped mask fun signed =>
            widePrim .mask32 signed (.scalar 0) fun bits => bindConstructor cv [bits] k
          return ← lowerExprCps fuel' locals fvars x fun v =>
            if s == "Float32.toInt32" then scalarFp .promote [v] convert else convert v
    if let some action := signedOp? env nm args (lowerExprCps fuel' locals fvars) k then
      return ← action
    if (nm matches .str (.str .anonymous "BitVec") _) || code == .instDecidableEqBitVec then
      if let some action := Bits.lower? env s args (lowerExprCps fuel' locals fvars)
          (lowerExprListCps fuel' locals fvars) k then
        return ← action
    if nm == .mkStr3 "WellFounded" "Nat" "fix" && !(← get).allowPartial then
      if let [α,m,h,f,x] := args then
        if let some (mot,intro) := natWF? env α m h f then
          if let some (.defn ..) := env.findDecl? nm then
            return ← lowerFixpoint fuel' locals fvars α mot intro none [x] k
    if s == "Nat.rec" && args.length >= 4 then
      let major := args[3]!
      -- Sparse matchers use a function-valued Nat.rec and immediately
      -- supply a default continuation. Building every predecessor's
      -- discarded closure makes a repeated case split quadratic.
      let extra := args.drop 4
      if let some arm := Assurance.natCaseStep? (omitClosureArg (← get).world)
          args[1]! args[2]! extra then
        let term := Assurance.elimExpr "Nat" .cases [] args[0]! major args[1]! arm extra
        return ← lowerExprCps fuel' locals fvars term k
      if let some p := NatTail.plan? env args[0]! args[1]! args[2]! (args.length - 4) then
        match p with
        | .loop plan =>
          if plan.types.all (closedAt 0) then
            return ← lowerNatTail (lowerExprCps fuel') locals fvars plan major (args.drop 4) k
        | .direct types =>
          if types.all (closedAt 0) then
            return ← lowerFixpoint fuel' locals fvars (.const (.mkSimple "Nat") [])
              args[0]! args[2]! (some (args[1]!,types)) (args.drop 3) k
      return ← lowerNatRecFixpoint fuel' locals fvars (betaApps args[0]! [major])
        args[1]! args[2]! major (args.drop 4) k
    -- Full pure folds use the existing byte iterator, with the
    -- accumulator before the current byte. Leave arbitrary callback
    -- expressions and subranges on the general path.
    if nm == .mkStr2 "ByteArray" "foldl" then
      if let [stateTy,f@(.lam _ _ (.lam ..)),init,xs,start,stop] := args then
        if let (.const size _, [source]) := stop.getAppFnArgs then
          if Lists.number? start == some 0 && size == .mkStr2 "ByteArray" "size" && source == xs then
            return ← forInWorker (lowerExprCps fuel') locals fvars false true (.array xs true)
              (.const (.mkSimple "UInt8") []) stateTy init f k
    match code with
    -- Match before dictionary reduction turns the lookup into Array.get!.
    | .getElemOptGetElemBang =>
      if (← get).allowPartial then
        if let some (table,n,texts) := stringTable? env args then
          if (← resolveCsimp table) == table then
            modify fun st => {st with needsRuntime := true}
            return ← lowerExprCps fuel' locals fvars n fun a =>
              number .mod [a,.scalar texts.length.toUInt64] fun i =>
                joinBranches false k fun next => selectString i next 6 0 texts
      -- Only bypass dictionary expansion for the standard byte instance
      -- in its own strict size range. Keep the original panic continuation
      -- everywhere else, including a read from a different ByteArray.
      if args.length == 8 && standardByteRead true args[4]! then
        if let (some a,some i) := (boundVar? locals fvars args[6]!,boundVar? locals fvars args[7]!) then
          if (← get).byteRanges.contains (i,a) then
            return ← emitBuiltinCall (.runtime (.bytes .get)) [.var a,.var i] k
    -- A library String has the same packed payload as the process ABI.
    -- Keep the owned buffer through the push, including in loop callbacks.
    | .stringPush =>
      if !process then
        if let [str,c] := args then
          return ← lowerExprCps fuel' locals fvars str fun a =>
            lowerExprCps fuel' locals fvars c fun b =>
              emitBuiltinCall (.runtime (.bytes .pushChar)) [a,b] k
    | .stringContains =>
      if let some (a,c) := charSearch? args then
        return ← lowerExprCps fuel' locals fvars a fun text =>
          lowerExprCps fuel' locals fvars c fun ch => containsChar text ch k
    | .stringSliceToString | .stringSliceCopy =>
      if let [a] := args then
        if let some (root,cuts) := cuts? 16 a then
          let visit := lowerExprCps fuel' locals fvars
          return ← visit root fun text =>
            emitBuiltinCall .byteArraySize [text] fun size => copyCuts visit text k cuts (.scalar 0) size
    | _ => pure ()
    -- Process images currently have a single target, independent of the
    -- host executing the compiler. Evaluate the Unit argument as usual.
    if process then
      if let [u] := args then
        if nm == .mkStr3 "System" "Platform" "getTarget" then
          return ← lowerExprCps fuel' locals fvars u fun _ =>
            lowerExprCps fuel' locals fvars (.lit (.strVal "x86_64-unknown-linux-gnu")) k
        if let .str (.str (.str .anonymous "System") "Platform") op := nm then
          if ["getIsLinux","getIsOSX","getIsWindows","getIsEmscripten"].contains op then
            return ← lowerExprCps fuel' locals fvars u fun _ =>
              k (.scalar (if op == "getIsLinux" then 1 else 0))
    if process && (code == .natReprFast || code == .natRepr || code == .intRepr) then
      if let [x] := args then
        return ← lowerExprCps fuel' locals fvars x fun a =>
          if code == .intRepr then decimalInt a k
          else decimalNat a k
    if !process && (code == .intRepr || code == .natReprFast) &&
        (env.findDecl? nm).any (fun | .defn .. => true | _ => false) then
      if let [x] := args then
        return ← lowerExprCps fuel' locals fvars x fun a =>
          if code == .natReprFast then decimalNat a k else
          number .ilt [a,.scalar 0] fun neg =>
          number .abs [a] fun mag =>
          decimalNat mag fun digits =>
            joinBranches false k fun next => do
              let signed ← bindRhs (.runtimeCall (.literal [45]) []) fun minus =>
                bindRhs (.runtimeCall (.bytes .append) [minus,digits]) next
              return .ifScalar neg signed (← next digits)
    if s == "OfNat.ofNat" then
      if let [.const ty _,.lit (.natVal n),inst] := args then
        if ty == .mkSimple "Float32" && headName inst == "instOfNatFloat32" then
          return ← emitBuiltinCall .floatBits [.scalar (Float32.ofNat n).toBits.toUInt64] k
    match code with
    | .ofScientificOfScientific =>
      if let [.const ty _,.const inst _,.lit (.natVal m),.const sign _,.lit (.natVal e)] := args then
        if ty == .mkSimple "Float32" && inst == .mkSimple "instOfScientificFloat32" &&
            (sign == .mkStr2 "Bool" "true" || sign == .mkStr2 "Bool" "false") && e ≤ 400 then
          let bits := (Float32.ofScientific m (sign == .mkStr2 "Bool" "true") e).toBits
          return ← emitBuiltinCall .floatBits [.scalar bits.toUInt64] k
        if ty == .mkSimple "Float" && inst == .mkSimple "instOfScientificFloat" &&
            (sign == .mkStr2 "Bool" "true" || sign == .mkStr2 "Bool" "false") && e ≤ 400 then
          let bits := (Float.ofScientific m (sign == .mkStr2 "Bool" "true") e).toBits
          return ← emitBuiltinCall .floatBits [.scalar bits] k
    -- The right operand may contain an access guarded by the left.
    -- Keep its evaluation inside the selected branch.
    | .boolAnd | .boolOr =>
      if let [x,y] := args then
        return ← lowerExprCps fuel' locals fvars x fun cond =>
          joinBranches false k fun next => do
            let rhs ← lowerExprCps fuel' locals fvars y next
            if code == .boolAnd then return .ifScalar cond rhs (← next (.scalar 0))
            return .ifScalar cond (← next (.scalar 1)) rhs
    -- A full left fold is the same typed traversal with the state
    -- argument first and no early-exit constructor. Leave bounded
    -- subranges on the general path.
    | .listFoldl =>
      if let [stateTy,itemTy,f,init,xs] := args then
        if headName xs == "List.range" && (loopShape env true 12 stateTy).leaves.length > 1 then
          return ← forInWorker (lowerExprCps fuel') locals fvars false true (.list xs)
            itemTy stateTy init f k
    | .stringFoldl =>
      if let [stateTy,f,init,xs] := args then
        return ← forInWorker (lowerExprCps fuel') locals fvars false true (.chars xs)
          (.const (.mkSimple "Char") []) stateTy init f k
    | .arrayFoldl =>
      if let [itemTy,stateTy,f,init,xs,start,stop] := args then
        if let (.const size _, [_,arr]) := stop.getAppFnArgs then
          let fromZero := start == .lit (.natVal 0) ||
            (headName start == "OfNat.ofNat" &&
              standardOp? "OfNat.ofNat" start.getAppFnArgs.2 == some (.toNat,[.lit (.natVal 0)]))
          if size == .mkStr2 "Array" "size" && arr == xs && fromZero then
            return ← forInWorker (lowerExprCps fuel') locals fvars false true (.array xs false)
              itemTy stateTy init f k
    -- The proof-carrying range iterator has one extra erased argument
    -- between the item and the state. Reuse the same dictionary check.
    | .forInProof =>
      if let [m,ty,itemTy,mem,inst,stateTy,xs,init,f@(.lam _ _ (.lam _ _ (.lam ..)))] := args then
        let dict := KExpr.mkApps (.const (.mkSimple "instForInOfForIn'") []) [m,ty,itemTy,mem,inst]
        if headName m == "Id" then
          if let some it@(.range ..) := standardIteration? m dict xs then
            let step := KExpr.lam .anonymous itemTy (.lam .anonymous (liftBVar 0 1 stateTy)
              (betaApps (liftBVar 0 2 f) [.bvar 1,.sort .zero,.bvar 0]))
            return ← forInWorker (lowerExprCps fuel') locals fvars false false it itemTy stateTy init step k
    | .forInForIn =>
      if let [m,_,itemTy,dict,stateTy,xs,init,f@(.lam ..),input] := args then
        if (← get).allowPartial then
          if let some (it,ty,optional) := stateIteration? env m dict xs then
            let supported ← match it with
              | .loop => do
                let name := KName.mkSimple "repeatM"
                let some impl := (← get).operational.implementedBy name | pure false
                pure ((← resolveCsimp name) == .str impl "_unsafe_rec")
              | _ => pure true
            if supported then
              return ← forInWorker (lowerExprCps fuel') locals fvars false false it itemTy stateTy
                init f k optional (some (ty,input))
      if let [m,_,itemTy,dict,stateTy,xs,init,f] := args then
        let optional := headName m == "Option"
        let exceptResult := headName m == "Except"
        let worker := fun est it =>
          forInWorker (lowerExprCps fuel') locals fvars est false it itemTy stateTy init f k
            optional none exceptResult
        if headName m == "Id" || optional || exceptResult then
          if let some it := standardIteration? m dict xs then
            if let .chars .. := it then return ← worker false it
            if optional && !(← get).allowPartial then pure ()
            else if let .loop := it then
              let repeatName := KName.mkSimple "repeatM"
              if (← get).allowPartial then
                if let some impl := (← get).operational.implementedBy repeatName then
                  if (← resolveCsimp repeatName) == .str impl "_unsafe_rec" then
                    return ← worker false it
            else return ← worker false it
        else if (← get).world then
          if let some est := world? m then
            if let some it := iteration? dict xs then
              return ← worker est it
    | _ => pure ()
    if (← get).world && (process || !(s.startsWith "String." || code == .hAppendHAppend || code == .toStringToString)) then
      if let some action := lowerWorld? (lowerExprCps fuel') locals fvars s args k then
        return ← action
    if (← get).allowPartial && !process then
      if nm == .mkStr3 "String" "Internal" "contains" && args.length == 2 then
        return ← lowerExprListCps fuel' locals fvars args fun atoms =>
          containsChar atoms[0]! atoms[1]! k
      if let .str (.str (.str (.str .anonymous "String") "Pos") "Raw") op := nm then
        if op == "isValid" && args.length == 2 then
          return ← lowerExprListCps fuel' locals fvars args fun atoms =>
            rawValid atoms[0]! atoms[1]! k
        if (op == "get" || op == "next") && args.length == 2 then
          return ← lowerExprListCps fuel' locals fvars args fun atoms =>
            rawPosition (op == "next") atoms[0]! atoms[1]! k
    if process && (code == .stringGetUtf8Byte || code == .stringGetUTF8Byte) then
      if let a :: i :: _ := args then
        return ← lowerExprCps fuel' locals fvars a fun v => atomToVar v fun x =>
          lowerExprCps fuel' locals fvars i fun pos => atomToVar pos fun p =>
            bindRhs (.projField p 0) fun j =>
              bindRhs (.runtimeCall (.bytes .get) [.var x,j]) fun b => coerce .untagWord b k
    match code with
    | .classicalChoice =>
      throw (.noncomputableChoice nm)
    -- Char has one computational field. Keep construction, projection
    -- and elimination consistent at the tagged Char boundary.
    | .charMk | .charVal =>
      if args.length == (if code == .charMk then 2 else 1) then
        return ← lowerExprCps fuel' locals fvars args[0]! fun a =>
          coerce (if code == .charMk then .tagWord else .untagWord) a k
    | .charRec | .charRecOn | .charCasesOn =>
      if args.length >= 3 then
        let (major,minor) := if code == .charRec then (args[2]!,args[1]!) else (args[1]!,args[2]!)
        return ← lowerExprCps fuel' locals fvars major fun x =>
          coerce .untagWord x fun a => atomToVar a fun v => do
            let field := KName.mkSimple s!"_char_{v}"
            let term := betaApps minor (.fvar field :: .sort .zero :: args.drop 3)
            lowerExprCps fuel' locals ((field,bindVar env v (.const (.mkSimple "UInt32") []))::fvars) term k
    | _ => pure ()
    -- Signed narrow words have the same low bits as their unsigned
    -- payload. Preserve the ordinary one-field layout at the ABI boundary.
    if let [x] := args then
      if let .str ty op := nm then
        if wordType ty && op == "toBitVec" then
          return ← lowerExprCps fuel' locals fvars x fun a => wordToBits ty a k
        if wordType ty && op == "ofBitVec" then
          return ← lowerExprCps fuel' locals fvars x fun a => bitsToWord ty a k
      if let .str (.str .anonymous ty) "ofInt" := nm then
        if ty == "Int64" then
          if let some cv := env.findCtor? (.mkStr2 "Int64" "ofUInt64") then
            -- Narrow the magnitude before negating in the word ring.
            return ← lowerExprCps fuel' locals fvars x fun a =>
              number .ilt [a,.scalar 0] fun neg =>
              number .abs [a] fun mag =>
              lowWord mag fun w =>
              joinBranches true (fun v => bindConstructor cv [v] k) fun next => do
                return .ifScalar neg (← widePrim .sub64 (.scalar 0) w next) (← next w)
        if ["Int8","Int16","Int32"].contains ty then
          let ctor := KName.mkStr2 ty ("ofU" ++ ty)
          if let some cv := env.findCtor? ctor then
            let trunc := if ty == "Int8" then BuiltinPrim.u8OfNat
                         else if ty == "Int16" then .u16OfNat else .u32OfNat
            return ← lowerExprCps fuel' locals fvars x fun a =>
              emitBuiltinCall trunc [a] fun v => bindConstructor cv [v] k
      if code == .int8ToInt || code == .int16ToInt || code == .int32ToInt || code == .int64ToInt then
        let (ty,sign) : KName × UInt64 := match code with
          | .int8ToInt => (.mkSimple "Int8",0x80)
          | .int16ToInt => (.mkSimple "Int16",0x8000)
          | .int32ToInt => (.mkSimple "Int32",0x80000000)
          | _ => (.mkSimple "Int64",0x8000000000000000)
        return ← lowerExprCps fuel' locals fvars x fun a =>
          atomToVar a fun v => bindProjection ty v 0 fun u =>
            widePrim .bitXor u (.scalar sign) fun biased =>
              number .fromWord [biased] fun mag =>
                number .intOfNat [mag] fun value =>
                  number .fromWord [.scalar sign] fun off =>
                    number .intOfNat [off] fun bias => number .isub [value,bias] k
    if code == .instInhabitedUInt32 && args.isEmpty then
      return ← bindRhs (.ctorBox 0 [.scalar 0]) k
    if let some (p,sink,z) := Lists.stream? nm args then
      return ← lowerExprListCps fuel' locals fvars [p.n,p.start,z] fun atoms => do
        let f ← Lists.stream p sink
        bindRhs (.directCall f atoms) k
    -- Keep the existing producer fusion above. A plain left fold uses
    -- the same typed accumulator joins as a for-loop, in reversed order.
    if (← get).allowPartial then
      let worker := forInWorker (lowerExprCps fuel') locals fvars false true
      match code, args with
      | .listFoldl, [ty,elem,g,z,xs] =>
        return ← worker (.list xs) elem ty z g k
      | .stringFoldl, [ty,g,z,xs] =>
        return ← worker (.chars xs) (.const (.mkSimple "Char") []) ty z g k
      | .arrayFoldl, [elem,ty,g,z,xs,lo,hi] =>
        if Lists.number? lo == some 0 && headName hi == "Array.size" &&
            hi.getAppFnArgs.2 == [elem,xs] then
          return ← worker (.array xs false) elem ty z g k
      | _, _ => pure ()
    if let some (n,acc,chunk) := Lists.builder? env nm args then
      return ← lowerExprListCps fuel' locals fvars ([n,acc] ++ chunk.toList) fun atoms => do
        let a ← Lists.helper "append" [0,1] Uplift.appendBody
        let f ← if chunk.isSome then Lists.helper "chunks" [0,1,7] (Uplift.chunkBody · a) [0]
          else Lists.helper "build" [0,1] (Uplift.buildBody · a) [0]
        bindRhs (.directCall f atoms) k
    if let some (x,y) := Lists.appendArgs? nm args then
      let a ← Lists.helper "append" [0,1] Uplift.appendBody
      if let some (l,r) := Lists.appendChain? x then
        return ← lowerExprListCps fuel' locals fvars [l,r,y] fun atoms => do
          let f ← Lists.helper "append3" [0,1,2] (fun _ => Uplift.assocBody a false)
          bindRhs (.directCall f atoms) k
      return ← lowerExprListCps fuel' locals fvars [x,y] fun atoms => bindRhs (.directCall a atoms) k
    match code with
    | .bEqBeq =>
      if let [_,.app (.app (.const cls _) _) (.app (.app (.const mid _) _)
          (.app (.app (.const last _) _) (.app (.const inst _) w))),x,y] := args then
        if cls.toString == "Std.PreorderPackage.toBEq" &&
            mid.toString == "Std.LinearPreorderPackage.toPreorderPackage" &&
            last.toString == "Std.LinearOrderPackage.toLinearPreorderPackage" &&
            inst == .mkStr2 "BitVec" "instLinearOrderPackage" then
          if let some n := staticNat? 16 w then
            if n ≤ 512 then
              return ← lowerExprCps fuel' locals fvars x fun a =>
                lowerExprCps fuel' locals fvars y fun b => Bits.binary n .eq a b k
    | .bneCall =>
      if args.length == 4 then
        let eq := KExpr.mkApps (.const (.mkStr2 "BEq" "beq") []) args
        return ← lowerExprCps fuel' locals fvars eq fun a =>
          bindRhs (.prim .eq a (.scalar 0)) k
    -- A library combinator can take the standard BEq dictionary itself.
    -- Eta-expand only the projection recognized by the saturated fast path.
    -- This avoids constructing the entire linear order package at runtime.
    | .stdPreorderPackageToBEq =>
      if args.length == 2 then
        let dict := KExpr.mkApps (.const nm []) args
        let ty := args[0]!
        if let some (op,_) := standardOp? "BEq.beq" [ty,dict,.bvar 1,.bvar 0] then
          let x ← freshVar
          let y ← freshVar
          let rep := storageRep env ty
          let initLayout : FieldLayout := {
            slots := [x,y].map (·,slotRep rep,false)
            result := .tagged63 }
          let saved ← swapLayout initLayout
          let body ← emitBuiltinCall op [.var x,.var y] fun r => pure (.ret r)
          let layout ← swapLayout saved
          let id := (← get).outFuncs.size
          let fn : AnfFunDecl := {
            name := s!"_beq_{id}", origin := ← reserveLift "beq", params := [(x,.owned),(y,.owned)], signature := layout
            body, nextFreshId := (← get).nextVar + 16 }
          modify fun st => { st with outFuncs := st.outFuncs.push fn }
          return ← bindRhs (.mkPap id 2 []) fun f => bindRhs (.ctorBox 0 [f]) k
    | _ => pure ()
    if let some (num,xs,invert) := fusedNat? env nm args then
      if let (.mulMod,[a,b,y]) := (num,xs) then
        if let some m := constantNat? env 16 y then
          if 2 ≤ m && m < 2^64 then
            let mu := 2^128 / m
            return ← lowerExprListCps fuel' locals fvars [a,b] fun factors =>
              number .mulModBarrett (factors ++ [.scalar m.toUInt64,
                .scalar (mu >>> 64).toUInt64,.scalar mu.toUInt64]) k
      return ← lowerExprListCps fuel' locals fvars xs fun atoms =>
        number num atoms fun a => if invert then bindRhs (.prim .eq a (.scalar 0)) k else k a
    -- Reducing the order dictionary first expands max/min to an ite
    -- that repeats both arguments. Evaluate each argument exactly once.
    if code == .maxCall || code == .minCall then
      if let [.const ty _,.const inst _,a,b] := args then
        let takeMax := code == .maxCall
        let isInt := ty == .mkSimple "Int" && inst == .mkStr2 "Int" (if takeMax then "instMax" else "instMin")
        let isNat := ty == .mkSimple "Nat" &&
          inst == (if takeMax then .mkStr2 "Nat" "instMax" else .mkSimple "instMinNat")
        if isNat || isInt then
          return ← lowerExprCps fuel' locals fvars a fun x =>
            lowerExprCps fuel' locals fvars b fun y =>
            number (if isNat then .le else .ile) [x,y] fun le =>
            joinBranches false k fun next => do
              let left ← next x
              let right ← next y
              return if takeMax then .ifScalar le right left else .ifScalar le left right
    if let some (op,xs) := standardOp? s args then
      -- Sparse exports may omit the primitive dictionary definitions.
      -- Prefer the actual projected implementation whenever available.
      let methods := (← get).methods
      if let some e := reduceProjection? methods (KExpr.mkApps (.const nm []) args) then
        let reduced := normalizeCore methods 12 e
        let (h,ys) := reduced.getAppFnArgs
        if let .const n _ := h then
          if let some prim := lookupBuiltinByName? n then
            if prim.compArity == ys.length then
              if let some a := wordLiteral? prim ys then return ← emitBuiltinCall prim [a] k
              return ← lowerExprListCps fuel' locals fvars ys fun atoms => emitBuiltinCall prim atoms k
      if let some a := wordLiteral? op xs then return ← emitBuiltinCall op [a] k
      return ← lowerExprListCps fuel' locals fvars xs fun atoms => emitBuiltinCall op atoms k
    if let some e := env.reduceApp? nm args then
      return ← lowerExprCps fuel' locals fvars e k
    match code with
    | .idRun =>
      if args.length >= 2 then
        return ← lowerExprCps fuel' locals fvars (betaApps args[1]! (args.drop 2)) k
    | .purePure =>
      if args.length == 4 then
        let idTy := KExpr.const (.mkSimple "Id") [.zero]
        let inst := KExpr.const (.mkStr2 "Id" "instMonad") [.zero]
        let app := KExpr.mkApps (.const (.mkStr2 "Monad" "toApplicative") [.zero,.zero]) [idTy,inst]
        let stdPure := KExpr.mkApps (.const (.mkStr2 "Applicative" "toPure") [.zero,.zero]) [idTy,app]
        if args[0]! == idTy && args[1]! == stdPure then
          return ← lowerExprCps fuel' locals fvars args[3]! k
    | .unitUnit | .pUnitUnit => return ← k (.scalar 0)
    -- Decidable consists of a Boolean and a proof of reflection. Its
    -- computational representation is precisely that Boolean.
    | .decidableIntro =>
      if args.length == 3 then
        return ← lowerExprCps fuel' locals fvars args[1]! k
    | .decidableIsTrue =>
      if args.length == 2 then return ← k (.scalar 1)
    | .decidableIsFalse =>
      if args.length == 2 then return ← k (.scalar 0)
    | .decidableRec | .decidableCasesOn | .decidableRecOn =>
      if args.length ≥ 4 then
        let d := if code == .decidableRec then args[3]! else args[2]!
        let branch := if code == .decidableRec then args[2]! else args[3]!
        return ← lowerExprCps fuel' locals fvars
          (betaApps branch (d :: .sort .zero :: args.drop 4)) k
    | .decidableDecide =>
      if args.length == 2 then
        return ← lowerExprCps fuel' locals fvars args[1]! k
    | .iteCall | .diteCall =>
      if args.length >= 5 then
        let extra := if code == .diteCall then KExpr.sort .zero :: args.drop 5 else args.drop 5
        return ← lowerExprCps fuel' locals fvars args[2]! fun cond => do
          joinBranches (args.length == 5 && (storageRep env args[0]!).wide) k fun k => do
            let yes ← lowerExprCps fuel' locals fvars (betaApps args[3]! extra) k
            let no ← lowerExprCps fuel' locals fvars (betaApps args[4]! extra) k
            return .ifScalar cond yes no
    | .eqNdrec_symm =>
      if args.length >= 6 then
        return ← lowerExprCps fuel' locals fvars (betaApps args[3]! (args.drop 6)) k
    -- The numeric ABI stores neither an Int constructor header nor a
    -- constructor field. Recover the Nat payload before entering a minor.
    | .intRec | .intCasesOn | .intRecOn =>
      if args.length >= 4 then
        let last := code == .intRec
        let major := if last then args[3]! else args[1]!
        let pos := if last then args[1]! else args[2]!
        let neg := if last then args[2]! else args[3]!
        modify fun st => {st with needsRuntime := true}
        return ← lowerExprCps fuel' locals fvars major fun a =>
          joinBranches (args.length == 4 && wordMotive env args[0]!) k fun next => do
            let sign ← freshVar
            let mag ← freshVar
            let pred ← freshVar
            let branch := fun (minor : KExpr) (v : Nat) => do
              let name := KName.mkSimple s!"_int_field_{v}"
              let field := bindVar env v (.const (.mkSimple "Nat") [])
              lowerExprCps fuel' locals ((name,field) :: fvars)
                (betaApps minor (.fvar name :: args.drop 4)) next
            let left ← branch pos mag
            let right ← branch neg pred
            return (Assurance.intRule a sign mag pred left right).code
    | .boolRec | .boolNdrec | .boolCasesOn | .boolRecOn =>
      if args.length >= 4 then
        let last := code == .boolRec || code == .boolNdrec
        let major := if last then args[3]! else args[1]!
        let no := if last then args[1]! else args[2]!
        let yes := if last then args[2]! else args[3]!
        let extra := args.drop 4
        return ← lowerExprCps fuel' locals fvars major fun a =>
          joinBranches (extra.isEmpty && wordMotive env args[0]!) k fun next => do
            let t ← lowerExprCps fuel' locals fvars (betaApps yes extra) next
            let f ← lowerExprCps fuel' locals fvars (betaApps no extra) next
            return (Assurance.boolRule a t f).code
    | .natCasesOn =>
      if args.length >= 4 then
        return ← lowerExprCps fuel' locals fvars args[1]! fun n => do
          joinBranches (args.length == 4 && wordMotive env args[0]!) k fun k => do
            let zero ← lowerExprCps fuel' locals fvars (betaApps args[2]! (args.drop 4)) k
            let pred ← freshVar
            let name := KName.mkSimple s!"_pred_{pred}"
            let body ← lowerExprCps fuel' locals ((name,bindVar env pred (.const (.mkSimple "Nat") [])) :: fvars)
              (betaApps args[3]! (.fvar name :: args.drop 4)) k
            let test ← freshVar
            return (Assurance.natRule n test pred body zero).code
    -- A saturated bind can enter its continuation with the actual
    -- payload. Keep opaque functions and custom dictionaries on their ABI.
    | .optionBind =>
      if let [ty,_,x,g@(.lam ..)] := args then
        return ← lowerExprCps fuel' locals fvars x fun a =>
          atomToVar a fun v => joinBranches false k fun next => do
            let p ← freshVar
            let n := KName.mkSimple s!"_some_{p}"
            let yes ← loadFields [scanned env ty] [p] fun fields =>
              lowerExprCps fuel' locals ([(n,fields.head!)] ++ fvars) (betaApps g [.fvar n]) next
            return .cases v [.mk 0 true [] (← next (.scalar 0)), .mk 1 false [p] yes] none
    | .optionNone =>
      if args.length == 1 then return ← k (.scalar 0)
    | .optionSome | .exceptOk | .exceptError =>
      if args.length == (if code == .optionSome then 2 else 3) then
        let elemTy := if code == .optionSome || code == .exceptError then args[0]! else args[1]!
        return ← lowerExprCps fuel' locals fvars args.getLast! fun a =>
          coerce (scanned env elemTy).store a fun a' =>
            bindRhs (.ctorBox (if code == .exceptError then 0 else 1) [a']) k
    | .optionCasesOn | .optionRec | .optionRecOn | .exceptCasesOn | .exceptRec | .exceptRecOn =>
      let opt := s.startsWith "Option."
      let arity := if opt then 5 else 6
      if args.length >= arity then
        let majorLast := s.endsWith ".rec"
        let major := args[if majorLast then arity-1 else arity-3]!
        let first := if majorLast then arity-3 else arity-2
        let extra := args.drop arity
        return ← lowerExprCps fuel' locals fvars major fun a =>
          atomToVar a fun v => do
            joinBranches (extra.isEmpty && wordMotive env args[arity-4]!) k fun k => do
              let arms ← ([0,1] : List Nat).mapM fun i => do
                let scalar := opt && i == 0
                let xs ← if scalar then pure [] else do pure [← freshVar]
                let elemTy := if opt then args[0]! else if i == 0 then args[0]! else args[1]!
                let ns := xs.map fun x => KName.mkSimple s!"_payload_{x}"
                let arm ← loadFields (xs.map fun _ => scanned env elemTy) xs fun uxs => do
                  let b := betaApps args[first+i]! (ns.map KExpr.fvar ++ extra)
                  lowerExprCps fuel' locals (ns.zip uxs ++ fvars) b k
                return AnfAlt.mk i.toUInt16 scalar xs arm
              return .cases v arms none
    -- Array values have a dynamic packed layout. Convert their sole
    -- logical field before applying a constructor eliminator.
    | .arrayRec | .arrayRecOn | .arrayCasesOn =>
      if args.length >= 4 then
        let a := if code == .arrayRec then args[3]! else args[2]!
        let minor := if code == .arrayRec then args[2]! else args[3]!
        let values := KExpr.mkApps (.const (.mkStr2 "Array" "toList") []) [args[0]!,a]
        return ← lowerExprCps fuel' locals fvars (betaApps minor (values :: args.drop 4)) k
    | .listNil =>
      if args.length == 1 then return ← k (.scalar 0)
    | .listCons =>
      if args.length == 3 then
        let elemTy := args[0]!
        return ← lowerExprListCps fuel' locals fvars (args.drop 1) fun atoms =>
          match atoms with
          | [hd, tl] =>
            coerce (scanned env elemTy).store hd fun hd' =>
              bindRhs (.ctorBox 1 [hd', tl]) k
          | _ => bindRhs (.ctorBox 1 atoms) k
    | .listCasesOn =>
      if args.length >= 5 then
        let elemTy := args[0]!
        return ← lowerExprCps fuel' locals fvars args[2]! fun a =>
          atomToVar a fun v => do
            joinBranches (args.length == 5 && wordMotive env args[1]!) k fun k => do
              let head ← freshVar
              let tail ← freshVar
              let h := KName.mkSimple s!"_head_{head}"
              let t := KName.mkSimple s!"_tail_{tail}"
              let nil ← lowerExprCps fuel' locals fvars (betaApps args[3]! (args.drop 5)) k
              let listTy := KExpr.app (.const (.mkSimple "List") []) elemTy
              let cons ← loadFields [scanned env elemTy, scanned env listTy] [head,tail] fun fields =>
                lowerExprCps fuel' locals ([h,t].zip fields ++ fvars)
                  (betaApps args[4]! (.fvar h :: .fvar t :: args.drop 5)) k
              return .cases v [.mk 0 true [] nil, .mk 1 false [head,tail] cons] none
    | .prodCasesOn =>
      if args.length >= 5 then
        let tyA := args[0]!
        let tyB := args[1]!
        return ← lowerExprCps fuel' locals fvars args[3]! fun a =>
          atomToVar a fun v => do
            let x ← freshVar
            let y ← freshVar
            let fst := KName.mkSimple s!"_fst_{x}"
            let snd := KName.mkSimple s!"_snd_{y}"
            let arm ← loadFields [scanned env tyA, scanned env tyB] [x,y] fun fields =>
              lowerExprCps fuel' locals ([fst,snd].zip fields ++ fvars)
                (betaApps args[4]! (.fvar fst :: .fvar snd :: args.drop 5)) k
            return .cases v [.mk 0 false [x,y] arm] none
    | .prodMk =>
      if args.length == 4 then
        let tyA := args[0]!
        let tyB := args[1]!
        return ← lowerExprListCps fuel' locals fvars (args.drop 2) fun atoms =>
          match atoms with
          | [a, b] =>
            storeArgs [scanned env tyA, scanned env tyB] [a,b] fun boxed =>
              bindRhs (.ctorBox 0 boxed) k
          | _ => bindRhs (.ctorBox 0 atoms) k
    | .prodFst | .prodSnd =>
      if args.length == 3 then
        let projTy := if code == .prodFst then args[0]! else args[1]!
        return ← lowerExprCps fuel' locals fvars args[2]! fun a =>
          atomToVar a fun v =>
            bindProjection (.mkSimple "Prod") v (if code == .prodFst then 0 else 1) fun fieldAtom =>
              coerce (scanned env projTy).load fieldAtom k
    | .arrayModify =>
      if args.length == 4 then
        let elem := args[0]!
        return ← lowerExprListCps fuel' locals fvars ((args.drop 1).take 2) fun atoms => do
          let [a,i] := atoms | throw .fuelExhausted
          emitBuiltinCall .arraySize [a] fun n =>
            number .lt [i,n] fun ok =>
              joinBranches false k fun next => do
                let step ← emitArrayBuiltin elem .arrayGet [a,i] fun x =>
                  atomToVar x fun v => do
                    let key := KName.mkSimple s!"_element_{v}"
                    let fvars := (key,bindVar env v elem) :: fvars
                    lowerExprCps fuel' locals fvars (betaApps args[3]! [.fvar key]) fun y =>
                      emitArrayBuiltin elem .arraySet [a,i,y] next
                return .ifScalar ok step (← next a)
    | .arrayGetD =>
      if args.length == 4 then
        let elem := args[0]!
        return ← lowerExprListCps fuel' locals fvars (args.drop 1) fun atoms => do
          let [a,i,d] := atoms | throw .fuelExhausted
          emitBuiltinCall .arraySize [a] fun n =>
            number .lt [i,n] fun ok =>
              joinBranches (storageRep env elem).wide k fun next => do
                let read ← emitArrayBuiltin elem .arrayGet [a,i] next
                return .ifScalar ok read (← next d)
    | .getElemOptGetElemOpt =>
      if args.length == 7 then
        if let .const ty _ := args[0]!.getAppFnArgs.1 then
          if ty.toString == "ByteArray" && standardByteRead true args[4]! then
            return ← lowerExprCps fuel' locals fvars args[5]! fun a =>
              lowerExprCps fuel' locals fvars args[6]! fun i =>
                emitBuiltinCall .byteArraySize [a] fun n =>
                  bindRhs (.prim .lt i n) fun ok => do
                    let yes ← emitBuiltinCall (.runtime (.bytes .get)) [a,i] fun v =>
                      bindRhs (.ctorBox 1 [v]) k
                    return .ifScalar ok yes (← k (.scalar 0))
    | .getElemOptGetElemBang | .getElemGetElem =>
      let bang := code == .getElemOptGetElemBang
      if let .const ty _ := (args.headD (.sort .zero)).getAppFnArgs.1 then
        if args.length == 8 && ty.toString == "ByteArray" && standardByteRead bang args[4]! then
          let first := if bang then 6 else 5
          return ← lowerExprListCps fuel' locals fvars ((args.drop first).take 2) fun atoms =>
            emitBuiltinCall (.runtime (.bytes .get)) atoms k
        if args.length == 8 && (ty.toString == "Array" ||
            extractHeadConst? args[4]! == some (.mkStr2 "Array" "instGetElemNatLtSize")) then
          let first := if bang then 6 else 5
          return ← lowerExprListCps fuel' locals fvars ((args.drop first).take 2) fun atoms =>
            emitArrayBuiltin args[2]! .arrayGet atoms k
              (if bang && !fastPanic then arrayDefault? env args[2]! args[5]! else none)
    | _ => pure ()
    -- The generated same-constructor eliminator takes a continuation
    -- for every constructor. Expose both wrappers before erasure so
    -- those lambdas beta-reduce inside the selected case.
    -- splitOn is already supported by the bootstrap string runtime.
    if (← get).allowPartial && args.length ≥ 4 && (s.splitOn ".match_on_same_ctor.").length > 1 then
      if let some (.defn _ _ _ body none) := env.findDecl? nm then
        if !exprHasSelfRecCall 64 nm [] 0 body then
          return ← lowerExprCps fuel' locals fvars (betaApps body args) k
    -- A generated constructor eliminator carries a proof of the tag.
    -- Require its actual ctorElim application and lift, and retain a
    -- checked single-arm match on the scrutinee.
    if let .str ctor "elim" := nm then
      if (← get).allowPartial && args.length ≥ 4 then
        if let some cv := env.findCtor? ctor then
          if cv.numParams == 0 then
            if let some (.defn _ _ _ body none) := env.findDecl? nm then
              if let (.const elim _, [_,.lit (.natVal i),obj,_,payload]) :=
                  (betaApps body (args.take 4)).getAppFnArgs then
                if elim == .str cv.induct "ctorElim" && i == cv.cidx && obj == args[1]! then
                  if let (.const (.mkStr2 "PULift" "up") _, [_,arm]) := payload.getAppFnArgs then
                    return ← lowerExprCps fuel' locals fvars obj fun a => atomToVar a fun v => do
                      let vs ← (List.range cv.numFields).mapM fun _ => freshVar
                      let ns := vs.map fun x => KName.mkSimple s!"_elim_{x}"
                      let fs ← fieldBinders cv vs
                      let minor ← loadFields (fieldSlots env cv []) vs fun bs =>
                        lowerExprCps fuel' locals (ns.zip bs ++ fvars)
                          (betaApps arm (ns.map KExpr.fvar ++ args.drop 4)) k
                      return .cases v [.mk i.toUInt16 vs.isEmpty fs minor] none
    if let .str (.str ..) leaf := nm then
      if leaf.startsWith "match_" || leaf.startsWith "_sparseCasesOn_" ||
          (leaf == "casesOn" && code != .boolCasesOn) then
        if let some (.defn _ _ _ body none) := env.findDecl? nm then
          return ← lowerExprCps fuel' locals fvars (betaApps body args) k
    -- Kernel eliminators never inspect a dictionary or the proof argument.
    match code with
    | .quotCall | .quotInd | .quotSound =>
      return ← k (.scalar 0)
    | .quotMk =>
      match args with
      | _ :: _ :: a :: extra =>
        return ← lowerExprCps fuel' locals fvars (KExpr.mkApps a extra) k
      | _ =>
        let idLam : KExpr := .lam (KName.mkSimple "q") (.bvar 0) (.bvar 0)
        return ← lowerExprCps fuel' locals fvars idLam k
    | .quotLift =>
      match args with
      | _ :: _ :: _ :: f :: _h :: q :: extra =>
        return ← lowerExprCps fuel' locals fvars (betaApps f (q :: extra)) k
      | _ :: _ :: _ :: f :: _h :: [] =>
        return ← lowerExprCps fuel' locals fvars f k
      | _ =>
        return ← k (.scalar 0)
    | .accRec | .accNdrec =>
      match args with
      | αTy :: _r :: mot :: introFn :: aArg :: _accPf :: extra =>
        return ← lowerFixpoint fuel' locals fvars αTy mot introFn none (aArg :: extra) k
      | _ => return ← k (.scalar 0)
    | .accRecOn =>
      match args with
      | αTy :: _r :: mot :: aArg :: _accPf :: introFn :: extra =>
        return ← lowerFixpoint fuel' locals fvars αTy mot introFn none (aArg :: extra) k
      | _ => return ← k (.scalar 0)
    | .eqRec | .eqNdrec =>
      match args with
      | _α :: _a :: _mot :: minor :: _b :: _eqPf :: extra =>
        return ← lowerExprCps fuel' locals fvars (betaApps minor extra) k
      | _ => return ← k (.scalar 0)
    | .eqRecOn =>
      match args with
      | _α :: _a :: _mot :: _b :: _eqPf :: minor :: extra =>
        return ← lowerExprCps fuel' locals fvars (betaApps minor extra) k
      | _ => return ← k (.scalar 0)
    | _ => pure ()
    if let some prim := lookupBuiltinByName? nm then
      if (prim matches .listToArray) && args.length == 2 then
        -- A small literal character table needs no intermediate packed
        -- buffer or cons spine. Decode at erasure time in code point order.
        if let (.const op _, [.lit (.strVal text)]) := args[1]!.getAppFnArgs then
          if op == .mkStr2 "String" "toList" && text.utf8ByteSize ≤ 64 &&
              args[0]! == .const (.mkSimple "Char") [] then
            let chars := text.toList.map fun c => AnfAtom.scalar c.toNat.toUInt64
            return ← arrayLiteral args[0]! chars k
        if let some es := listLiteral? [] false args[1]! then
          return ← lowerExprListCps fuel' locals fvars es fun vs =>
            arrayLiteral args[0]! vs k
      let isArrayNs := match nm with | .str (.str .anonymous "Array") _ => true | _ => false
      let (normalArgs, extraArrArgs) :=
        if isArrayNs then
          let xs := args.drop 1
          if code == .arrayGetBang || code == .arrayGetBangInternal then ((xs.drop 1).take 2, xs.drop 3)
          else (xs.take prim.compArity, [])
        else if code == .listToArray || code == .listToArrayAux || code == .listToArrayImpl then (args.drop 1, [])
        else if ["Char.ofNatAux","Char.mk","String.ofByteArray","String.fromUTF8"].contains s then (args.take 1, [])
        else if ["UInt8.ofNatCore", "UInt16.ofNatCore", "UInt32.ofNatCore",
                 "UInt64.ofNatCore", "USize.ofNatCore"].contains s then (args.take 1, [])
        else (args, [])
      let compArgExprs := match prim with
        | .runtime .promoteShared | .runtime .sendLinear | .runtime .recvLinear => args.drop 1  -- implicit type argument
        | .runtime (.bytes _) =>
          let xs := if isArrayNs || code == .listToArray then args.drop 1 else args
          xs.take prim.compArity
        | _ => normalArgs
      if let .runtime (.bytes _) := prim then
        if compArgExprs.length == prim.compArity then
          return ← lowerExprListCps fuel' locals fvars compArgExprs fun atoms => emitBuiltinCall prim atoms k
      else if let .runtime _ := prim then
        if compArgExprs.length != prim.compArity then throw (.unknownConstant nm)
        if let .runtime .promoteShared := prim then
          if args[0]?.any (fun t => (storageRep env t).wide) then
            return ← lowerExprCps fuel' locals fvars compArgExprs[0]! k
        modify fun st => { st with needsRuntime := true }
      if compArgExprs.length == prim.compArity then
        if let some a := wordLiteral? prim compArgExprs then return ← emitBuiltinCall prim [a] k
        let kFin : AnfAtom → EraseM AnfExp :=
          if extraArrArgs.isEmpty then k
          else fun fnAtom =>
            applyClosure (lowerExprListCps fuel' locals fvars) fnAtom args.head? extraArrArgs k
        return ← lowerExprListCps fuel' locals fvars compArgExprs fun atoms =>
          if isArrayNs || (prim matches .listToArray) || (prim matches .listToArrayAux) then
            let elem := args.headD (.sort .zero)
            emitArrayBuiltin elem prim atoms kFin
              (if !fastPanic && code == .arrayGetBang && args.length >= 4 then arrayDefault? env elem args[1]! else none)
          else emitBuiltinCall prim atoms kFin
    match code with
    | .natPred =>
      if let [a] := args then
        return ← lowerExprCps fuel' locals fvars a fun x => number .sub [x,.scalar 1] k
    | .intDecNonneg =>
      if let [a] := args then
        return ← lowerExprCps fuel' locals fvars a fun x => number .ile [.scalar 0,x] k
    | .natPow =>
      if let [a,b] := args then
        let visit := lowerExprCps fuel' locals fvars
        return ← visit a fun x => visit b fun y => natPow x y k
    | .natZero => return ← k (.scalar 0)
    | .natSucc =>
      match args with
      | [nExpr] =>
        return ← lowerExprCps fuel' locals fvars nExpr fun na =>
          bindRule (Assurance.succRule na) k
      | [] =>
        return ← lowerExprCps fuel' locals fvars
          (.lam (.mkSimple "n") (.const (.mkSimple "Nat") [])
            (.app (.const (.mkSimple "Nat.succ") []) (.bvar 0))) k
      | _ => pure ()
    | .boolFalse =>
      if args.isEmpty then return ← k (.scalar 0)
    | .boolTrue =>
      if args.isEmpty then return ← k (.scalar 1)
    | _ => pure ()
    let info := env.symbol nm
    if let some cv := info.ctor then
      -- Int uses the numeric ABI. An unsaturated constructor must take
      -- the same lowering path as its application, never a generic ctorBox.
      if args.isEmpty && cv.induct == .mkSimple "Int" &&
          (nm == .mkStr2 "Int" "ofNat" || nm == .mkStr2 "Int" "negSucc") then
        return ← lowerExprCps fuel' locals fvars
          (.lam (.mkSimple "n") (.const (.mkSimple "Nat") [])
            (.app (.const nm []) (.bvar 0))) k
      if isPropInductive env cv.induct then
        return ← k (.scalar 0)
      let fieldExprs := args.drop cv.numParams
      let ctorMask := (ctorErasureMask env [] cv.type).drop cv.numParams
      -- A generic field can become a proof only after the constructor
      -- parameters are supplied (for example PLift.up applied to Prop).
      -- Preserve the field index and storage ABI in either case.
      let slots := fieldSlots env cv args
      let erasedFieldExprs := (List.range fieldExprs.length).map fun i =>
        if ctorMask[i]?.getD false || slots[i]?.any (fun s => isPropProofType env s.ty)
        then KExpr.sort .zero else fieldExprs[i]!
      let missing := cv.numParams + cv.numFields - args.length
      if missing > 0 then
        -- Eta-expand as one PAP. Evaluate supplied fields once in their
        -- original scope. Missing parameters precede the remaining fields
        -- and are ignored by the saturated constructor, as usual.
        return ← lowerExprListCps fuel' locals fvars erasedFieldExprs fun captured => do
          let sid ← freshSynthId
          let arity := captured.length + missing
          let params ← (List.range arity).mapM (fun _ => freshVar)
          let missingParams := cv.numParams - args.length
          let fields := params.drop missingParams
          let saved ← swapLayout (signatureFor
            ((fields.zip slots).map fun (v,s) => ⟨v,s.ty,s.value⟩) (.adt cv.induct []))
          let body ← if cv.numFields == 0 then pure (Assurance.nullaryRule cv).code
            else storeArgs slots (fields.map AnfAtom.var) fun xs =>
              bindConstructor cv xs (fun a => pure (.ret a))
          let layout ← swapLayout saved
          let idx := (← get).outFuncs.size
          let decl : AnfFunDecl := { name := s!"_ctor_{sid}", origin := ← reserveLift "ctor", signature := layout, params := params.map (·, .owned),
                                     body, nextFreshId := (← get).nextVar + 16 }
          modify fun s => { s with outFuncs := s.outFuncs.push decl }
          -- The dispatcher adapts captures to the typed worker parameters.
          bindRhs (.mkPap idx arity captured) k
      if fieldExprs.length == cv.numFields then
        if cv.numFields == 0 then
          return ← k (Assurance.nullaryAtom cv)
        else
          if !process && erasedFieldExprs.length > 1 then
            let st ← get
            if st.operational.foreignSlots.isEmpty then
              if let some i := FieldOrder.at? st.methods cv.induct cv.numParams erasedFieldExprs then
                return ← lowerExprListCps fuel' locals fvars (FieldOrder.exchange i erasedFieldExprs) fun atoms =>
                  storeArgs slots (FieldOrder.exchange i atoms) fun fields => bindConstructor cv fields k
          return ← lowerExprListCps fuel' locals fvars erasedFieldExprs fun atoms =>
            storeArgs slots atoms fun fields => bindConstructor cv fields k
    -- Both Nat.fold and its tail-recursive replacement visit [0,n)
    -- in ascending order. The middle argument of the callback is Prop.
    if s == "Nat.fold" || s == "Nat.foldTR" then
      if let [ty,n,f@(.lam _ _ (.lam _ _ (.lam ..))),init] := args then
        let step := KExpr.lam .anonymous (.const (.mkSimple "Nat") [])
          (.lam .anonymous (liftBVar 0 1 ty)
            (betaApps (liftBVar 0 2 f) [.bvar 1,.sort .zero,.bvar 0]))
        return ← lowerNatRecFixpoint fuel' locals fvars ty init step n [] k
    if let some rv := info.recursor then
      return ← lowerGeneralRec fuel' locals fvars rv args k
    -- Specialization can retain a closed dictionary even where expanding
    -- its applied method would hide a call from processCallbacks. Only
    -- open process methods that expose a function for a later argument.
    let st ← get
    let expandMethods := (!process || st.allowPartial) && env.symbols.isSome
    let methods := st.methods
    if !st.allowPartial || expandMethods then
      let app := KExpr.mkApps (.const nm []) args
      let projected := if process && expandMethods then methodClosure? methods app
        else reduceProjectionWith? expandMethods methods app
      if let some e := projected then
        return ← lowerExprCps fuel' locals fvars (normalizeCore methods 16 e) k
    -- Apply a transparent alias to its original arguments *before* erasure.
    -- In particular liftM aliases the MonadLiftT projection. Its dictionary
    -- is the first runtime argument, while the projected method can itself
    -- be polymorphic and receive further arguments.
    if !args.isEmpty then
      if let some (.defn _ _ _ (.const target _) none) := info.decl then
        if target != nm then
          return ← lowerConstApp fuel' locals fvars (← resolveCsimp target) args k
    -- Resolve the operational target before forming the key. A worker
    -- is shared only by calls with the same closed values in the same slots.
    let mut selected : Option CompiledFnEntry := none
    -- Closed callbacks may also be specialized at a demand boundary.
    -- No operational overrides or partial definitions are enabled there.
    if (st.allowPartial || st.units.pending.isSome) &&
        !args.isEmpty && (ColdPanic.arity? nm).isNone then
      if let some (.defn _ us ty v none) := info.decl then
        let effect := expandMethods && hasEffectActual methods [] args ty
        let request := WorkerRequest.deferred (staticArgument env methods st.arrays.enabled effect)
        let ⟨slots,read⟩ := request.issue ⟨args,ty,v⟩
        let fixed := WorkerRequest.key slots 0
        -- Recursive CPS code can create a different closed continuation
        -- at each call. Reuse an exact hit, but never start a fresh
        -- specialization of a declaration already being lowered.
        if !fixed.isEmpty then
          if let some hit ← lookupCompiledFn? nm fixed then
            modify fun s => {s with units := {s.units with workerReuses := s.units.workerReuses + 1}}
            selected := some hit
          else if st.active.contains nm then
            modify fun s => {s with units := {s.units with workerDeferrals := s.units.workerDeferrals + 1}}
          else
            let _ ← ensureRequested fuel' nm us read none fixed
            selected ← lookupCompiledFn? nm fixed
    -- Structure accessors are often ordinary unary definitions, even
    -- when general specialization declines a mixed raw/scanned layout.
    -- Only expose a saturated projection of the last argument. All earlier
    -- arguments must erase, so no runtime argument is discarded.
    if !args.isEmpty then
      if let some (.defn _ _ ty val none) := info.decl then
        if let some (name,i) := projectionBody? args.length val then
          let mask := paramErasureMask env ty
          if mask.length == args.length && mask.dropLast.all id && mask.getLast? == some false then
            -- Beta-specializing a callback such as xs.map (·.field)
            -- can leave the receiver under an abstract element binder.
            -- Keep the accessor's explicit type arguments when deciding
            -- whether a generic field needs to be unboxed.
            if let .forallE _ ownerTy _ := resultType env ty args.dropLast then
              if let some field := projectionSlot? env name i args.getLast! ownerTy then
                if field.load != .identity then
                  return ← lowerExprCps fuel' locals fvars args.getLast! fun a =>
                    atomToVar a fun obj =>
                      bindProjection name obj i (coerce field.load · k)
            return ← lowerExprCps fuel' locals fvars (.proj name i args.getLast!) k
    let entry ← match selected with
      | some e => pure (some e)
      | none => lookupCompiledFn? nm []
    if let some entry := entry then
      let compArgs := filterCompArgs entry.eraseMask args
      let (params, result) := callSlots env entry.declTy entry.declTy (args.take entry.eraseMask.length)
      let slots := (entry.eraseMask.zip params).filterMap fun (er,t) => if er then none else some t
      let extra := compArgs.drop entry.compArity
      let actuals := compArgs.take entry.compArity
      let actuals := if (← get).allowPartial then eraseProofActuals env slots actuals else actuals
      return ← lowerExprListCps fuel' locals fvars actuals fun atoms =>
        storeArgs slots atoms fun actuals => do
          if let remaining@(_ :: _) := entry.eraseMask.drop args.length then
            if let some body ← closureAdapter? entry remaining result.ty actuals k then
              return body
          if compArgs.length < entry.compArity then
            return ← bindRhs (.mkPap entry.anfIdx entry.compArity actuals) k
          if !extra.isEmpty then
            return ← bindRhs (.directCall entry.anfIdx actuals) fun fn =>
              applyClosure (lowerExprListCps fuel' locals fvars) fn (some result.ty) extra k
          if result.load == .identity then
            if let some d := (← get).outFuncs[entry.anfIdx]? then
              if d.layout.wideResult && floatKernel 12 d.body &&
                  d.params.all (fun p => d.layout.scalarParams.contains p.1 || d.layout.wide.contains p.1) then
                return ← inlineKernel d.layout k ((d.params.map Prod.fst).zip actuals) d.body
          bindRhs (.directCall entry.anfIdx actuals) (coerce result.load · k)
    match info.decl with
    | none => throw (.unknownConstant nm)
    | some (.thm ..) => k (.scalar 0)
    | some (.indBlock ..) => k (.scalar 0)
    | some (.quotDecl _ _ _ qk) =>
      match qk with
      | .type | .ind | .ctor | .lift => k (.scalar 0)
    | some (.axiomDecl axNm _ _) =>
      if axNm.toString == "Classical.choice" then throw (.noncomputableChoice axNm)
      else if (← get).operational.erasedTheorem axNm then k (.scalar 0)
      else throw (.customAxiom axNm)
    | some (.opaqueDecl opNm _ _ none) =>
      throw (.bodylessOpaque opNm)
    | some (.opaqueDecl opNm lps ty (some val)) =>
      let _ ← ensureRequested fuel' opNm lps (WorkerRequest.original ty val) none []
      lowerConstApp fuel' locals fvars opNm args k
    | some (.defn defNm lps ty val ext?) =>
      let _ ← ensureRequested fuel' defNm lps (WorkerRequest.original ty val) ext? []
      lowerConstApp fuel' locals fvars defNm args k
    | some (.auxRec rv) =>
      lowerGeneralRec fuel' locals fvars rv args k

/-- Lift either an accessibility minor or a saturated Nat recurrence.
    For Nat the zero minor can capture variables independently of the
    step. Register the worker before lowering either branch. -/
def lowerFixpoint : Nat → List LocalBind → List (KName × Binding) → KExpr → KExpr → KExpr →
    Option (KExpr × List KExpr) → List KExpr → (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, locals, fvars, αTy, mot, introFn, natBase, callArgs, k => do
    observeFuel fuel'
    let env := (← get).env
    let sid ← freshSynthId
    let minors := introFn :: natBase.toList.map Prod.fst
    let allLocalCaps := minors.flatMap (collectCapturedLocals 0 locals fvars)
    let rawCaps := dedupCaptures allLocalCaps
    let fvarCaps := dedupFVarCaptures (minors.flatMap (collectCapturedFVars fvars))
    let capVars ← rawCaps.mapM (fun _ => freshVar)
    let fvarCapVars ← fvarCaps.mapM (fun _ => freshVar)
    let xVar ← freshVar
    let extraCount := callArgs.length - 1
    let extraVars ← (List.range extraCount).mapM (fun _ => freshVar)
    let fixFnIdx := (← get).outFuncs.size
    let stem := if natBase.isSome then "_nat_fix" else "_acc_fix"
    let fixName := KName.mkSimple s!"{stem}_const_{sid}"
    let allParamVars := capVars ++ fvarCapVars ++ [xVar] ++ extraVars
    let capBindings := renameBindings (rawCaps.map Prod.snd) capVars
    let fvarBindings := renameBindings (fvarCaps.map Prod.snd) fvarCapVars
    let extras := match natBase with
      | none => bindingsFor env locals fvars extraVars callArgs.tail
      | some (_,types) => (extraVars.zip types).map fun (v,t) => bindVar env v t
    let x := bindVar env xVar αTy
    let indices := if natBase.isSome then [callArgs.head!] else [callArgs.head!, .sort .zero]
    let result := resultType env (betaApps mot indices) callArgs.tail
    let (origin,outer) := (← get).lifts.reserve stem
    let placeholder : AnfFunDecl := {
      name := s!"{stem}_{sid}"
      origin
      params := allParamVars.map (·, .owned)
      signature := signatureFor (capBindings ++ fvarBindings ++ [x] ++ extras) (storageRep env result)
      body := .ret (.scalar 0) }
    let xNm := KName.mkSimple s!"_acc_x_{sid}"
    let extraNms := (List.range extraCount).map fun i => KName.mkSimple s!"_acc_e_{sid}_{i}"
    let capNms := (List.range capVars.length).map fun i => KName.mkSimple s!"_acc_c_{sid}_{i}"
    let fvarCapNms := fvarCaps.map Prod.fst
    let capExprs := (capNms ++ fvarCapNms).map KExpr.fvar
    let self := KExpr.mkApps (.const fixName []) capExprs
    let fixEntry : CompiledFnEntry := {
      constName := fixName
      anfIdx    := fixFnIdx
      eraseMask := List.replicate allParamVars.length false
      compArity := allParamVars.length }
    modify fun s => { s.register fixEntry with lifts := {parent := origin}, outFuncs := s.outFuncs.push placeholder }
    let liftedLocals := buildLiftedLocals allLocalCaps rawCaps capVars
    let fixFVars :=
      (capNms.zip capBindings) ++ (fvarCapNms.zip fvarBindings) ++ [(xNm, x)] ++ (extraNms.zip extras)
    let state := extraNms.map KExpr.fvar
    let expandedBody := match natBase with
      | some (zero,_) =>
        -- The IH is a partial application only in the source term. Every
        -- occurrence already supplies all state arguments on its spine.
        let succ := KExpr.lam .anonymous αTy
          (betaApps (liftBVar 0 1 introFn) [.bvar 0, .app self (.bvar 0)])
        KExpr.mkApps (.const (.mkStr2 "Nat" "casesOn") []) ([mot,.fvar xNm,zero,succ] ++ state)
      | none =>
        let dom := if isErasedParamType env αTy then KExpr.const (.mkSimple "Nat") [] else αTy
        -- A higher-order step may pass its IH to a closure. Keep its
        -- erased proof position even when world mode omits type slots.
        let ih := KExpr.lam (.mkSimple "y") dom
          (.lam (.mkSimple "hy") (.const (.mkSimple "True") []) (.app self (.bvar 1)))
        betaApps introFn ([.fvar xNm, .sort .zero, ih] ++ state)
    let saved ← swapLayout placeholder.layout
    let rawAnfBody ← lowerExprCps fuel' liftedLocals fixFVars expandedBody (fun a => pure (.ret a))
    let optAnfBody := promoteSelfTailCall fixFnIdx rawAnfBody
    let layout ← swapLayout saved
    let nextFresh := (← get).nextVar + 16
    modify fun s => { s with
      lifts := outer
      outFuncs := s.outFuncs.set! fixFnIdx { placeholder with signature := layout, body := optAnfBody, nextFreshId := nextFresh } }
    lowerExprListCps fuel' locals fvars callArgs fun callAtoms => do
      let capAtoms := (rawCaps.map fun (_, v) => AnfAtom.var v.var) ++ (fvarCaps.map fun (_, v) => AnfAtom.var v.var)
      bindRhs (.directCall fixFnIdx (capAtoms ++ callAtoms)) k

def lowerNatRecFixpoint : Nat → List LocalBind → List (KName × Binding) → KExpr → KExpr → KExpr → KExpr → List KExpr →
    (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, locals, fvars, accTy, zMinor, sMinor, major, extra, k => do
    observeFuel fuel'
    -- Keep the loop lexical. Free variables (including the bound) are
    -- already in scope. The IH is a value, even when the motive returns
    -- a function. Apply trailing arguments once, on exit.
    lowerExprCps fuel' locals fvars major fun n =>
      lowerExprCps fuel' locals fvars zMinor fun z => do
        let sid ← freshSynthId
        let i ← freshVar
        let acc ← freshVar
        let test ← freshVar
        let iName := KName.mkSimple s!"_nri_{sid}"
        let aName := KName.mkSimple s!"_nra_{sid}"
        let env := (← get).env
        let ih := bindVar env acc accTy
        let bindings := (iName,bindVar env i (.const (.mkSimple "Nat") [])) :: (aName,ih) :: fvars
        if ih.rep.wide then markWide acc
        let step ← lowerExprCps fuel' locals bindings
          (betaApps sMinor [.fvar iName, .fvar aName]) fun next =>
            number .add [.var i,.scalar 1] fun j =>
              pure (.jmp sid [j,next])
        let done ← if extra.isEmpty then k (.var acc)
          else applyClosure (lowerExprListCps fuel' locals fvars) (.var acc) (some accTy) extra k
        return (Assurance.foldRule ⟨sid,i,acc,test,n,z,step,done⟩).code

def lowerGeneralRec : Nat → List LocalBind → List (KName × Binding) → KRecVal → List KExpr →
    (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, locals, fvars, rv, args, k => do
    observeFuel fuel'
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
    let resultRep := storageRep env (resultType env rv.type args)
    let majorArg := args[majorPos]!
    let extraArgs := args.drop (majorPos + 1)
    let operational := (← get).allowPartial
    let minor := fun (rule : KRecRule) (fields extras : List KExpr) =>
      let term := betaApps rule.rhs (preArgs ++ fields ++ extras)
      if operational then reduceMinor 8 term else term
    if let [rule] := rv.rules then
      if rule.ctor == .mkStr2 "BitVec" "ofFin" && preLen == 3 then
        let field := KExpr.mkApps (.const (.mkStr2 "BitVec" "toFin") []) [args[0]!,majorArg]
        return ← lowerExprCps fuel' locals fvars (minor rule [field] extraArgs) k
    let dummy := fun n => (List.range n).map fun i => KExpr.fvar (KName.mkSimple s!"_chk_f_{i}")
    let dummyExtra := (List.range extraArgs.length).map fun i => KExpr.fvar (KName.mkSimple s!"_chk_e_{i}")
    let isNonRecCases := rv.rules.all fun rule =>
      !exprHasSelfRecCall 64 rv.name preArgs rv.numIndices
        (minor rule (dummy rule.nfields) dummyExtra)
    if isNonRecCases && extraArgs.length == 1 && operational then
      -- An excluded constructor calls exactly the same continuation with
      -- a proof. Compile this branch once, without allocating a closure
      -- or computing a proof at runtime. Other extra arguments follow the
      -- normal call-by-value path below.
      let isDefault := fun (rule : KRecRule) =>
        match (minor rule (dummy rule.nfields) dummyExtra).getAppFnArgs with
        | (fn,[pf]) => fn == dummyExtra[0]! &&
          pf.getAppFnArgs.1 == .const (.mkStr2 "Nat" "ne_of_beq_eq_false") []
        | _ => false
      if rv.rules.any isDefault then
        let sid ← freshSynthId
        return ← lowerExprCps fuel' locals fvars majorArg fun a =>
          atomToVar a fun v => do
            joinBranches (preArgs[rv.numParams]?.any (wordMotive env)) k fun k => do
              let fallback ← lowerExprCps fuel' locals fvars
                (betaApps extraArgs[0]! [.sort .zero]) k
              let arms ← (rv.rules.filter (fun r => !isDefault r)).mapM fun rule => do
                let some cv := env.findCtor? rule.ctor | throw (.illFormedRecursor rv.name)
                let vs ← (List.range rule.nfields).mapM fun _ => freshVar
                let ns := vs.map fun x => KName.mkSimple s!"_minor_{sid}_{x}"
                let rhs := minor rule (ns.map KExpr.fvar) extraArgs
                let fs ← fieldBinders cv vs
                let arm ← loadFields (fieldSlots env cv preArgs) vs fun xs =>
                  lowerExprCps fuel' locals (ns.zip xs ++ fvars) rhs k
                return AnfAlt.mk cv.cidx.toUInt16 (vs.isEmpty) fs arm
              return .cases v arms (some fallback)
    if isNonRecCases then
      -- Inline ALL non-recursive `casesOn`/`cases` directly as flat `AnfExp.cases`:
      -- - tail position (`.ret`) or direct outer join-point jump (`.jmp`): emit flat `.cases` with zero join overhead;
      -- - non-tail position: emit `AnfExp.jp joinId [resVar] contBody (.cases majVar alts none)` instead of
      --   lambda-lifting every non-tail match into a separate captured `_rec_<Name>_<id>` top-level procedure!
      let sid ← freshSynthId
      let resVar ← freshVar
      if resultRep.wide then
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
              let fs ← fieldBinders cv fVars
              let armAnf ← loadFields (fieldSlots env cv preArgs) fVars fun uVars => do
                let extras := bindingsFor env locals fvars extraVars extraArgs
                let armFVars := (fNms.zip uVars) ++ (extraNms.zip extras) ++ fvars
                let rhsApp := minor rule (fNms.map KExpr.fvar) (extraNms.map KExpr.fvar)
                lowerExprCps fuel' locals armFVars rhsApp armCont
              return AnfAlt.mk cv.cidx.toUInt16 (rule.nfields == 0) fs armAnf
            let casesExp := (Assurance.switchRule majVar alts).code
            let boundCases := (extraVars.zip extraAtoms).foldr
              (fun (v, a) body =>
                match a with
                | .var v' => if v == v' then body else .letVal v (.atom (.var v')) body
                | .scalar n => .letVal v (.atom (.scalar n)) body)
              casesExp
            return if needsJp then .jp sid [resVar] contBody boundCases else boundCases
    let sid ← freshSynthId
    let allLocalCaps := preArgs.foldl (fun acc e => acc ++ collectCapturedLocals 0 locals fvars e) []
    let rawCaps := dedupCaptures allLocalCaps
    let fvarCaps := dedupFVarCaptures (preArgs.foldl (fun acc e => acc ++ collectCapturedFVars fvars e) [])
    let capVars ← rawCaps.mapM (fun _ => freshVar)
    let fvarCapVars ← fvarCaps.mapM (fun _ => freshVar)
    let majVar ← freshVar
    let extraVars ← (List.range extraArgs.length).mapM (fun _ => freshVar)
    let recFnIdx := (← get).outFuncs.size
    let allParams := capVars ++ fvarCapVars ++ [majVar] ++ extraVars
    let capBindings := renameBindings (rawCaps.map Prod.snd) capVars
    let fvarBindings := renameBindings (fvarCaps.map Prod.snd) fvarCapVars
    let extras := bindingsFor env locals fvars extraVars extraArgs
    let (origin,outer) := (← get).lifts.reserve "rec"
    let placeholder : AnfFunDecl := {
      name := s!"_rec_{rv.name}_{sid}"
      origin
      params := allParams.map (·, .owned)
      signature := signatureFor (capBindings ++ fvarBindings ++ extras) resultRep
      body := .ret (.scalar 0) }
    let helperNm := KName.mkSimple s!"_rec_self_{sid}"
    let helperEntry : CompiledFnEntry := {
      constName := helperNm, anfIdx := recFnIdx,
      eraseMask := List.replicate allParams.length false, compArity := allParams.length }
    modify fun s => { s.register helperEntry with lifts := {parent := origin}, outFuncs := s.outFuncs.push placeholder }
    let liftedLocals := buildLiftedLocals allLocalCaps rawCaps capVars
    let extraNms := (List.range extraVars.length).map fun i => KName.mkSimple s!"_re_{sid}_{i}"
    let fvarCapNms := fvarCaps.map Prod.fst
    let capNms := (List.range capVars.length).map fun i => KName.mkSimple s!"_rc_{sid}_{i}"
    let baseFVars := (capNms.zip capBindings) ++ (fvarCapNms.zip fvarBindings) ++ (extraNms.zip extras)
    let saved ← swapLayout placeholder.layout
    let alts ← rv.rules.mapM fun rule => do
      let some cv := env.findCtor? rule.ctor | throw (.illFormedRecursor rv.name)
      let fVars ← (List.range rule.nfields).mapM (fun _ => freshVar)
      let fNms := (List.range rule.nfields).map fun i => KName.mkSimple s!"_rf_{sid}_{cv.cidx}_{i}"
      let fs ← fieldBinders cv fVars
      let armAnf ← loadFields (fieldSlots env cv preArgs) fVars fun uVars => do
        let armFVarsFull := (fNms.zip uVars) ++ baseFVars
        let rhsApp := betaApps rule.rhs (preArgs ++ fNms.map KExpr.fvar ++ extraNms.map KExpr.fvar)
        let specializedRhs := rewriteRecSelfCalls 64 rv.name preArgs rv.numIndices helperNm ((capNms ++ fvarCapNms).map KExpr.fvar) rhsApp
        lowerExprCps fuel' liftedLocals armFVarsFull specializedRhs (fun a => pure (.ret a))
      return AnfAlt.mk cv.cidx.toUInt16 (rule.nfields == 0) fs (shareIH recFnIdx [] armAnf)
    let layout ← swapLayout saved
    let nextFresh := (← get).nextVar + 16
    modify fun s => { s with
      lifts := outer
      outFuncs := s.outFuncs.set! recFnIdx {
        placeholder with signature := layout, body := promoteSelfTailCall recFnIdx (Assurance.switchRule majVar alts).code, nextFreshId := nextFresh } }
    lowerExprListCps fuel' locals fvars (majorArg :: extraArgs) fun callAtoms => do
      let capAtoms := (rawCaps.map fun (_, v) => AnfAtom.var v.var) ++ (fvarCaps.map fun (_, v) => AnfAtom.var v.var)
      bindRhs (.directCall recFnIdx (capAtoms ++ callAtoms)) k

private def ensureRequested : Nat → KName → List KName → (WorkerRequest.Part → KExpr) → Option String →
    List (Nat × KExpr) → EraseM Nat
  | 0, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, nm, _lps, read, ext?, staticArgs => do
    observeFuel fuel'
    if let some existing := ← lookupCompiledFn? nm staticArgs then
      return existing.anfIdx
    -- Capture the resolved kernel declaration and ordered, closed
    -- specialization arguments before lifting any part of its body.
    let origin : WorkerOrigin := {
      decl := nm
      -- Binder annotations can contain fresh elaborator names.
      specialization := if staticArgs.isEmpty then 0
        else hash (staticArgs.map fun (i,v) => (i,alphaType v))}
    let startVar := (← get).nextVar
    let request := specKey? (← get) nm staticArgs fuel'
    if let some key := request then
      if let some u := (← get).units.seed[key.first]? then
        if u.requiredFuel ≤ key.fuel && {key with fuel := u.key.fuel} == u.key then
          observeFuel (key.fuel - u.requiredFuel)
          unless staticArgs.isEmpty do
            modify fun s => {s with units := {s.units with workerImports := s.units.workerImports + 1}}
          return ← importWorker u
    -- An exact local hit, recursive deferral or imported unit needs
    -- neither substitution. Keep both reads behind those decisions.
    unless staticArgs.isEmpty do
      modify fun s => {s with units := {s.units with workerBuilds := s.units.workerBuilds + 1}}
    let ty := read .signature
    let val := read .body
    -- When an IO primitive is passed as a value, use its saturated
    -- lowering inside the wrapper too (notably the structured EIO error).
    if (← get).process then
      if let some sym := ext? then
        if sym == "lean_io_getenv" || sym == "lean_io_realpath" then
          if let .forallE x dom _ := ty then
            let op := if sym == "lean_io_getenv" then KName.mkStr2 "IO" "getEnv"
              else .str (.mkStr2 "IO" "FS") "realPath"
            let wrapper := KExpr.lam x dom (.app (.const op []) (.bvar 0))
            return ← ensureRequested fuel' nm _lps (WorkerRequest.original ty wrapper) none staticArgs
    -- The exposed string traversal returns a default for invalid byte
    -- positions. It cannot implement the C wrapper's requested trap.
    let requireTrap := (← get).operational.fastPanic
    if let some sym := ext?.filter (fun sym => !useLeanBody nm sym ||
        (requireTrap && sym == "lean_string_utf8_get_bang")) then
      if let some slot := (← get).operational.foreignSlots.lookup nm then
        if (← get).process && _lps.isEmpty && ForeignAbi.eligible nm sym then
          let some sig := ForeignAbi.signature sym ty | throw (.unregisteredExtern nm sym)
          let ar := sig.args.length
          let params ← (List.range ar).mapM (fun _ => freshVar)
          let saved ← swapLayout (signature (← get).env ty params)
          let body ← foreignBody slot sig ty params
          let layout ← swapLayout saved
          let idx := (← get).outFuncs.size
          let decl : AnfFunDecl := {
            name := nm.toString, origin := some origin, params := params.map (·,.owned), signature := layout,
            body, nextFreshId := (← get).nextVar + 16 }
          let entry : CompiledFnEntry := {
            constName := nm, anfIdx := idx, eraseMask := List.replicate ar false,
            compArity := ar, declTy := ty }
          modify fun s => {s.register entry with outFuncs := s.outFuncs.push decl}
          return idx
      let prim ← if sym == "lean_obj_tag_nat" && nm == .mkSimple "getObjTagNat" &&
          (← get).allowPartial then do
        modify fun st => { st with needsRuntime := true, containsPartialDefs := true }
        pure (BuiltinPrim.runtime .objectTag)
      else
        let some prim := lookupBuiltinExternSym? sym | throw (.unregisteredExtern nm sym)
        pure prim
      let ar := prim.compArity
      let pVars ← (List.range ar).mapM (fun _ => freshVar)
      let saved ← swapLayout (signature (← get).env ty pVars)
      let body ← emitBuiltinCall prim (pVars.map AnfAtom.var) (fun a => pure (.ret a))
      let layout ← swapLayout saved
      -- Conversion primitives can install a loop before this wrapper.
      let fIdx := (← get).outFuncs.size
      let mask := paramErasureMask (← get).env ty
      let decl : AnfFunDecl := {
        name := nm.toString, origin := some origin, params := pVars.map (·, .owned), signature := layout, body, nextFreshId := (← get).nextVar + 16 }
      let entry : CompiledFnEntry := {
        constName := nm, anfIdx := fIdx, eraseMask := mask.take (mask.length), compArity := ar, declTy := ty }
      modify fun s => { s.register entry with outFuncs := s.outFuncs.push decl }
      return ← commitWorker request startVar fIdx
    let env := (← get).env
    let prepared := env.prepareBody ty val
    let prepared := if (← get).allowPartial then prepared else etaNatWF env prepared
    let (paramBinds, bodyCore, result) ← peelTopLambdas env [] ty prepared
    let params := paramBinds.filterMap fun | .runtime x => some x | .erased => none
    let compParamVars := params.map (·.var)
    let eraseMask := paramBinds.map fun | .runtime _ => false | .erased => true
    let fIdx := (← get).outFuncs.size
    let placeholder : AnfFunDecl := {
      name := nm.toString
      origin := some origin
      params := compParamVars.map (·, .owned)
      signature := signatureFor params result
      body := .ret (.scalar 0) }
    let entry : CompiledFnEntry := {
      constName := nm
      anfIdx    := fIdx
      eraseMask
      compArity := compParamVars.length
      staticArgs
      declTy    := ty }
    if let some pending := (← get).units.pending then
      let pending := pending.insert fIdx ⟨nm,paramBinds,bodyCore⟩
      modify fun s => {s.register entry with
        outFuncs := s.outFuncs.push placeholder
        units := {s.units with pending := some pending}}
      return fIdx
    let active := (← get).active
    let outer := (← get).lifts
    modify fun s => { s.register entry with
      active := nm :: active
      lifts := {parent := some origin}, outFuncs := s.outFuncs.push placeholder }
    let saved ← swapLayout placeholder.layout
    -- A partially applied formatter reaches the worker via a closure,
    -- without visiting the saturated application rule.
    let panic := coldPanic (← get) nm
    let bodyCore := if panic then
        (ColdPanic.unformatted? nm _lps ty val).getD bodyCore
      else bodyCore
    let method := if (← get).world && staticArgs.isEmpty then worldWorker? nm compParamVars else none
    let anfBody0 ← if panic && (← get).operational.fastPanic then
      pure (ColdPanic.trap (← freshVar))
    else if let some body := method then body
    else if (← get).process && nm == .mkStr2 "Int" "repr" &&
        compParamVars.length == 1 then
      decimalInt (.var compParamVars[0]!)
        (fun a => pure (.ret a))
    else if (← get).process && nm == .mkStr2 "String" "toInt?" && compParamVars.length == 1 then
      parseIntString (.var compParamVars[0]!) (fun a => pure (.ret a))
    else if (← get).process && nm == .mkStr2 "String" "toNat?" && compParamVars.length == 1 then
      parseDecimal (.var compParamVars[0]!) (fun a => pure (.ret a)) true
    else if let some (op,args) := correction? env bodyCore then
      lowerExprListCps fuel' paramBinds.reverse [] args (fun atoms =>
        number op atoms (fun a => pure (.ret a)))
    else
      lowerExprCps fuel' paramBinds.reverse [] bodyCore (fun a => pure (.ret a))
    let mut anfBody := promoteSelfTailCall fIdx anfBody0
    let layout ← swapLayout saved
    let st ← get
    if st.allowPartial && extractHeadConst? (stripForalls ty) == some (.mkSimple "List") then
      let worker := st.outFuncs.size
      let candidates := match st.fnIndex with
        | none => st.fnTable
        | some t => (t.workers.find? (.mkStr2 "List" "append")).getD []
      if let some body := suffixWorker? fIdx worker st.nextVar candidates anfBody then
        let suffix ← freshVar
        let d := { placeholder with
          name := nm.toString ++ "._suffix", origin := some (origin.child "suffix" 0),
          signature := layout, body,
          params := placeholder.params ++ [(suffix,.owned)], nextFreshId := suffix + 17 }
        modify fun s => { s with outFuncs := s.outFuncs.push d }
        anfBody := .tailCall worker (compParamVars.map AnfAtom.var ++ [.scalar 0])
    let nextFresh := (← get).nextVar + 16
    modify fun s => { s with
      active
      lifts := outer
      outFuncs := s.outFuncs.set! fIdx { placeholder with signature := layout, body := anfBody, nextFreshId := nextFresh } }
    return ← commitWorker request startVar fIdx
end

def ensureWorker (fuel : Nat) (nm : KName) (us : List KName) (ty val : KExpr)
    (ext : Option String) (fixed : List (Nat × KExpr)) : EraseM Nat :=
  ensureRequested fuel nm us (WorkerRequest.original ty val) ext fixed

def ensureDefCompiled (fuel : Nat) (nm : KName) (us : List KName) (ty val : KExpr)
    (ext : Option String) : EraseM Nat :=
  ensureWorker fuel nm us ty val ext []

/-- Install a fresh nullary decision root without entering its synthetic
name into the persistent worker index. Calls in its body reserve headers. -/
def decisionRoot (fuel : Nat) (name : KName) (body : KExpr) : EraseM Nat := do
  let i := (← get).outFuncs.size
  let d : AnfFunDecl := {name := name.toString, params := [], body := .ret (.scalar 0)}
  modify fun s => {s with outFuncs := s.outFuncs.push d}
  let saved ← swapLayout
  let b ← lowerExprCps fuel [] [] body (fun a => pure (.ret a))
  let signature ← swapLayout saved
  modify fun s => {s with
    outFuncs := s.outFuncs.set! i {d with body := b, signature, nextFreshId := s.nextVar + 16}}
  return i

/-- Resume just one pure definition. Recursors and lifted lambdas made
by this body already have ANF, but still await RC and SSA. A failure
discards the whole transition, including any newly reserved headers. -/
def forceWorker (fuel i : Nat) : EraseM Unit := do
  let some pending := (← get).units.pending | throw .fuelExhausted
  let some w := pending[i]? | return
  let some d := (← get).outFuncs[i]? | throw .fuelExhausted
  let outer := (← get).lifts
  modify fun s => {s with
    active := [w.name], lifts := {parent := d.origin}
    units := {s.units with pending := some (pending.erase i)}}
  let saved ← swapLayout d.layout
  let body ← if let some (op,args) := correction? (← get).env w.body then
      lowerExprListCps fuel w.binds.reverse [] args fun atoms =>
        number op atoms (fun a => pure (.ret a))
    else lowerExprCps fuel w.binds.reverse [] w.body (fun a => pure (.ret a))
  let signature ← swapLayout saved
  let ready := {d with body := promoteSelfTailCall i body, signature}
  unless LowerM.CallABI.ofDecl ready == LowerM.CallABI.ofDecl d do
    throw (.invalidDirective w.name "changed suspended call signature")
  modify fun s => {s with
    active := [], lifts := outer, outFuncs := s.outFuncs.set! i {ready with nextFreshId := s.nextVar + 16}}

end EraseM

mutual
/-- Inspect the same constructor sites as tryInsertReuse without building
    a rewritten tree or allocating tokens during borrow inference. -/
private def canInsertReuse (width : Nat) : AnfExp → Bool
  | .letVal _ (.ctorBox _ fs) tail _ => sameSlabClass width fs.length || canInsertReuse width tail
  | .letVal _ _ tail _ => canInsertReuse width tail
  | .ifScalar _ a b => canInsertReuse width a || canInsertReuse width b
  | .jp j _ u b => if reuseInJoin j u b then canInsertReuse width u else canInsertReuse width b
  | .cases _ arms d => reusableArms width arms || (match d with
      | some b => canInsertReuse width b | none => false)
  | _ => false

private def reusableArms (width : Nat) : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: rest => canInsertReuse width b || reusableArms width rest
end

private def ownedAtoms (xs : List AnfAtom) : List Nat :=
  xs.filterMap fun | .var x => some x | .scalar _ => none

private def ownedCall (ds : Array AnfFunDecl) (f : Nat) (xs : List AnfAtom) : List Nat :=
  match ds[f]? with
  | none => ownedAtoms xs
  | some d => (d.params.zip xs).filterMap fun
    | ((_,.owned),.var x) => some x
    | _ => none

/-- A projected number consumed immediately can be lent from the
    caller. Perceus still retains the numeric argument at its use, so
    a boxed natural takes the ordinary owning fallback. Do not extend
    the field loan across another binding or into a continuation. -/
private def numericLoan (x : Nat) : AnfExp → Bool
  | .letVal y (.runtimeCall (.numeric op) args) body _ =>
    op != .fromWord && args.length == op.arity && args.contains (.var x) &&
      (x == y || !expMentionsVar x body)
  | _ => false

private def ownedRhs (ds : Array AnfFunDecl) : AnfRhs → List Nat
  | .atom a | .arrayReplicate _ a => ownedAtoms [a]
  | .runtimeCall .objectTag _ => []
  | .runtimeCall (.flat _ op) xs => if op.consumes then ownedAtoms (xs.take 1) else []
  | .runtimeCall (.bytes op) xs => if op.consumes then ownedAtoms (xs.take 1) else []
  | .returnFields _ xs | .papData _ _ _ xs
  | .ctorBox _ xs | .reuseCtor _ _ xs | .mkPap _ _ xs | .mkArray xs
  | .runtimeCall _ xs => ownedAtoms xs
  | .dispatch _ fn xs | .applyN fn xs => ownedAtoms (fn :: xs)
  | .directCall f xs => ownedCall ds f xs
  | .arraySwapCow a .. => [a]
  | .arraySetCow a _ v | .arrayPushCow a v => a :: ownedAtoms [v]
  | .readResult .. | .arrayGet .. | .arrayLen .. | .arrayReserve .. | .prim .. | .projField .. => []

mutual
/-- Compute all owned uses together, removing bound variables on the
    return path. An escaping reference needs its parent. A raw
    field is copied by value and never transfers a reference. -/
private def ownedUses (ds : Array AnfFunDecl) (rawReads : List AnfVar) : AnfExp → List Nat
  | .ret a => ownedAtoms [a]
  | .tailCall f xs => ownedCall ds f xs
  | .jmp _ xs => ownedAtoms xs
  | .letVal v rhs b _ =>
    let rest := ownedUses ds rawReads b
    let outer := rest.filter (· != v)
    match rhs with
    | .projField obj _ =>
      if rest.contains v && !rawReads.contains v && !numericLoan v b then obj :: outer else outer
    | _ => ownedRhs ds rhs ++ outer
  | .ifScalar _ t f => ownedUses ds rawReads t ++ ownedUses ds rawReads f
  | .jp _ ps j b => (ownedUses ds rawReads j).filter (fun x => !ps.contains x) ++ ownedUses ds rawReads b
  | .reset r s _ vs b => s :: (ownedUses ds rawReads b).filter (fun x => x != r && !vs.contains x)
  | .dup _ b | .drop _ b | .dropReuse _ b => ownedUses ds rawReads b
  | .cases s as d => ownedArms ds rawReads s as ++ (match d with
      | some b => ownedUses ds rawReads b | none => [])

private def ownedArms (ds : Array AnfFunDecl) (rawReads : List AnfVar) (s : Nat) : List AnfAlt → List Nat
  | [] => []
  | .mk _ scalar vs b :: rest =>
    -- A constructor field passed to a consuming continuation must be
    -- transferable. Keeping its parent borrowed across the continuation
    -- pins a reference and forces a copy on every subsequent COW update.
    let consumed := ownedUses ds rawReads b
    let uses := consumed.filter (fun x => !vs.contains x) ++ ownedArms ds rawReads s rest
    if !scalar && !vs.isEmpty && !expMentionsVar s b &&
        (vs.any consumed.contains || canInsertReuse vs.length b || vs.any (fun v => RecordUpdate.mutates v b))
    then s :: uses else uses
end

/-- #tooth. Consuming a field needs the parent. Scalar peeks and
    constructor-width mismatches must not cause an ownership promotion. -/
theorem tooth_ownedUses :
    let field := fun b => AnfExp.letVal 1 (.projField 0 0) b
    let alloc := AnfExp.letVal 3 (.ctorBox 0 [.scalar 0]) (.ret (.var 3))
    let nested := AnfExp.cases 2 [.mk 0 true [] alloc] none
    ownedUses #[] [] (field (.ret (.var 1))) = [0] ∧
    ownedUses #[] [] (field (.letVal 2 (.prim .sub (.var 1) (.scalar 1)) (.ret (.var 2)))) = [] ∧
    canInsertReuse 1 nested = true ∧ canInsertReuse 2 nested = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem continuation_consumes_payload :
    let b := AnfExp.letVal 4 (.applyN (.var 0) [.var 3]) (.ret (.var 4))
    (ownedUses #[] [] (.cases 1 [.mk 0 false [3] b] none)).contains 1 = true := rfl

/-- A closed read-only case expression can keep its scrutinee on loan.
    Perceus duplicates the one selected field at its eventual return.
    Consuming an entire box before knowing which edge is selected can
    acquire every sibling and then release all but one. Allow only
    primitive tests and numeric operations before returning a field,
    the original scrutinee, or an immediate. Keep prior ABI constraints. -/
private def selectsOnly (parent : Nat) (fields : List Nat) : AnfExp → Bool
  | .ret (.var x) => x == parent || fields.contains x
  | .ret (.scalar _) => true
  | .letVal x (.runtimeCall (.numeric _) _) b _ | .letVal x (.prim ..) b _ =>
    x != parent && !fields.contains x && selectsOnly parent fields b
  | .ifScalar _ t e => selectsOnly parent fields t && selectsOnly parent fields e
  | _ => false

private def choiceParent? : AnfExp → Option Nat
  | .cases x arms none => do
    guard (arms.all fun | .mk _ _ vs b => selectsOnly x vs b)
    let fieldChoices := arms.foldl (fun n arm => match arm with
      | .mk _ false vs b => n + (vs.filter (fun v => expMentionsVar v b)).length
      | _ => n) 0
    guard (1 < fieldChoices)
    return x
  | _ => none

namespace TraversalLoan

/- A top-level join often repeats the complete function after one list
or tree step. Join arguments currently transfer ownership. A self-tail
call can instead reborrow the next cursor from the original caller,
including across arbitrarily many iterations. -/

private structure Route where
  self : Nat
  label : Nat
  cursor : AnfVar
  params : List (AnfVar × BorrowMode)

/-- Every borrowed argument on a back edge is either invariant or a
    direct field of the borrowed cursor. A computed key can still change
    if it is passed by ownership. In particular, no fresh local owner
    needs to be kept across a back edge, which would break tail recursion. -/
private def Route.follows (r : Route) (fields : List AnfVar) (xs : List AnfAtom) : Bool :=
  r.params.length == xs.length && (r.params.zip xs).all fun ((x,mode),a) =>
    if x == r.cursor then (atomVarOpt a).any fields.contains
    else mode == .owned || a == .var x

mutual
private def expose (r : Route) (fields : List AnfVar) : AnfExp → Option AnfExp
  | .letVal x rhs b rep => do
    let ok : Bool := match rhs with
      | .runtimeCall (.numeric _) _ | .prim .. | .projField .. | .returnFields ..
      | .readResult .. | .ctorBox .. | .directCall .. => true
      | _ => false
    guard ok
    return .letVal x rhs (← expose r fields b) rep
  | .cases x arms none => do return .cases x (← exposeArms r fields arms) none
  | .ifScalar c a b => do return .ifScalar c (← expose r fields a) (← expose r fields b)
  | .jmp k xs => do
    guard (k == r.label && r.follows fields xs)
    return .tailCall r.self xs
  | .ret a => some (.ret a)
  | _ => none
private def exposeArms (r : Route) (fields : List AnfVar) : List AnfAlt → Option (List AnfAlt)
  | [] => some []
  | .mk t a vs b :: rest => do
    return .mk t a vs (← expose r fields b) :: (← exposeArms r fields rest)
end

mutual
/-- A traversal that consumes the entire spine can release each cell as
    it goes. Keep that behavior unless a populated cursor also admits an
    early exit, where sharing with the original owner may pay off. -/
private def canStop : AnfExp → Bool
  | .letVal _ _ k _ => canStop k
  | .ifScalar _ l r => canStop l || canStop r
  | .cases _ arms none => canStopArms arms
  | .ret _ => true
  | _ => false
private def canStopArms : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: rest => canStop b || canStopArms rest
end

/-- Require exact equality of the two normalized declarations, including
    operands, branch order and representations. NoShadowDecl plus the
    capture check excludes a recursive join referring back to a fixed
    outer parameter. Rebuilding the loop preserves the other modes. -/
def recover? (d : AnfFunDecl) (self : Nat) : Option AnfFunDecl := do
  let .jp j ps loop entry := d.body | none
  let .cases .. := entry | none
  let .cases .. := loop | none
  guard (ps.length == d.params.length && ps.length ≤ 16)
  guard (Inline.size entry ≤ 320 && Inline.size loop ≤ 320)
  guard (jumpsTo j loop && jumpsTo j entry && NoShadowDecl d)
  guard (!d.params.any fun q => expMentionsVar q.1 loop)
  let layout := d.layout
  guard (layout.wide.isEmpty && layout.rawReads.isEmpty && layout.rawCounts.isEmpty)
  let f := freshenDecl {d with body := entry}
  let g := freshenDecl {d with body := loop, params := ps.zip (d.params.map Prod.snd)}
  let _ ← UnitLower.sameDecl f g
  let .cases v arms none := f.body | none
  guard (f.params.any (·.1 == v) && f.signature.rep v == .scannedPtr 0)
  guard (arms.any fun | .mk _ false fs b => fs.length ≥ 2 && canStop b | _ => false)
  let r : Route := ⟨self,j,v,f.params⟩
  let branches ← arms.mapM fun | .mk tag scalar fs b => do
    guard (!scalar || fs.isEmpty)
    return AnfAlt.mk tag scalar fs (← expose r fs b)
  return {f with
    body := .cases v branches none
    params := f.params.map fun (x,m) => (x,if x == v then .borrowed else m)}

/-- After mode inference but before RC insertion, so ordinary argument
    handling pins the owner through a call and retains any escaping field.
    Preserve mandatory entry ownership and all defunctionalization seeds. -/
def run (original m : AnfModule) (keepOwned own : Bool) : AnfModule :=
  let initial := original.funcs.toArray
  {m with funcs := m.funcs.zipIdx.map fun (d,i) => Id.run do
    if own && i == m.entryFunc then return d
    let some worker := recover? d i | return d
    if keepOwned then
      let some seed := initial[i]? | return d
      if seed.params.length != worker.params.length then return d
      if (seed.params.zip worker.params).any (fun ((_,m),(_,n)) =>
        m == .owned && n == .borrowed) then return d
    return worker}

end TraversalLoan

def promoteOwned (table : Array AnfFunDecl) (d : AnfFunDecl) : AnfFunDecl :=
  let uses := ownedUses table d.layout.rawReads d.body
  let loan := choiceParent? d.body
  {d with params := d.params.map fun (v,mode) =>
    (v, if mode == .owned || (loan != some v && uses.contains v) then .owned else .borrowed)}

private def promoteStub (a : LowerM.CallTable) (_ : Unit) (d : AnfFunDecl) :=
  promoteOwned a.stubs d

private abbrev Round := Array (Option (UnitLower.Saved promoteStub))

structure LowerStore extends UnitLower.Store where
  private rounds : Array Round := #[]
  borrowHits : Nat := 0
  prunedSize : Nat := 0

/-- Cached modes are proposals for a specific fixed-point iteration. Check
the incoming ABI vector as well as the declaration. This prevents one
caller adding an ownership constraint from making another borrow stale. -/
private def borrowRound (old : Round) (keep : String → Bool) (ds : List AnfFunDecl) :
    List AnfFunDecl × Round × Nat := Id.run do
  let calls := (UnitLower.shareTable old (LowerM.CallTable.make ds)).val
  let table := calls.stubs
  let mut hits := 0
  let mut rows : Round := #[]
  let mut out := #[]
  for d in ds do
    if keep d.name then
      let hit := old[rows.size]?.join.bind (·.get? calls () d)
      if hit.isSome then hits := hits + 1
      let x := match hit with
        | some saved => saved
        | none => ⟨promoteOwned table d,rfl⟩
      rows := rows.push (some ⟨d,(),calls,x.val,x.property⟩)
      out := out.push x.val
    else
      rows := rows.push none
      out := out.push (promoteOwned table d)
  return (out.toList,rows,hits)

/-- Uncached rounds need only revisit callers of declarations whose
modes changed. Read the same input table for the entire round, then
commit its promotions together. Direct and tail calls are the only
places where ownedUses consults another function. -/
private def borrowFrontier (ds : Array AnfFunDecl) (bound : Nat) : List AnfFunDecl := Id.run do
  let mut callers : Array (List Nat) := Array.replicate ds.size []
  for i in [:ds.size] do
    for f in Inline.edges ds[i]!.body do
      if f < ds.size then callers := callers.modify f (i :: ·)
  return (loop callers bound ds (List.range ds.size)).toList
where
  loop (callers : Array (List Nat)) : Nat → Array AnfFunDecl → List Nat → Array AnfFunDecl
    | 0, table, _ | _, table, [] => table
    | k+1, table, work => Id.run do
      let mut changed := #[]
      for i in work do
        let d := table[i]!
        if d.params.any (fun p => p.2 == .borrowed) then
          let next := promoteOwned table d
          if d.params != next.params then changed := changed.push (i,next)
      if changed.isEmpty then return table
      let mut seen := Array.replicate table.size false
      let mut work := []
      let mut table := table
      for (i,d) in changed do
        table := table.set! i d
        for caller in callers[i]! do
          if !seen[caller]! then
            seen := seen.set! caller true
            work := caller :: work
      return loop callers k table work

/-- Least fixed point over the call graph, including mutually recursive
    functions. Each changing round promotes at least one parameter. -/
private def inferBorrowUnits (old : LowerStore) (keep : String → Bool) (m : AnfModule)
    (keepOwned ownEntry : Bool) : AnfModule × Array Round × Nat :=
  let init := if keepOwned then m.funcs else m.funcs.map fun d => { d with params := d.params.map fun p => (p.1, .borrowed) }
  let init := if ownEntry then init.modify m.entryFunc fun d =>
      { d with params := d.params.map fun p => (p.1, .owned) }
    else init
  let bound := init.foldl (fun n d => n + d.params.length) 0
  if init.length > 128 && !init.any (fun d => keep d.name) then
    ({m with funcs := borrowFrontier init.toArray bound},#[],0)
  else
  let (ds,rounds,hits) := loop bound init #[] 0
  ({m with funcs := ds},rounds,hits)
where
  loop : Nat → List AnfFunDecl → Array Round → Nat → List AnfFunDecl × Array Round × Nat
    | 0, ds, rounds, hits => (ds,rounds,hits)
    | n+1, ds, rounds, hits =>
      let (next,row,count) := borrowRound (old.rounds[rounds.size]?.getD #[]) keep ds
      let rs := rounds.push row
      if next.map (·.params) == ds.map (·.params) then (ds,rs,hits+count)
      else loop n next rs (hits+count)

def inferBorrowsModule (m : AnfModule) (keepOwned := false) (ownEntry := false) : AnfModule :=
  let init := if keepOwned then m.funcs else m.funcs.map fun d => { d with params := d.params.map fun p => (p.1, .borrowed) }
  let init := if ownEntry then init.modify m.entryFunc fun d =>
      { d with params := d.params.map fun p => (p.1, .owned) }
    else init
  let bound := init.foldl (fun n d => n + d.params.length) 0
  { m with funcs := loop bound init }
where
  loop : Nat → List AnfFunDecl → List AnfFunDecl
    | 0, ds => ds
    | n+1, ds =>
      let next := ds.map (promoteOwned ds.toArray)
      if next.map (·.params) == ds.map (·.params) then ds else loop n next

/-- #tooth Reading an unscanned word keeps the parent borrowed. The
    identical projection of a reference still transfers ownership. -/
theorem tooth_raw_projection :
    let read := fun (raw : List AnfVar) => AnfFunDecl.mk "field" [(0,.owned)]
      (.letVal 1 (.projField 0 0) (.ret (.var 1))) 2 (.reads raw) none
    let modes := (inferBorrowsModule ⟨[read [1], read []], 0⟩).funcs.map (·.params)
    modes = [[(0,.borrowed)], [(0,.owned)]] := by decide +kernel

/-- Borrow inference + Perceus precise RC elaboration (`perceusElabExp` now natively handles
    borrowed-parameter field elision, mixed owned/borrowed calls, tail-call borrow demotion,
    and join-point capture preservation in a single pass). -/
private def compileWithBorrows (packed : AnfModule) : AnfModule :=
  perceusCompileModule (inferBorrowsModule packed) (eraseScalarRc := true)

/-- Keep the linked runtime shared. All user procedures pass through the
    same region lowering and demand analysis, including recursive callees. -/
def checkedMiddleEndFrom := Sinter.Core.RegionLower.middle

def checkedMiddleEnd := checkedMiddleEndFrom 0

theorem checkedMiddleEndFrom_eval (rtCount : Nat) (src : SinterModule) (args : List UInt64)
    (mem : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k (checkedMiddleEndFrom rtCount src) args mem = some o) ↔
    (∃ k, evalModule k src args mem = some o) :=
  Sinter.Core.RegionLower.middle_eval rtCount src args mem o

theorem checkedMiddleEnd_eval (src : SinterModule) (args : List UInt64)
    (mem : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k (checkedMiddleEnd src) args mem = some o) ↔
    (∃ k, evalModule k src args mem = some o) :=
  checkedMiddleEndFrom_eval 0 src args mem o

theorem checkedMiddleEndFrom_wf (k : Nat) {m : SinterModule} (wf : checkModuleWf m = true) :
    checkModuleWf (checkedMiddleEndFrom k m) = true := Sinter.Core.RegionLower.middle_wf k wf

/-- The CLI carries the analysis of unchanged procedures into both native
    emitters and replay. Rewrites always get new rows for the new slab. -/
structure PreparedMiddle (start : Nat) (src : SinterModule) where
  ir : SinterModule
  cache : Sinter.Backend.ModuleReplay ir
  exact : ir = checkedMiddleEndFrom start src

open Sinter.Backend in
def prepareMiddle (start : Nat) (src : SinterModule) : PreparedMiddle start src :=
  let ir := checkedMiddleEndFrom start src
  ⟨ir,prepareReplay ir,rfl⟩

section
open Sinter.Opt

private def Keeps (k : Nat) (m n : SinterModule) :=
  m.funcs.size = n.funcs.size ∧
  ∀ i (hi : i < m.funcs.size) (hj : i < n.funcs.size), i < k → n.funcs[i] = m.funcs[i]

private theorem Keeps.trans {k : Nat} {m n p : SinterModule} (a : Keeps k m n) (b : Keeps k n p) :
    Keeps k m p :=
  ⟨a.1.trans b.1,fun i hi hj h => (b.2 i (a.1 ▸ hi) hj h).trans (a.2 i hi (a.1 ▸ hi) h)⟩

private theorem keeps_map (k : Nat) (m : SinterModule) (pass : SinterFunc → SinterFunc) :
    Keeps k m (mapFrom k pass m) := by
  refine ⟨(mapFrom_size ..).symm,fun i hi hj h => ?_⟩
  rw [mapFrom_get _ _ _ i hi hj,ite_eq_left h]

theorem prepared_prefix {k : Nat} {src : SinterModule} (p : PreparedMiddle k src) :
    src.funcs.size = p.ir.funcs.size ∧
    ∀ i (hi : i < src.funcs.size) (hj : i < p.ir.funcs.size), i < k → p.ir.funcs[i] = src.funcs[i] := by
  change Keeps k src p.ir
  rw [p.exact]
  exact (keeps_map k src Sinter.Core.RegionLower.lower).trans (keeps_map k _ Dce.published)

end

/-- Full pipeline: validate all `@[csimp]` theorems in `env`, compile `entryConst` (and its
    reachable computational cone) to pure ANF, replay specialization, unbox, contify and lift monoid workers, then
    insert RC. Return the specialized pure ANF and its RC version. -/
def compileKernelToAnf (env : KEnv) (entryConst : KName) (fuel : Nat := 256)
    (withRuntime : Bool := true) :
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
  let (entryIdx, st) ← act.run { env, csimpMap := indexAliases csimpMap }
  if !withRuntime && st.needsRuntime then throw .runtimeRequired
  let pureMod   : AnfModule := { funcs := st.outFuncs.toList.map AnfFunDecl.closeSlots, entryFunc := entryIdx }
  return Sinter.Frontend.Specialize.compileAnf pureMod

/-- Full end-to-end compilation from a typed `KEnv` directly to a standalone `SinterModule`
    (`KEnv → ANF-Perceus → SinterSSA`)! -/
def compileKernelToMachSsa (env : KEnv) (entryConst : KName)
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256) :
    Except EraseError SinterModule := do
  let (opt, rcMod) ← compileKernelToAnf env entryConst fuel (runtimeFuncs.size > runtimeTransferIdx.toNat)
  -- Preserve the exact pure/RC pair used by ApexCorrectness. Runtime
  -- compilation can infer borrowing on the specialized program.
  let rc := if runtimeFuncs.size >= 7 then compileWithBorrows opt else rcMod
  return checkedMiddleEnd (Tmc.lower rc runtimeFuncs)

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

/-- Erase all exports together, compiling a reachable declaration only once. -/
def eraseRecording (units : EraseUnits) (env : CompileEnv) (entries : List (String × KName)) (fuel : Nat)
    (hasRuntime allowPartial : Bool) (operational : OpLookup) (csimpMap : List (KName × KName))
    (process : Bool := false) (discover : Bool := false) (schedule : UnitLower.Schedule := {}) :
    Except EraseError (AnfModule × List (String × Nat) × Bool × EraseUnits) := do
  let one : String × KName → EraseM (String × Nat) :=
    fun (sym, rawNm) => do
      let tgt ← EraseM.resolveCsimp rawNm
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
  -- Each successful root commits its workers. EraseM.tryCatch restores
  -- the previous state on failure, including recursive placeholders.
  let act : EraseM (List (String × Nat)) := if !discover then entries.mapM one else
    entries.filterMapM fun e => try
      let result ← one e
      if !hasRuntime && (← get).needsRuntime then throw .runtimeRequired
      pure (some result)
    catch _ => pure none
  let privateArrays := !discover && csimpMap.isEmpty && entries.all fun (_,n) =>
    match env.findDecl? n with
    | some (.defn _ _ ty ..) => scalarInterface env ty
    | _ => false
  let initial : EraseSt := {
    units := {units with remaining := if units.symbols.names.isEmpty then 0 else fuel}
    env, csimpMap := indexAliases csimpMap, allowPartial, operational, world := true, process
    wideNames := some {}
    arrays := {enabled := hasRuntime && !process
               blocked := if privateArrays then [] else [.mkSimple "Nat"]} }
  let (exports, first) ← act.run initial
  -- A later worker may expose a generic operation on an earlier array.
  -- Replay from the same roots with those layouts excluded before RC.
  let p := first.arrays
  let (anfExports, st) ← if p.used.any (fun n => p.generic || p.blocked.contains n) then
      act.run {initial with arrays := {enabled := !p.generic, blocked := p.blocked}}
    else pure (exports, first)
  if st.needsRuntime && !hasRuntime then throw .runtimeRequired
  let firstIdx := match anfExports.head? with | some (_, i) => i | none => 0
  let pureMod   : AnfModule := { funcs := schedule.map AnfFunDecl.closeSlots st.outFuncs.toList, entryFunc := firstIdx }
  return (pureMod, anfExports, st.containsPartialDefs, st.units)

def eraseEntriesWith (env : CompileEnv) (entries : List (String × KName)) (fuel : Nat)
    (hasRuntime allowPartial : Bool) (operational : OpLookup) (csimpMap : List (KName × KName))
    (process : Bool := false) (discover : Bool := false) :
    Except EraseError (AnfModule × List (String × Nat) × Bool) := do
  let (m,es,used,_) ← eraseRecording {} env entries fuel hasRuntime allowPartial operational csimpMap process discover
  return (m,es,used)

/-- After adapter lowering, a surviving result worker may have moved
    independently of its boxing adapter. Relocate the reference only if
    its target survived. The arm layout still describes the same worker. -/
def compactAnnotations (plan : Prune.Plan) (ds : List AnfFunDecl) : List AnfFunDecl :=
  (Prune.table plan ds).map fun d =>
    match d.signature.returns with
    | some shape =>
      let boxedEntry := shape.boxedEntry.bind fun i =>
        if plan.has i then some (plan.slot i) else none
      {d with signature := {d.signature with returns := some {shape with boxedEntry}}}
    | none => d

/-- An open apply can prevent ANF compaction even after losing the last
call to a lifted helper. At SSA the PAP tags are already data. Keep the
entire runtime, dispatchers, exports and every referenced ANF slot, then
let the checked linker follow any additional machine calls. Reindex the
published annotations only. Resident rows retain their original keys. -/
private def compactLifted? (schedule : UnitLower.Schedule) (rt : Nat)
    (a : ExecutableArtifact) : Option ExecutableArtifact := do
  let n := a.summaries.length
  guard (rt + n ≤ a.ssa.funcs.size && a.origins.size == n && a.managed.length == n)
  let mut keep := Array.replicate n false
  for (d,i) in a.summaries.zipIdx do
    if !d.name.startsWith "_lam_" then keep := keep.set! i true
    for f in Inline.edges d.body do
      if f < n then keep := keep.set! f true
  guard (keep.contains false)
  let roots := (List.range a.ssa.funcs.size).filter fun i =>
    i < rt || keep[i-rt]?.getD true
  let p ← Sinter.Opt.pruneWith schedule.map a.ssa.funcs.size (a.exports.map Prod.snd ++ roots) a.ssa
  guard (p.ir.funcs.size < a.ssa.funcs.size)
  let exports ← a.exports.mapM fun (name,i) => do return (name,← p.relocate? i)
  let ids := p.oldIds.filterMap fun i =>
    if rt ≤ i.toNat && i.toNat < rt+n then some (i.toNat - rt) else none
  let slots := (p.newIds.extract rt (rt+n)).map fun i => i.toNat - rt
  let plan : Prune.Plan := ⟨ids,slots⟩
  guard (ids.all fun i => i < n && plan.has i)
  return {a with ssa := p.ir, exports, summaries := compactAnnotations plan a.summaries,
                 managed := compactAnnotations plan a.managed, origins := ids.map fun i => a.origins[i]!}

-- Keep the module-wide identity scan out of the row closure. The native
-- compiler can otherwise repeat the analysis for every call to the edit.
@[noinline] private def editRows (schedule : UnitLower.Schedule)
    (edit : AnfFunDecl → AnfExp) (ds : List AnfFunDecl) :=
  schedule.map (fun d => freshenDecl {d with body := edit d}) ds

/-- A process receives data, unlike an open library which may receive
    a callback naming an arbitrary slot. No new slots are exposed to
    library callers. The proof is about pure ANF evaluation on the
    admitted inputs, independently of native process effects. -/
structure ProcessPlan (m : AnfModule) where
  out : AnfModule
  sound : ∀ xs, Structured.processArgs xs → ∀ v,
    (∃ i, evalPureModule i m xs = some v) ↔ (∃ i, evalPureModule i out xs = some v)

private def processRound? (m : AnfModule) (l : Sinter.Perceus.Specialize.Limits) :
    Option (ProcessPlan m) := do
  -- Leave ordinary specializations alone. An argv element passed into
  -- an indirect fold is enough to defeat the open-ABI analysis globally.
  guard (PrivateSlots.infer id m.funcs m.entryFunc 32 (Array.replicate m.funcs.length [])).isNone
  let pick := fun (w : Sinter.Perceus.Specialize.Key) =>
    w.arity ≤ 5 || w.pattern.any (fun x => x matches .pap ..)
  if safe : PrivateSlots.dataSafe m.funcs then
    match hd : m.funcs[m.entryFunc]? with
    | none => none
    | some _ =>
      let b ← Sinter.Perceus.Specialize.Hybrid.buildFor? m l pick Structured.processArgs
        (fun extra xs hx => PrivateSlots.independentData safe hd extra xs (hx _)) 12
      return ⟨b.out,b.sound⟩
  else none

/-- Give a single owned process root a second opportunity to specialize
    calls exposed by its callback workers. Charge both rounds against one
    worker budget. All unsuccessful checks keep the prior implementation. -/
def processCallbacks (m : AnfModule) (exports : List (String × Nat)) (ownEntry : Bool) :
    ProcessPlan m := Id.run do
  let original : ProcessPlan m := ⟨m,fun _ _ _ => Iff.rfl⟩
  unless ownEntry do return original
  let [(_,root)] := exports | return original
  unless root == m.entryFunc && m.funcs[root]?.any (·.params.length == 1) do return original
  let l : Sinter.Perceus.Specialize.Limits := {depth := 9, fuseCases := true}
  let some first := processRound? m l | return original
  let ready := Sinter.Perceus.Specialize.reduceAdapters true first.out l l.inlineDepth
  let ok := fun xs hx v => (first.sound xs hx v).trans
    (Sinter.Perceus.Specialize.reduceAdapters_sound true l xs v l.inlineDepth first.out)
  let remaining := l.maxWorkers - (ready.funcs.length - m.funcs.length)
  let some next := processRound? ready {l with maxWorkers := remaining} | return ⟨ready,ok⟩
  return ⟨next.out,fun xs hx v => (ok xs hx v).trans (next.sound xs hx v)⟩

def lowerUnits (old : LowerStore) (keep : String → Bool) (opt : AnfModule) (exports : List (String × Nat)) (used : Bool)
    (runtimeFuncs : Array SinterFunc) (fuel : Nat) (ownEntry := false) (structured := false)
    (profileHeap := false) (schedule : UnitLower.Schedule := {}) : ExecutableArtifact × LowerStore :=
  -- Expanding a single source operation into word operations can make
  -- the ANF spine much deeper than the input. Budget the actual tree,
  -- including ownership operations inserted before SSA construction.
  let opt := (processCallbacks opt exports ownEntry).out
  let (opt,exports) := pruneUnreachableAnf opt exports
  let (opt,exports) := Specialize.collapseRelays opt.funcs.length opt exports
  let opt := ObservationProject.run opt
  let prunedSize := opt.funcs.length
  -- A closed producer or case continuation is still visible here.
  -- After specializing it, put the renamed slots on the residual lets
  -- before defunctionalization and CPR choose their worker ABIs.
  let opt := Structured.prepareWith schedule.map opt
  let opt := Structured.contifyLifted opt (exports.map Prod.snd)
  let opt := if ownEntry then (Structured.unpackState opt).out else opt
  -- Inlining can remove the last reference to a helper. Compact again
  -- while private closure slots can still be checked and before dispatch
  -- tables freeze the ordinals. Keep all external roots and aliases.
  let (opt,exports) := pruneUnreachableAnf opt exports
  let opt := {opt with funcs := schedule.map AnfFunDecl.closeSlots opt.funcs}
  let (prepared,firstOrder) := if runtimeFuncs.size > runtimeTransferIdx.toNat then
      let plan := Defunc.prepare? opt (exports.map Prod.snd) (max 256 fuel)
      let base := (plan.map Defunc.lower).getD opt
      (Sinter.Core.MonadUnbox.run base (max 256 fuel),plan.isSome)
    else (opt,false)
  -- Optimize the actual worker ABIs, including the legalized CPR adapters.
  -- Freshen after the last worker rewrite. Each declaration has its own
  -- counter, so editing one body leaves unrelated cache keys unchanged.
  let (middle,last) := Structured.plan schedule.map prepared
    (ownEntry && exports.length == 1 && exports.head?.any (·.2 == prepared.entryFunc))
  let optimized := {middle with funcs := editRows schedule last.edit middle.funcs}
  let (borrowed,rounds,borrowHits) := inferBorrowUnits old keep optimized firstOrder
    (ownEntry && runtimeFuncs.size > runtimeTransferIdx.toNat)
  let borrowed := TraversalLoan.run optimized borrowed firstOrder (ownEntry && runtimeFuncs.size > runtimeTransferIdx.toNat)
  let (st,ds) := UnitLower.compileRC old.toStore keep borrowed.funcs
    (fun d => max (max 256 fuel) (Inline.depth d.body + 1)) schedule
  let budget := ds.foldl (fun n d => max n (2 * Inline.depth d.body + 1)) (max 512 (2 * fuel))
  let rcMod := Structured.finishRC { borrowed with funcs := ds } (runtimeFuncs.size ≥ 7)
  -- Instrumented rows carry additional effects and must never enter the unit cache.
  let step := if profileHeap then fun (next : UnitLower.Store) a c d =>
      let (os,out) := Sinter.Core.NatLoopUnswitch.lowerForHeap true a c d
      ({next with origins := next.origins.push os},out)
    else UnitLower.step old.toStore keep
  let (st,mSsa) := LowerM.lowerModuleWith st step rcMod runtimeFuncs budget Scalar.fuse
    (fun t os => {t with origins := t.origins.push os})
    (UnitLower.lowerRows schedule old.toStore) schedule.map profileHeap
  let machExports := exports.map fun (sym, i) => (sym, runtimeFuncs.size + i)
  let raw : ExecutableArtifact := ⟨mSsa, machExports, used, borrowed.funcs, rcMod.funcs, st.origins⟩
  let out := if profileHeap then raw else (compactLifted? schedule runtimeFuncs.size raw).getD raw
  let mSsa := if structured then out.ssa else
    let fs := out.ssa.funcs.toList
    {out.ssa with funcs := (fs.take runtimeFuncs.size ++
      schedule.map Sinter.Core.prepareNative (fs.drop runtimeFuncs.size)).toArray}
  -- The erasure witness must reduce without evaluating SSA relocation.
  ({out with ssa := mSsa, containsPartialDefs := used},{toStore := st, rounds, borrowHits, prunedSize})

def lowerEntries (opt : AnfModule) (exports : List (String × Nat)) (used : Bool)
    (runtimeFuncs : Array SinterFunc) (fuel : Nat) (ownEntry := false) (structured := false)
    (profileHeap := false) : ExecutableArtifact :=
  (lowerUnits {} (fun _ => false) opt exports used runtimeFuncs fuel ownEntry structured profileHeap).1

/-- Joint erasure and specialization, before ownership and SSA lowering. -/
def prepareExecutableEntries (env : KEnv) (entries : List (String × KName))
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256)
    (allowPartial : Bool := false) (operational : OperationalBodies := {}) :
    Except EraseError (AnfModule × List (String × Nat) × Bool) := do
  let csimpMap ← verifyAllCsimps env
  let env := if allowPartial then { env with decls := operational.bodies ++ env.decls } else env
  let (pureMod, anfExports, used) ← eraseEntriesWith env entries fuel (runtimeFuncs.size > runtimeTransferIdx.toNat) allowPartial operational csimpMap
  let (opt, exports) := Specialize.optimizeEntries pureMod anfExports
  return (opt, exports, used)

/-- Compile multiple exported kernel entrypoints `[(exportSym, constName), ...]` from a `KEnv`
    into ONE unified `SinterModule` (sharing `runtimeFuncs` and reachable helpers), returning
    `(machModule, [(exportSym, machFuncIdx), ...])` ready for host `.so` / `.dylib` emission! -/
def lowerExecutableEntries (env : KEnv) (entries : List (String × KName))
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256)
    (allowPartial : Bool := false) (operational : OperationalBodies := {}) :
    Except EraseError ExecutableArtifact := do
  let (opt, exports, used) ← prepareExecutableEntries env entries runtimeFuncs fuel allowPartial operational
  return lowerEntries opt exports used runtimeFuncs fuel

/-- Kernel-only APIs have no parameter for operational implementations. -/
def lowerKernelEnvEntries (env : KEnv) (entries : List (String × KName))
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256) :
    Except EraseError (SinterModule × List (String × Nat)) := do
  let artifact ← lowerExecutableEntries env entries runtimeFuncs fuel
  return (artifact.ssa, artifact.exports)

/-- Run the native middle end after resolving all export indices from a `KEnv`. -/
def compileKernelEnvEntriesToMachSsa (env : KEnv) (entries : List (String × KName))
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256) :
    Except EraseError (SinterModule × List (String × Nat)) := do
  let (m, exports) ← lowerKernelEnvEntries env entries runtimeFuncs fuel
  return (checkedMiddleEnd m, exports)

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
  return (checkedMiddleEnd m, exports)

/-! ## 6. Mechanized Computational Erasure & Lowering Soundness -/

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
    Sinter.Ir.Slab.baReadU64LE
      (mk48ByteSlab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) 0 =
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
    (((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64) <<< 32) := rfl

private theorem baReadU64LE_mk48_at_8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : UInt8) :
    Sinter.Ir.Slab.baReadU64LE
      (mk48ByteSlab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) 8 =
    (b8.toUInt32 ||| (b9.toUInt32 <<< 8) ||| (b10.toUInt32 <<< 16) ||| (b11.toUInt32 <<< 24)).toUInt64 |||
    (((b12.toUInt32 ||| (b13.toUInt32 <<< 8) ||| (b14.toUInt32 <<< 16) ||| (b15.toUInt32 <<< 24)).toUInt64) <<< 32) := rfl

private theorem baReadU64LE_mk48_at_16 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : UInt8) :
    Sinter.Ir.Slab.baReadU64LE
      (mk48ByteSlab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) 16 =
    (b16.toUInt32 ||| (b17.toUInt32 <<< 8) ||| (b18.toUInt32 <<< 16) ||| (b19.toUInt32 <<< 24)).toUInt64 |||
    (((b20.toUInt32 ||| (b21.toUInt32 <<< 8) ||| (b22.toUInt32 <<< 16) ||| (b23.toUInt32 <<< 24)).toUInt64) <<< 32) := rfl

private theorem baReadU64LE_mk48_at_24 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : UInt8) :
    Sinter.Ir.Slab.baReadU64LE
      (mk48ByteSlab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) 24 =
    (c0.toUInt32 ||| (c1.toUInt32 <<< 8) ||| (c2.toUInt32 <<< 16) ||| (c3.toUInt32 <<< 24)).toUInt64 |||
    (((c4.toUInt32 ||| (c5.toUInt32 <<< 8) ||| (c6.toUInt32 <<< 16) ||| (c7.toUInt32 <<< 24)).toUInt64) <<< 32) := rfl

private theorem baReadU64LE_mk48_at_32 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : UInt8) :
    Sinter.Ir.Slab.baReadU64LE
      (mk48ByteSlab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) 32 =
    (d0.toUInt32 ||| (d1.toUInt32 <<< 8) ||| (d2.toUInt32 <<< 16) ||| (d3.toUInt32 <<< 24)).toUInt64 |||
    (((d4.toUInt32 ||| (d5.toUInt32 <<< 8) ||| (d6.toUInt32 <<< 16) ||| (d7.toUInt32 <<< 24)).toUInt64) <<< 32) := rfl

private theorem baReadU64LE_mk48_at_40 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : UInt8) :
    Sinter.Ir.Slab.baReadU64LE
      (mk48ByteSlab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 c0 c1 c2 c3 c4 c5 c6 c7
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) 40 =
    (d8.toUInt32 ||| (d9.toUInt32 <<< 8) ||| (d10.toUInt32 <<< 16) ||| (d11.toUInt32 <<< 24)).toUInt64 |||
    (((d12.toUInt32 ||| (d13.toUInt32 <<< 8) ||| (d14.toUInt32 <<< 16) ||| (d15.toUInt32 <<< 24)).toUInt64) <<< 32) := rfl

private def constRetSlabOf (w : UInt64) : ByteArray :=
  mk48ByteSlab
    11 0 0 0 0 0 0 0  0 0 0 0 100 0 0 0
    1 3 1 0 0 0 0 0
    w.toUInt8 (w >>> 8).toUInt8 (w >>> 16).toUInt8 (w >>> 24).toUInt8
    (w >>> 32).toUInt8 (w >>> 40).toUInt8 (w >>> 48).toUInt8 (w >>> 56).toUInt8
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
  have layout (w : UInt64) : encoded w = constRetFuncOf w := by
    apply Sinter.Opt.Dce.exactFuncEq_eq
    exact Sinter.Opt.Dce.exactFuncEq_refl (encoded w)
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
    let f := lowerAnfDecl #[] { name := "const_ret", params := [], body := .ret (.scalar v) }
    change ({ funcs := #[] ++ #[f] ++ #[], entryFunc := 0 } : SinterModule) = _
    unfold f
    rw [lowerAnfDecl_constRet_eq]
    rfl
  rw [hmEq]
  let fn := constRetFuncOf (tagScalar v)
  let mSsa : SinterModule := { funcs := #[fn], entryFunc := 0 }
  have hwf : checkModuleWf mSsa = true := by
    change (true && (checkFuncWf mSsa.funcs fn && true)) = true
    rw [checkFuncWf, SinterFunc.blockSlices, SinterFunc.decode_spec]
    unfold checkFuncSlices Liveness.valid
    rw [SinterFunc.decode_spec]
    rfl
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
    have byte (x : UInt64) : (x &&& 255).toUInt8 = x.toUInt8 := by
      apply UInt8.toNat_inj.mp
      rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_toUInt8,
        show (255 : UInt64).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod]
    have reassemble := reassemble_u64Le_bytes (tagScalar v)
    simp only [byte] at reassemble
    rw [baReadU64LE_mk48_at_16, baReadU64LE_mk48_at_24, reassemble]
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
    unfold stepState stepWith
    rw [dite_eq_left (by change 0 < 1; decide), dite_eq_left (by change 0 < 1; decide)]
    rw [show (mSsa.funcs[s0.funcId.toNat]'(by change 0 < 1; decide)).getSlot? s0.pc.toNat =
      some (.observePt 100 0) from hsl0]
    rfl
  have h1 : stepState mSsa s1 = some (.next s2) := by
    unfold stepState stepWith
    rw [dite_eq_left (by change 0 < 1; decide), dite_eq_left (by change 0 < 1; decide)]
    rw [show (mSsa.funcs[s1.funcId.toNat]'(by change 0 < 1; decide)).getSlot? s1.pc.toNat =
      some (.const64 .i64 1 (tagScalar v)) from hsl1]
    rfl
  have h2 : stepState mSsa s2 = some (.returned (tagScalar v) #[] s1.snaps) := by
    unfold stepState stepWith
    rw [dite_eq_left (by change 0 < 1; decide), dite_eq_left (by change 0 < 1; decide)]
    rw [show (mSsa.funcs[s2.funcId.toNat]'(by change 0 < 1; decide)).getSlot? s2.pc.toNat =
      some (.ret .i64 1 0) from hsl2]
    rfl
  change runSteps 8 mSsa s0 = _
  simp only [runSteps, h0, h1, h2]
  <;> rfl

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

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
theorem tooth_custom_axiom_opaque_extern_refused :
    compileKernelToAnf envNoncompTrio (KName.mkSimple "useAx") =
      .error (.customAxiom (KName.mkSimple "myCustomAx")) ∧
    compileKernelToAnf envNoncompTrio (KName.mkSimple "useOpaque") =
      .error (.bodylessOpaque (KName.mkSimple "mySecretOpaque")) ∧
    compileKernelToAnf envNoncompTrio (KName.mkSimple "useBadExtern") =
      .error (.unregisteredExtern (KName.mkSimple "useBadExtern") "evil_c_ffi_call") :=
  ⟨rfl, rfl, rfl⟩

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

private def partialPairResult : Option PureVal :=
  match compileKernelToAnf partialCtorEnv (KName.mkSimple "partialPair") 64 with
  | .ok (m, _) => (evalPureModule 16 m []).bind fun v => evalPureApply 16 m.funcs v [.scalar 10]
  | .error _ => none

set_option maxRecDepth 32768 in
theorem partialPair_applied_to_10 :
    partialPairResult = some (.ctor 0 [.scalar 42, .scalar 10]) := by
  have h : (match partialPairResult with
    | some (.ctor t [.scalar x,.scalar y]) => t == 0 && x == 42 && y == 10
    | _ => false) = true := by decide +kernel
  split at h
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    assumption
  · contradiction

end Sinter.Frontend
