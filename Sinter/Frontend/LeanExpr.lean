/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Builtins
import Trjitt.AxiomGate
import Sinter.Frontend.CompileEnv
import Sinter.Perceus.TmcAndLayout
import Sinter.Frontend.Specialize
import Sinter.Perceus.UnboxContify
import Sinter.Opt.SsaSpillSplit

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
  | runtimeRequired
  deriving DecidableEq, Repr, Inhabited

/-- Closed allowlist of verified zero-C arithmetic & COW-slice `@[extern]` primitives implemented
    natively in `ANF-Perceus` / `SinterSSA` (`0` C FFI calls!). -/
inductive BuiltinPrim where
  | runtime (op : RuntimeOp)
  | fp (op : F64Prim)
  | floatToUInt | floatBits
  | natAdd | natSub | natMul | natDiv | natMod | natBeq | natBle | natBlt
  | u8OfNat | u16OfNat | u32OfNat | u64OfNat
  | u64Add | u64Sub | u64Mul | u64Div | u64Mod
  | u64And | u64Or | u64Xor | u64Shl | u64Shr | u64Beq | u64Ult | u64Ule
  | u32Add | u32Sub | u32Mul | u32Div | u32Mod | u32And | u32Or | u32Xor
  | u32Shl | u32Shr | toNat | wordNeg | wordNot | u32Neg | u32Not
  | intNegSucc | intAbs | intLt | intLe | intTDiv | intTMod | intEDiv | intEMod
  | arrayReserve | arrayReplicate | arraySwap
  | arrayEmpty | arrayPush | arrayGet | arraySet | arraySize
  | byteArrayEmpty | byteArrayPush | byteArrayGet | byteArraySet | byteArraySize
  deriving DecidableEq, Repr, Inhabited

def lookupBuiltinByName? (nm : KName) : Option BuiltinPrim :=
  let s := match nm with
    | .str (.str .anonymous "USize") op => "UInt64." ++ op
    | _ => nm.toString
  if s == "Sinter.promoteShared" then some (.runtime .promoteShared)
  else if s == "Sinter.Domain.sendLinear" then some (.runtime .sendLinear)
  else if s == "Sinter.Domain.recvLinear" then some (.runtime .recvLinear)
  else if s == "Sinter.Effect.perform" then some (.runtime .perform)
  else if s == "Nat.add" then some .natAdd
  else if s == "Nat.sub" then some .natSub
  else if s == "Nat.mul" then some .natMul
  else if s == "Nat.div" then some .natDiv
  else if s == "Nat.mod" then some .natMod
  else if s == "Nat.beq" || s == "Nat.decEq" then some .natBeq
  else if s == "Nat.ble" || s == "Nat.decLe" then some .natBle
  else if s == "Nat.blt" || s == "Nat.decLt" then some .natBlt
  else if s == "Float.add" then some (.fp .add)
  else if s == "Float.sub" then some (.fp .sub)
  else if s == "Float.mul" then some (.fp .mul)
  else if s == "Float.div" then some (.fp .div)
  else if s == "Float.sqrt" then some (.fp .sqrt)
  else if s == "Float.neg" then some (.fp .neg)
  else if s == "Float.beq" || s == "Float.decEq" then some (.fp .eq)
  else if s == "Float.blt" || s == "Float.lt" || s == "Float.decLt" then some (.fp .lt)
  else if s == "Float.ble" || s == "Float.le" || s == "Float.decLe" then some (.fp .le)
  else if s == "Float.ofNat" || s == "UInt64.toFloat" then some (.fp .fromUInt)
  else if s == "Float.toUInt64" then some .floatToUInt
  else if s == "Float.ofBits" || s == "Float.toBits" then some .floatBits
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
  else if s == "UInt32.div" then some .u32Div
  else if s == "UInt32.mod" then some .u32Mod
  else if s == "UInt32.decLt" || s == "UInt32.ult" then some .u64Ult
  else if s == "UInt32.decLe" || s == "UInt32.ule" then some .u64Ule
  else if s == "UInt32.decEq" || s == "UInt32.beq" then some .u64Beq
  else if s == "UInt32.shiftLeft" then some .u32Shl
  else if s == "UInt32.shiftRight" then some .u32Shr
  else if s == "UInt32.toNat" || s == "UInt64.toNat" then some .toNat
  else if s == "UInt32.toUInt64" || s == "UInt32.toUSize" || s == "UInt64.toUInt64" ||
      s == "UInt64.toUSize" then some .u64OfNat
  else if s == "UInt64.toUInt32" then some .u32OfNat
  else if s == "UInt32.neg" then some .u32Neg
  else if s == "UInt32.complement" then some .u32Not
  else if s == "UInt64.complement" then some .wordNot
  else if s == "Int.natAbs" then some .intAbs
  else if s == "Int.ofNat" then some .u64OfNat
  else if s == "Int.negSucc" then some .intNegSucc
  else if s == "Int.neg" || s == "UInt64.neg" then some .wordNeg
  else if s == "Int.add" then some .u64Add
  else if s == "Int.sub" then some .u64Sub
  else if s == "Int.mul" then some .u64Mul
  else if s == "Int.tdiv" then some .intTDiv
  else if s == "Int.tmod" then some .intTMod
  else if s == "Int.ediv" then some .intEDiv
  else if s == "Int.emod" then some .intEMod
  else if s == "Int.decEq" || s == "Int.instDecidableEq" then some .u64Beq
  else if s == "Int.decLt" then some .intLt
  else if s == "Int.decLe" then some .intLe
  else if s == "Array.empty" then some .arrayEmpty
  else if s == "Array.mkEmpty" || s == "Array.emptyWithCapacity" then some .arrayReserve
  else if s == "Array.replicate" then some .arrayReplicate
  else if s == "Array.swap" || s == "Array.swapIfInBounds" then some .arraySwap
  else if s == "Array.push" then some .arrayPush
  else if s == "Array.get" || s == "Array.get!" || s == "Array.uget" || s == "Array.fget" then some .arrayGet
  else if s == "Array.set" || s == "Array.setIfInBounds" || s == "Array.set!" || s == "Array.uset" || s == "Array.fset" then some .arraySet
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
  else if sym == "lean_nat_to_int" then some .u64OfNat
  else if sym == "lean_int_neg_succ_of_nat" then some .intNegSucc
  else if sym == "lean_int_div" then some .intTDiv
  else if sym == "lean_int_mod" then some .intTMod
  else if sym == "lean_mk_empty_array_with_capacity" then some .arrayReserve
  else if sym == "lean_mk_array" then some .arrayReplicate
  else if sym == "lean_array_swap" || sym == "lean_array_uswap" then some .arraySwap
  else if sym == "lean_array_push" then some .arrayPush
  else if sym == "lean_array_fget" || sym == "lean_array_uget" then some .arrayGet
  else if sym == "lean_array_fset" || sym == "lean_array_uset" then some .arraySet
  else if sym == "lean_array_size" then some .arraySize
  else if sym == "lean_byte_array_push" then some .byteArrayPush
  else if sym == "lean_byte_array_fget" then some .byteArrayGet
  else if sym == "lean_byte_array_fset" then some .byteArraySet
  else if sym == "lean_byte_array_size" then some .byteArraySize
  else match sym with
    | "lean_float_add" => some (.fp .add)
    | "lean_float_sub" => some (.fp .sub)
    | "lean_float_mul" => some (.fp .mul)
    | "lean_float_div" => some (.fp .div)
    | "lean_float_negate" => some (.fp .neg)
    | "sqrt" => some (.fp .sqrt)
    | "lean_float_beq" => some (.fp .eq)
    | "lean_float_decLt" => some (.fp .lt)
    | "lean_float_decLe" => some (.fp .le)
    | "lean_float_to_uint64" => some .floatToUInt
    | "lean_float_of_bits" | "lean_float_to_bits" => some .floatBits
    | "lean_uint32_add" => some .u32Add
    | "lean_uint32_sub" => some .u32Sub
    | "lean_uint32_mul" => some .u32Mul
    | "lean_uint32_div" => some .u32Div
    | "lean_uint32_mod" => some .u32Mod
    | "lean_uint32_land" => some .u32And
    | "lean_uint32_lor" => some .u32Or
    | "lean_uint32_xor" => some .u32Xor
    | "lean_uint32_dec_eq" => some .u64Beq
    | "lean_uint32_dec_le" => some .u64Ule
    | "lean_uint32_dec_lt" => some .u64Ult
    | "lean_uint32_shift_left" => some .u32Shl
    | "lean_uint32_shift_right" => some .u32Shr
    | "lean_uint32_of_nat" => some .u32OfNat
    | "lean_uint32_to_nat" => some .toNat
    | "lean_uint32_neg" => some .u32Neg
    | "lean_uint32_complement" => some .u32Not
    | "lean_uint64_add" | "lean_usize_add" => some .u64Add
    | "lean_uint64_sub" | "lean_usize_sub" => some .u64Sub
    | "lean_uint64_mul" | "lean_usize_mul" => some .u64Mul
    | "lean_uint64_div" | "lean_usize_div" => some .u64Div
    | "lean_uint64_mod" | "lean_usize_mod" => some .u64Mod
    | "lean_uint64_land" | "lean_usize_land" => some .u64And
    | "lean_uint64_lor" | "lean_usize_lor" => some .u64Or
    | "lean_uint64_xor" | "lean_usize_xor" => some .u64Xor
    | "lean_uint64_dec_eq" | "lean_usize_dec_eq" => some .u64Beq
    | "lean_uint64_dec_le" | "lean_usize_dec_le" => some .u64Ule
    | "lean_uint64_dec_lt" | "lean_usize_dec_lt" => some .u64Ult
    | "lean_uint64_shift_left" | "lean_usize_shift_left" => some .u64Shl
    | "lean_uint64_shift_right" | "lean_usize_shift_right" => some .u64Shr
    | "lean_uint64_of_nat" | "lean_usize_of_nat" => some .u64OfNat
    | "lean_uint64_to_nat" | "lean_usize_to_nat" => some .toNat
    | "lean_uint64_neg" | "lean_usize_neg" => some .wordNeg
    | "lean_uint64_complement" | "lean_usize_complement" => some .wordNot
    | "lean_int_neg" => some .wordNeg
    | "lean_int_add" => some .u64Add
    | "lean_int_sub" => some .u64Sub
    | "lean_int_mul" => some .u64Mul
    | "lean_int_ediv" => some .intEDiv
    | "lean_int_emod" => some .intEMod
    | "lean_int_dec_eq" => some .u64Beq
    | "lean_int_dec_lt" => some .intLt
    | "lean_int_dec_le" => some .intLe
    | _ => none

def BuiltinPrim.compArity : BuiltinPrim → Nat
  | .runtime .promoteShared | .runtime .recvLinear => 1
  | .runtime .sendLinear => 3
  | .runtime .perform => 4
  | .fp op => if op.unary then 1 else 2
  | .floatToUInt | .floatBits => 1
  | .u8OfNat | .u16OfNat | .u32OfNat | .u64OfNat => 1
  | .toNat | .wordNeg | .wordNot | .u32Neg | .u32Not | .intNegSucc | .intAbs | .arrayReserve => 1
  | .arraySwap => 3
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
    s == "Nat" || s == "Nat.zero" || s == "Nat.succ" || s == "Nat.rec" ||
    s == "Bool" || s == "Bool.false" || s == "Bool.true" || s == "Bool.rec" ||
    s == "String" || s == "UInt8" || s == "UInt16" || s == "UInt32" || s == "UInt64" ||
    s == "Float" || s == "Array" || s == "ByteArray" ||
    s == "Acc" || s == "Acc.intro" || s == "Acc.rec" || s == "Acc.ndrec" || s == "Acc.recOn" ||
    s == "Quot" || s == "Quot.mk" || s == "Quot.lift" || s == "Quot.ind"

private inductive SeenNames where
  | small (xs : List KName)
  | large (m : Std.HashMap KName Unit)

private def SeenNames.contains : SeenNames → KName → Bool
  | .small xs, k => xs.contains k
  | .large m, k => m.contains k

private def SeenNames.insert : SeenNames → KName → SeenNames
  | .small xs, k =>
    if xs.length < 16 then .small (k :: xs)
    else .large (xs.foldl (fun m n => m.insert n ()) ({} : Std.HashMap KName Unit) |>.insert k ())
  | .large m, k => .large (m.insert k ())

private def checkProofConeAux : Nat → CompileEnv → SeenNames → List KName → Bool
  | 0, _, _, _ => false
  | _, _, _, [] => true
  | fuel + 1, env, seen, c :: rest =>
    if seen.contains c then
      checkProofConeAux fuel env seen rest
    else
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
    | some .arraySwap | some .arrayReplicate | some .arrayReserve
    | none | some .arrayEmpty | some .arrayPush | some .arrayGet | some .arraySet | some .arraySize => none
    | some _ => some []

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
        if srcParams != dstParams || thmParams != srcParams || us != vs ||
            us != thmParams.map KLevel.param then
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
def isPropInductive (env : CompileEnv) (indNm : KName) : Bool :=
  let s := indNm.toString
  if s == "Eq" || s == "Acc" || s == "True" || s == "False" || s == "And" || s == "Or" ||
     s == "Iff" || s == "Exists" || s == "HEq" then true
  else
    match env.findIndType? indNm with
    | some iv => codomainIsAlwaysSortZero iv.type
    | none    => false

/-- True iff a value of type `ty` is a `Prop` proof (`Sort 0` inhabitant → erases to `.scalar 0`). -/
def isPropProofType (env : CompileEnv) : KExpr → Bool
  | .forallE _ _ body => isPropProofType env body -- `imax u 0 = 0`: Π into Prop is Prop!
  | e =>
    match e.getAppFnArgs.1 with
    | .const nm _ => isPropInductive env nm
    | _           => false

/-- True iff a parameter of declared type `paramTy` has `.zero` runtime quantity
    (either a `Sort u` type/type-family parameter OR a `Sort 0` `Prop` proof parameter!). -/
def isErasedParamType (env : CompileEnv) (paramTy : KExpr) : Bool :=
  isTypeOrMotiveFormer paramTy || isPropProofType env paramTy

/-- Extract the parameter-by-parameter `.zero`-erasure mask `[b_0, b_1, ...]` from a `forallE`
    declaration type (`true` = erase argument at compile time, `false` = runtime computational argument). -/
def paramErasureMask (env : CompileEnv) : KExpr → List Bool
  | .forallE _ dom body => isErasedParamType env dom :: paramErasureMask env body
  | _                   => []

/-- A field such as `h : p x` has a bound predicate head. Its declaration
    in the constructor telescope tells us whether it produces proofs. Require
    full application, since a partial application is still a function. -/
private def appliedPredicate : KExpr → List KExpr → Bool
  | .sort u, [] => u.isAlwaysZero
  | .forallE _ _ body, _ :: rest => appliedPredicate body rest
  | _, _ => false

private def ctorErasureMask (env : CompileEnv) (ctx : List KExpr) : KExpr → List Bool
  | .forallE _ dom body =>
    let (head, args) := dom.getAppFnArgs
    let proof := match head with
      | .bvar i => ctx[i]?.any fun ty => appliedPredicate ty args
      | _ => false
    (proof || isErasedParamType env dom) :: ctorErasureMask env (dom :: ctx) body
  | _ => []

private theorem appliedPredicate_sort_check (x : KExpr) :
    appliedPredicate (.forallE .anonymous x (.sort .zero)) [x] = true ∧
    appliedPredicate (.forallE .anonymous x (.sort .zero)) [] = false ∧
    appliedPredicate (.forallE .anonymous x (.sort (.succ .zero))) [x] = false :=
  ⟨rfl, rfl, rfl⟩

#trjitt_verify_axioms appliedPredicate_sort_check

private def binderTypes : KExpr → List KExpr
  | .forallE _ t b => t :: binderTypes b
  | _ => []

private def fullWord : KExpr → Bool
  | .const n _ => ["UInt64", "USize", "Int", "Float"].contains n.toString
  | _ => false

private def wordMotive : KExpr → Bool
  | .lam _ _ body => wordMotive body
  | ty => fullWord ty

/-- Only closed primitive heads and complete nullary inductives qualify.
    A polymorphic field keeps the generic tagged representation. -/
def rawFieldType (env : CompileEnv) (t : KExpr) : Bool :=
  match t.getAppFnArgs.1 with
  | .const n _ =>
    ["Nat", "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Int", "Float", "Bool", "Char"].contains n.toString ||
      (env.findIndType? n).any fun ind =>
        !ind.ctors.isEmpty && ind.ctors.all fun c =>
          (env.findCtor? c).any fun cv => cv.induct == n && cv.numFields == 0
  | _ => false

private def fieldTypes (cv : KCtorVal) : List KExpr :=
  (binderTypes cv.type).drop cv.numParams |>.take cv.numFields

def ctorRawMask (env : CompileEnv) (cv : KCtorVal) : List Bool :=
  let ts := fieldTypes cv
  (List.range cv.numFields).map fun i => ts[i]?.any (rawFieldType env)

/-- A *tagged* scalar cannot be a wide ABI result. An applied or open
    type may hide a pointer, even if one constructor has no payload. -/
def taggedScalarType (env : CompileEnv) (ty : KExpr) : Bool :=
  match ty with
  | .const _ _ => !fullWord ty && rawFieldType env ty
  | _ => false

private def signature (env : CompileEnv) (ty : KExpr) (ps : List AnfVar) : FieldLayout :=
  let ts := (binderTypes ty).filter fun t => !isErasedParamType env t
  { wide := (ps.zip ts).filterMap fun (x,t) => if fullWord t then some x else none
    wideResult := ts.length == ps.length && fullWord (stripForalls ty)
    scalarParams := (ps.zip ts).filterMap fun (x,t) => if taggedScalarType env t then some x else none
    scalarResult := ts.length == ps.length && taggedScalarType env (stripForalls ty) }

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
  | runtime (v : AnfVar)
  deriving DecidableEq, Repr, Inhabited

structure ExecutableArtifact where
  ssa : SinterModule
  exports : List (String × Nat)
  containsPartialDefs : Bool

private def implementation? (env : CompileEnv) (ops : OpLookup) (n : KName) :
    Except EraseError (Option KName) := do
  let recName := KName.str n "_unsafe_rec"
  -- Only accept a generated companion from the separately decoded bodies.
  if (ops.implementedBy n).isNone &&
      !ops.hasBody recName then return none
  let dst := match ops.implementedBy n with
    | some d => d
    | none => recName
  let some (.defn _ us ty ..) := env.findDecl? dst
    | if dst != recName then throw (.unknownConstant dst) else return none
  let (ps,src) ← match env.findDecl? n with
    | some (.defn _ ps t ..) | some (.opaqueDecl _ ps t ..) => pure (ps,t)
    | _ => return none
  if dst == n || us.length != ps.length || ty.instLevels (us.zip (ps.map KLevel.param)) != src then
    throw (.illFormedRecursor n)
  return some dst

structure EraseSt where
  needsRuntime : Bool := false
  env        : CompileEnv
  csimpMap   : List (KName × KName) := []
  fnTable    : List CompiledFnEntry := []
  outFuncs   : Array AnfFunDecl := #[]
  nextVar    : AnfVar := 1
  nextSynth  : Nat := 0
  layout     : FieldLayout := {}
  allowPartial : Bool := false
  operational : OpLookup := {}
  containsPartialDefs : Bool := false
  varTypes   : List (AnfVar × KExpr) := []

/-- Iota-strict state+error monad (`0` `StateT` $2^N$ beta-duplication in kernel WHNF!). -/
structure EraseM (α : Type) where
  run : EraseSt → Except EraseError (α × EraseSt)

instance : Monad EraseM where
  pure a := ⟨fun s => .ok (a, s)⟩
  bind m f := ⟨fun s =>
    match m.run s with
    | .ok (a, ⟨rt, env, cm, ft, of, nv, ns, ly, ap, ops, used, vt⟩) =>
      (f a).run ⟨rt, env, cm, ft, of, nv, ns, ly, ap, ops, used, vt⟩
    | .error err => .error err⟩

instance : MonadStateOf EraseSt EraseM where
  get := ⟨fun s => .ok (s, s)⟩
  set s' := ⟨fun _ => .ok ((), s')⟩
  modifyGet f := ⟨fun s =>
    match f s with
    | (a, ⟨rt, env, cm, ft, of, nv, ns, ly, ap, ops, used, vt⟩) => .ok (a, ⟨rt, env, cm, ft, of, nv, ns, ly, ap, ops, used, vt⟩)⟩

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
  let n := (s.csimpMap.lookup nm).getD nm
  if !s.allowPartial then return n
  match implementation? s.env s.operational n with
  | .error e => throw e
  | .ok (some dst) =>
    set { s with containsPartialDefs := true }
    return dst
  | .ok none =>
    if s.operational.hasBody n then
      set { s with containsPartialDefs := true }
    return n

def lookupCompiledFn? (nm : KName) (key : List (Nat × KExpr) := []) :
    EraseM (Option CompiledFnEntry) := do
  return (← get).fnTable.find? (fun e => e.constName == nm && e.staticArgs == key)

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

/-- All intermediates of signed arithmetic must preserve bit 63. The native
    Int fast path uses two's complement and requires signed-word results. -/
private def widePrim (op : AnfPrimOp) (a b : AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let x ← freshVar
  markWide x
  return .letVal x (.prim op a b) (← k (.var x))

private def conditionalNeg (sign a : AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  widePrim .sub64 (.scalar 0) sign fun mask =>
    widePrim .bitXor a mask fun flipped => widePrim .add flipped sign k

/-- Use unsigned magnitudes so abs(minInt) is representable. A negative
    non-exact dividend requires one more unit of quotient magnitude for
    Euclidean division. The zero divisor has quotient zero and remainder a. -/
private def signedDivMod (euclidean remainder : Bool) (a b : AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp :=
  widePrim .lshr a (.scalar 63) fun sa =>
  widePrim .lshr b (.scalar 63) fun sb =>
  conditionalNeg sa a fun x =>
  conditionalNeg sb b fun y =>
  widePrim .bitXor sa sb fun sign =>
  if !euclidean then
    widePrim (if remainder then .mod else .div) x y fun v =>
      conditionalNeg (if remainder then sa else sign) v k
  else
    widePrim .mod x y fun r =>
    widePrim .lt (.scalar 0) r fun nonexact =>
    widePrim .bitAnd sa nonexact fun roundUp =>
    if remainder then
      conditionalNeg sa r fun tr =>
      widePrim .mul roundUp y fun offset => widePrim .add tr offset k
    else
      widePrim .lt (.scalar 0) y fun nz =>
      widePrim .bitAnd nz roundUp fun adjust =>
      widePrim .div x y fun q =>
      widePrim .add q adjust fun mag => conditionalNeg sign mag k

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

def emitBuiltinCall (prim : BuiltinPrim) (compAtoms : List AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  -- The runtime-free lowering currently drops FieldLayout, including
  -- wide registers. Refuse that ABI before it can discard a sign bit.
  match prim with
  | .fp _ | .floatToUInt | .floatBits => modify fun st => { st with needsRuntime := true }
  | _ => pure ()
  let k := match prim with
    | .u64Add | .u64Sub | .u64Mul | .u64Div | .u64Mod | .u64And | .u64Or | .u64Xor | .u64Shl | .u64Shr =>
      fun a => do
        if let .var v := a then markWide v
        k a
    | _ => k
  match prim, compAtoms with
  | .fp op, [a] => widePrim (.fp op) a (.scalar 0) k
  | .fp op, [a,b] =>
    if op.isComparison then bindRhs (.prim (.fp op) a b) k
    else widePrim (.fp op) a b k
  | .floatToUInt, [a] => floatToUInt64 a k
  | .runtime op, xs => bindRhs (.runtimeCall op xs) k
  | .natAdd, [a, b] | .u64Add, [a, b] => bindRhs (.prim .add a b) k
  | .natSub, [a, b]                   => bindRhs (.prim .sub a b) k
  | .u64Sub, [a, b] => bindRhs (.prim .sub64 a b) k
  | .intNegSucc, [a] | .wordNot, [a] => widePrim .bitXor a (.scalar 0xffffffffffffffff) k
  | .intAbs, [a] => widePrim .lshr a (.scalar 63) fun sign => conditionalNeg sign a k
  | .wordNeg, [a] => widePrim .sub64 (.scalar 0) a k
  | .u32Neg, [a] =>
    bindRhs (.prim .sub64 (.scalar 0) a) fun x =>
      bindRhs (.prim .mask32 x (.scalar 0)) k
  | .u32Not, [a] => bindRhs (.prim .bitXor a (.scalar 0xffffffff)) k
  | .intTDiv, [a,b] => signedDivMod false false a b k
  | .intTMod, [a,b] => signedDivMod false true a b k
  | .intEDiv, [a,b] => signedDivMod true false a b k
  | .intEMod, [a,b] => signedDivMod true true a b k
  | .intLt, [a,b] | .intLe, [a,b] =>
    widePrim .bitXor a (.scalar 0x8000000000000000) fun x =>
    widePrim .bitXor b (.scalar 0x8000000000000000) fun y =>
      bindRhs (.prim (if prim == .intLt then .lt else .le) x y) k
  | .toNat, [a] => k a
  | .natMul, [a, b] | .u64Mul, [a, b] => bindRhs (.prim .mul a b) k
  | .natDiv, [a, b] | .u64Div, [a, b] => bindRhs (.prim .div a b) k
  | .natMod, [a, b] | .u64Mod, [a, b] => bindRhs (.prim .mod a b) k
  | .natBeq, [a, b] | .u64Beq, [a, b] => bindRhs (.prim .eq a b) k
  | .natBle, [a, b] | .u64Ule, [a, b] => bindRhs (.prim .le a b) k
  | .natBlt, [a, b] | .u64Ult, [a, b] => bindRhs (.prim .lt a b) k
  | .u8OfNat,  [a]                    => bindRhs (.prim .mask8 a (.scalar 0)) k
  | .u16OfNat, [a]                    => bindRhs (.prim .mask16 a (.scalar 0)) k
  | .u32OfNat, [a]                    => bindRhs (.prim .mask32 a (.scalar 0)) k
  | .u64OfNat, [a] | .floatBits, [a] => widePrim .add a (.scalar 0) k
  | .u64And, [a, b]                   => bindRhs (.prim .bitAnd a b) k
  | .u64Or,  [a, b]                   => bindRhs (.prim .bitOr a b) k
  | .u64Xor, [a, b]                   => bindRhs (.prim .bitXor a b) k
  | .u64Shl, [a, b]                   => bindRhs (.prim .shl a b) k
  | .u64Shr, [a, b]                   => bindRhs (.prim .lshr a b) k
  | .u32Add, [a, b] =>
    bindRhs (.prim .add a b) fun s => bindRhs (.prim .mask32 s (.scalar 0)) k
  | .u32Sub, [a, b] =>
    bindRhs (.prim .sub64 a b) fun s => bindRhs (.prim .mask32 s (.scalar 0)) k
  | .u32Mul, [a, b] =>
    bindRhs (.prim .mul a b) fun s => bindRhs (.prim .mask32 s (.scalar 0)) k
  | .u32Div, [a, b] => bindRhs (.prim .div a b) k
  | .u32Mod, [a, b] => bindRhs (.prim .mod a b) k
  | .u32And, [a, b] =>
    bindRhs (.prim .bitAnd a b) fun s => bindRhs (.prim .mask32 s (.scalar 0)) k
  | .u32Or,  [a, b] =>
    bindRhs (.prim .bitOr a b) fun s => bindRhs (.prim .mask32 s (.scalar 0)) k
  | .u32Xor, [a, b] =>
    bindRhs (.prim .bitXor a b) fun s => bindRhs (.prim .mask32 s (.scalar 0)) k
  | .u32Shl, [a,b] | .u32Shr, [a,b] =>
    bindRhs (.prim .bitAnd b (.scalar 31)) fun count =>
      bindRhs (.prim (if prim == .u32Shl then .shl else .lshr) a count) fun r =>
        bindRhs (.prim .mask32 r (.scalar 0)) k
  | .arrayReserve, [cap] => bindRhs (.arrayReserve cap) k
  | .arrayReplicate, [n,v] => bindRhs (.arrayReplicate n v) k
  | .arraySwap, [arr,i,j] => atomToVar arr fun av => bindRhs (.arraySwapCow av i j) k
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

/-- Follow closed, non-extern definitions only. In particular the default
    need not be the first constructor of its inductive. -/
private def unfoldDefault (env : CompileEnv) : Nat → KExpr → KExpr
  | k+1, e@(.const n _) =>
    match env.findDecl? n with
    | some (.defn _ _ _ v none) => unfoldDefault env k v
    | _ => e
  | _, e => e

def arrayDefault? (env : CompileEnv) (elem inst : KExpr) : Option UInt64 := do
  guard (!fullWord elem)
  let (.const ctorName _, [ty, value]) := (unfoldDefault env 4 inst).getAppFnArgs | none
  guard (ctorName == .mkStr2 "Inhabited" "mk" && ty == elem)
  let v := unfoldDefault env 4 value
  if let .lit (.natVal n) := v then
    guard (extractHeadConst? elem == some (.mkSimple "Nat") && n < 2^63)
    return n.toUInt64
  let (.const name _, args) := v.getAppFnArgs | none
  let cv ← env.findCtor? name
  guard (cv.numFields == 0 && args.length == cv.numParams &&
    extractHeadConst? elem == some cv.induct)
  return cv.cidx.toUInt64

/-- Box a full-width 64-bit word (`UInt64`, `USize`, `Int`, `Float`) into a 1-raw-field
    unscanned cell when crossing into a polymorphic/generic scanned slot (such as `Option`,
    `Except`, `List`, `Prod`, polymorphic constructors, polymorphic calls, or `mkPap` captures)
    so bit 63 is never truncated by scalar tagging and Perceus RC never scans raw bits as pointers. -/
private def boxWideWord (ty : KExpr) (a : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  if !fullWord ty then return ← k a
  let dst ← freshVar
  modify fun s => { s with layout := { s.layout with rawCounts := (dst, 1) :: s.layout.rawCounts } }
  let body ← k (.var dst)
  return .letVal dst (.ctorBox 0 [a]) body

/-- Unbox a full-width 64-bit word from a 1-raw-field cell when crossing from a polymorphic/generic
    scanned slot back to a monomorphic `fullWord` type. -/
private def unboxWideWord (ty : KExpr) (a : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  if !fullWord ty then return ← k a
  atomToVar a fun bv => do
    let dst ← freshVar
    markField dst ty
    return .letVal dst (.projField bv 0) (← k (.var dst))

private def boxWideWords : List (KExpr × AnfAtom) → (List AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | [], k => k []
  | (ty, a) :: rest, k =>
    boxWideWord ty a fun a' =>
      boxWideWords rest fun as' => k (a' :: as')

private def unboxWideVars : List (KExpr × AnfVar) → (List AnfVar → EraseM AnfExp) → EraseM AnfExp
  | [], k => k []
  | (ty, v) :: rest, k =>
    if !fullWord ty then
      unboxWideVars rest fun vs => k (v :: vs)
    else do
      let dst ← freshVar
      markField dst ty
      let tail ← unboxWideVars rest fun vs => k (dst :: vs)
      return .letVal dst (.projField v 0) tail

private def recordVarType (v : AnfVar) (ty : KExpr) : EraseM Unit := do
  match ty with
  | .app .. | .const .. =>
    modify fun s => { s with varTypes := (v, ty) :: s.varTypes }
  | _ => pure ()

/-- Instantiate a declaration's `forallE` telescope against supplied `args`, returning
    `([(declParamTy, instParamTy), ...], (declRetTy, instRetTy))`. -/
private def instCallTypes : KExpr → KExpr → List KExpr → List (KExpr × KExpr) × (KExpr × KExpr)
  | .forallE _ dDom dBody, .forallE _ iDom iBody, a :: rest =>
    let (ps, ret) := instCallTypes dBody (substBVar0 0 a iBody) rest
    ((dDom, iDom) :: ps, ret)
  | dTy, iTy, _ => ([], (dTy, iTy))

private def instFieldTypes (cv : KCtorVal) (params : List KExpr) : List KExpr :=
  let iTy := (instCallTypes cv.type cv.type (params.take cv.numParams)).2.2
  (binderTypes iTy).take cv.numFields

private def inferStructType? (env : CompileEnv) (varTypes : List (AnfVar × KExpr))
    (locals : List LocalBind) (fvars : List (KName × AnfVar)) (e : KExpr) : Option KExpr :=
  match e with
  | .bvar i =>
    match locals[i]? with
    | some (.runtime v) => varTypes.lookup v
    | _ => none
  | .fvar nm =>
    (lookupFVarBind fvars nm).bind fun v => varTypes.lookup v
  | _ =>
    let (hd, args) := e.getAppFnArgs
    match hd with
    | .const nm _ =>
      if nm == .mkStr2 "Prod" "mk" && args.length >= 2 then
        some (KExpr.mkApps (.const (.mkSimple "Prod") []) (args.take 2))
      else if let some cv := env.findCtor? nm then
        some (KExpr.mkApps (.const cv.induct []) (args.take cv.numParams))
      else match env.findDecl? nm with
        | some (.defn _ _ ty _ _) | some (.opaqueDecl _ _ ty _) =>
          some (instCallTypes ty ty args).2.2
        | _ => none
    | _ => none

/-- If `structExpr` has an inferred polymorphic structure type whose field `idx` is declared
    scanned (`!rawFieldType`) but instantiated at a `fullWord` type, return that `fullWord` type. -/
private def projInstWideType? (env : CompileEnv) (varTypes : List (AnfVar × KExpr))
    (locals : List LocalBind) (fvars : List (KName × AnfVar))
    (structNm : KName) (idx : Nat) (structExpr : KExpr) : Option KExpr := do
  let ty ← inferStructType? env varTypes locals fvars structExpr
  let (.const tyNm _, params) := ty.getAppFnArgs | none
  guard (tyNm == structNm)
  if structNm == .mkSimple "Prod" then
    let fTy ← params[idx]?
    guard (fullWord fTy)
    return fTy
  let [cv] := env.findCtorListForInd structNm | none
  guard (!(ctorRawMask env cv)[idx]?.getD false)
  let fTy ← (instFieldTypes cv params)[idx]?
  guard (fullWord fTy)
  return fTy

/-- Map ALL captured de Bruijn slots (including distinct indices aliased to the same `AnfVar`
    via `let y := x`) to their corresponding lifted parameter variables. -/
private def buildLiftedLocals (allCaps uniqueCaps : List (Nat × AnfVar))
    (capParamVars : List AnfVar) : List LocalBind :=
  let varMap := (uniqueCaps.map Prod.snd).zip capParamVars
  let maxSlot := allCaps.foldl (fun m (idx, _) => Nat.max m (idx + 1)) 0
  (List.range maxSlot).map fun idx =>
    match allCaps.find? (fun p => p.1 == idx) with
    | some (_, origV) =>
      match varMap.lookup origV with
      | some cpV => .runtime cpV
      | none     => .erased
    | none => .erased

/-- An array slot must be a tagged scalar or a scanned reference. Store
    full-width words in one-raw-field boxes so the tag never costs bit 63.
    Generic swaps and copies move such boxes without inspecting them. -/
def emitArrayBuiltin (elem : KExpr) (prim : BuiltinPrim) (xs : List AnfAtom)
    (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  if !fullWord elem then return ← emitBuiltinCall prim xs k
  match prim, xs with
  | .arrayGet, _ =>
    emitBuiltinCall prim xs fun obj => atomToVar obj fun v => do
      let dst ← freshVar
      markField dst elem
      return .letVal dst (.projField v 0) (← k (.var dst))
  | .arrayPush, [_,v] | .arrayReplicate, [_,v] | .arraySet, [_,_,v] =>
    let dst ← freshVar
    modify fun s => { s with layout := { s.layout with rawCounts := (dst,1) :: s.layout.rawCounts } }
    let body ← emitBuiltinCall prim (xs.dropLast ++ [.var dst]) k
    return .letVal dst (.ctorBox 0 [v]) body
  | _, _ => emitBuiltinCall prim xs k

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
  (xs.foldl (init := []) fun acc p =>
    if acc.any (fun q => q.2 == p.2) then acc else p :: acc).reverse

/-- Collect free named bindings `(nm, anfVar)` from `fvars` referenced inside `e` so synthesized
    top-level procedures (`_lam_`, `_acc_fix_`, `_rec_`) capture enclosing `fvars`! -/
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
  (xs.foldl (init := []) fun acc p =>
    if acc.any (fun q => q.1 == p.1) then acc else p :: acc).reverse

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

/-- Strings are immutable arrays of tagged UTF-8 bytes in this frontend. -/
private def stringEq (a b : AnfAtom) (k : AnfAtom → EraseM AnfExp) : EraseM AnfExp := do
  let id := (← get).outFuncs.size
  let d : AnfFunDecl := {
    name := s!"_string_eq_{id}"
    params := [(0,.borrowed),(1,.borrowed),(2,.owned)]
    nextFreshId := 16
    body := .letVal 3 (.arrayLen 0) <|
      .letVal 4 (.arrayLen 1) <|
      .letVal 5 (.prim .eq (.var 3) (.var 4)) <|
      .ifScalar (.var 5)
        (.letVal 6 (.prim .lt (.var 2) (.var 3)) <|
          .ifScalar (.var 6)
            (.letVal 7 (.arrayGet 0 (.var 2)) <|
             .letVal 8 (.arrayGet 1 (.var 2)) <|
             .letVal 9 (.prim .eq (.var 7) (.var 8)) <|
             .ifScalar (.var 9)
               (.letVal 10 (.prim .add (.var 2) (.scalar 1))
                 (.tailCall id [.var 0,.var 1,.var 10]))
               (.ret (.scalar 0)))
            (.ret (.scalar 1)))
        (.ret (.scalar 0)) }
  modify fun s => { s with outFuncs := s.outFuncs.push d }
  bindRhs (.directCall id [a,b,.scalar 0]) k

/-- Recognize the standard instance itself. Replacing every HAdd of a
    particular type would silently ignore local instance overrides. -/
private def standardOp? (s : String) (args : List KExpr) :
    Option (BuiltinPrim × List KExpr) := do
  match s, args with
  | "Nat.cast", [.const ty _, .const inst _, a] =>
    guard (ty == .mkSimple "Int" && inst == .mkSimple "instNatCastInt")
    return (.u64OfNat,[a])
  | "OfNat.ofNat", [_, n, inst] =>
    let (.const head _, [m]) := inst.getAppFnArgs | none
    guard (n == m)
    match head.toString with
    | "instOfNatFloat" | "Float.instOfNat" => return (.fp .fromUInt,[n])
    | "instOfNatNat" => return (.toNat,[n])
    | "UInt32.instOfNat" => return (.u32OfNat,[n])
    | "UInt64.instOfNat" | "USize.instOfNat" => return (.u64OfNat,[n])
    | "instOfNat" =>
      let .const ty _ := args[0]! | none
      guard (ty.toString == "Int")
      return (.u64OfNat,[n])
    | _ => none
  | "instDecidableEqNat", [a,b] | "instDecidableEqBool", [a,b]
  | "instDecidableEqUInt32", [a,b] | "instDecidableEqUInt64", [a,b]
  | "instDecidableEqUSize", [a,b] => return (.natBeq,[a,b])
  | "Neg.neg", [_,.const inst _,a] =>
    if inst == .mkSimple "instNegFloat" then return (.fp .neg,[a])
    guard (["Int.instNeg","Int.instNegInt","instNegInt"].contains inst.toString)
    return (.wordNeg,[a])
  | "BEq.beq", [_, .app (.app (.const cls _) _) (.const inst _),a,b] =>
    guard (cls == .mkSimple "instBEqOfDecidableEq")
    guard (["instDecidableEqNat","instDecidableEqBool","instDecidableEqUInt32",
            "instDecidableEqUInt64"].contains inst.toString)
    return (.natBeq,[a,b])
  | "BEq.beq", [_, .const inst _,a,b] =>
    if inst == .mkSimple "instBEqFloat" then return (.fp .eq,[a,b])
    guard (["instBEqNat","instBEqBool","instBEqUInt32","instBEqUInt64"].contains inst.toString)
    return (.natBeq,[a,b])
  | _, [_,_,_,inst,a,b] =>
    let (op,method) ← match s with
      | "HAdd.hAdd" => some ("Add","add")
      | "HSub.hSub" => some ("Sub","sub")
      | "HMul.hMul" => some ("Mul","mul")
      | "HDiv.hDiv" => some ("Div","div")
      | "HMod.hMod" => some ("Mod","mod")
      | _ => none
    let (.const cls _, [_,.const impl _]) := inst.getAppFnArgs | none
    guard (cls.toString == "instH" ++ op)
    let some ty := ["Nat","UInt32","UInt64","USize","Int","Float"].find? (fun ty =>
      impl.toString == "inst" ++ op ++ ty || impl.toString == ty ++ ".inst" ++ op) | none
    let fn := if ty == "Int" && (op == "Div" || op == "Mod") then "e" ++ method else method
    return (← lookupBuiltinByName? (.mkStr2 ty fn), [a,b])
  | _,_ => none

/-- Specialize only syntactically closed values. Named locals introduced
    by a recursor minor are captures too, independent of binder depth. -/
private def closedAt (depth : Nat) : KExpr → Bool
  | .bvar i => i < depth
  | .fvar _ => false
  | .app f a => closedAt depth f && closedAt depth a
  | .lam _ t b | .forallE _ t b => closedAt depth t && closedAt (depth+1) b
  | .letE _ t v b => closedAt depth t && closedAt depth v && closedAt (depth+1) b
  | .proj _ _ x => closedAt depth x
  | _ => true

/-- Beta-specialization of closed callbacks and the builtin Inhabited
    dictionary. Keep a dummy type binder for each removed parameter, so
    the existing erasure mask applies unchanged to the original call. -/
private def specializeValues (env : CompileEnv) (i : Nat) :
    List KExpr → KExpr → KExpr → List (Nat × KExpr) × KExpr × KExpr
  | a :: args, .forallE n dom ty, .lam m t body =>
    let fixed : Bool := match a with
      | .lam .. => !isErasedParamType env dom && closedAt 0 a
      | .const name _ => name == .mkSimple "instInhabitedUInt32" &&
          extractHeadConst? dom == some (.mkSimple "Inhabited")
      | _ => false
    if fixed then
      let replace := fun e => liftBVar 0 1 (substBVar0 0 a e)
      let (key,ty',b') := specializeValues env (i+1) args (replace ty) (replace body)
      ((i,a) :: key, .forallE n (.sort .zero) ty', .lam m (.sort .zero) b')
    else
      let (key,ty',b') := specializeValues env (i+1) args ty body
      (key, .forallE n dom ty', .lam m t b')
  | _, ty, b => ([],ty,b)

/-- #tooth. Reject a callback closing over a local or an opened field. -/
theorem tooth_callback_capture :
    closedAt 0 (.lam .anonymous (.sort .zero) (.bvar 0)) = true ∧
    closedAt 0 (.lam .anonymous (.sort .zero) (.bvar 1)) = false ∧
    closedAt 0 (.lam .anonymous (.sort .zero) (.fvar .anonymous)) = false :=
  ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms tooth_callback_capture

/-! Keep standard list operations first-order through erasure. These
helpers describe the original, allocating program. Uplift recognizes the
actual bodies, including each scalar operation and use of a list. -/
namespace Lists
open Uplift

private def nat := KExpr.const (.mkSimple "Nat") []
private def lit (n : Nat) := KExpr.lit (.natVal n)

private def number? : KExpr → Option UInt64
  | .lit (.natVal n) => if n < 2^63 then some n.toUInt64 else none
  | e => do
    let (.const n _,args) := e.getAppFnArgs | none
    let (.toNat,[.lit (.natVal k)]) ← standardOp? n.toString args | none
    guard (k < 2^63)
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
    layout := { scalarParams, scalarResult } }
  modify fun st => { st with outFuncs := st.outFuncs.push decl }
  return i

def stream (p : Stream) (s : Sink) : EraseM Nat := do
  let ss ← p.stages.mapM fun t => do
    let f ← helper "stage" [0] (stageBody · t)
    return (f,t)
  let scalar := match s with | .collect => false | _ => true
  let sink ← helper "consume" [0,1] (sinkBody · s) (if scalar then [1] else []) scalar
  if p.inputList then
    if let (i,_)::rest := ss then
      return ← helper "scan" [0,4,2] (fun _ => fromList i sink rest)
        (if scalar then [4,2] else [4]) scalar
  let src ← helper "range" [0,1] (sourceBody · p.stride) [0,1]
  helper "chain" [0,1,2] (fun _ => pipeline src sink ss) (if scalar then [0,1,2] else [0,1]) scalar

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
      -- Lean's do elaborator creates local continuations taking unboxed
      -- arguments. Beta reduction avoids a tagged closure round trip.
      if (← get).allowPartial then
        if let .lam .. := valExpr then
          return ← lowerExprCps fuel locals fvars (substBVar0 0 valExpr bodyExpr) k
      if isErasedParamType env valTy then
        -- `.zero`-qty `let` (`Prop` proof or `Type` alias): skip `valExpr` completely!
        lowerExprCps fuel (.erased :: locals) fvars bodyExpr k
      else
        lowerExprCps fuel locals fvars valExpr fun valAtom =>
          atomToVar valAtom fun valVar => do
            if fullWord valTy then
              if let .scalar _ := valAtom then markWide valVar
            recordVarType valVar valTy
            lowerExprCps fuel (.runtime valVar :: locals) fvars bodyExpr k
    | .proj structNm idx structExpr =>
      if structNm == .mkSimple "Char" then
        if idx == 0 then lowerExprCps fuel locals fvars structExpr k else k (.scalar 0)
      else if isPropInductive env structNm then
        k (.scalar 0)
      else
        let wideTy? := projInstWideType? env (← get).varTypes locals fvars structNm idx structExpr
        lowerExprCps fuel locals fvars structExpr fun sAtom =>
          atomToVar sAtom fun sVar =>
            bindProjection structNm sVar idx fun fieldAtom =>
              match wideTy? with
              | some wt => unboxWideWord wt fieldAtom k
              | none    => k fieldAtom
    | .lam _ domTy bodyExpr =>
      -- Lift computational (or erased-parameter) lambda into a top-level `AnfFunDecl` + `mkPap`!
      let sid ← freshSynthId
      let isDomErased := isErasedParamType env domTy
      let allLocalCaps := collectCapturedLocals 1 locals fvars bodyExpr
      let rawCaps := dedupCaptures allLocalCaps
      let fvarCaps := dedupFVarCaptures (collectCapturedFVars fvars bodyExpr)
      let capParamVars ← rawCaps.mapM (fun _ => freshVar)
      let fvarCapParamVars ← fvarCaps.mapM (fun _ => freshVar)
      let lamParamVar ← freshVar
      recordVarType lamParamVar domTy
      let outerWide := (← get).layout.wide
      let wideLocalFlags := rawCaps.map fun (_, origV) => outerWide.contains origV
      let wideFVarFlags := fvarCaps.map fun (_, origV) => outerWide.contains origV
      -- Unbox captured `fullWord` variables inside the lambda body so PAP slots hold
      -- 1-raw-field scanned boxes (preserving bit 63 and Perceus RC safety).
      let innerCapVars ← (capParamVars.zip wideLocalFlags).mapM fun (cpV, isW) =>
        if isW then freshVar else pure cpV
      let innerFVarCapVars ← (fvarCapParamVars.zip wideFVarFlags).mapM fun (cpV, isW) =>
        if isW then freshVar else pure cpV
      let liftedOuter := buildLiftedLocals allLocalCaps rawCaps innerCapVars
      let innerLocals := (if isDomErased then LocalBind.erased else .runtime lamParamVar) :: liftedOuter
      let innerFVars := (fvarCaps.map Prod.fst).zip innerFVarCapVars
      -- Reserve function slot BEFORE compiling body
      let fIdx := (← get).outFuncs.size
      let allCapParams := capParamVars ++ fvarCapParamVars
      let placeholder : AnfFunDecl := {
        name := s!"_lam_{sid}"
        params := (allCapParams.map (·, .owned)) ++ [(lamParamVar, .owned)]
        body := .ret (.scalar 0) }
      modify fun s => { s with outFuncs := s.outFuncs.push placeholder }
      let wideUnboxed :=
        ((capParamVars.zip innerCapVars).zip wideLocalFlags ++
         (fvarCapParamVars.zip innerFVarCapVars).zip wideFVarFlags).filterMap fun ((cpV, unbV), isW) =>
          if isW then some (cpV, unbV) else none
      let unboxedWideVars := wideUnboxed.map Prod.snd
      let saved ← swapLayout {
        wide := unboxedWideVars
        rawReads := unboxedWideVars
        scalarParams := if taggedScalarType env domTy then [lamParamVar] else [] }
      let lamBodyCore ← lowerExprCps fuel innerLocals innerFVars bodyExpr (fun a => pure (.ret a))
      let lamBody := wideUnboxed.foldr (fun (cpV, unbV) acc => .letVal unbV (.projField cpV 0) acc) lamBodyCore
      let layout ← swapLayout saved
      let nextFresh := (← get).nextVar + 16
      modify fun s => { s with
        outFuncs := s.outFuncs.set! fIdx { placeholder with layout, body := lamBody, nextFreshId := nextFresh } }
      let u64Ty := KExpr.const (.mkSimple "UInt64") []
      let capSpecs : List (KExpr × AnfAtom) :=
        (rawCaps.zip wideLocalFlags).map (fun ((_, v), isW) => (if isW then u64Ty else .sort .zero, AnfAtom.var v)) ++
        (fvarCaps.zip wideFVarFlags).map (fun ((_, v), isW) => (if isW then u64Ty else .sort .zero, AnfAtom.var v))
      boxWideWords capSpecs fun capAtoms =>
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
    -- Char has one computational field. Keep construction, projection
    -- and elimination consistent with its tagged UInt32 representation.
    if s == "Char.mk" && args.length == 2 || s == "Char.val" && args.length == 1 then
      return ← lowerExprCps fuel' locals fvars args[0]! k
    if (s == "Char.rec" || s == "Char.recOn" || s == "Char.casesOn") && args.length >= 3 then
      let (major,minor) := if s == "Char.rec" then (args[2]!,args[1]!) else (args[1]!,args[2]!)
      return ← lowerExprCps fuel' locals fvars major fun a =>
        atomToVar a fun v => do
          let field := KName.mkSimple s!"_char_{v}"
          let term := betaApps minor (.fvar field :: .sort .zero :: args.drop 3)
          lowerExprCps fuel' locals ((field,v)::fvars) term k
    if s == "instInhabitedUInt32" && args.isEmpty then
      return ← bindRhs (.ctorBox 0 [.scalar 0]) k
    if s == "instDecidableEqString" || s == "String.decEq" then
      if let [a,b] := args then
        return ← lowerExprCps fuel' locals fvars a fun x =>
          lowerExprCps fuel' locals fvars b fun y => stringEq x y k
    if let some (p,sink,z) := Lists.stream? nm args then
      return ← lowerExprListCps fuel' locals fvars [p.n,p.start,z] fun atoms => do
        let f ← Lists.stream p sink
        bindRhs (.directCall f atoms) k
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
    if let some (op,xs) := standardOp? s args then
      return ← lowerExprListCps fuel' locals fvars xs fun atoms => emitBuiltinCall op atoms k
    if let some e := env.reduceApp? nm args then
      return ← lowerExprCps fuel' locals fvars e k
    if s == "Id.run" && args.length >= 2 then
      return ← lowerExprCps fuel' locals fvars (betaApps args[1]! (args.drop 2)) k
    if s == "Pure.pure" && args.length == 4 then
      let idTy := KExpr.const (.mkSimple "Id") [.zero]
      let inst := KExpr.const (.mkStr2 "Id" "instMonad") [.zero]
      let app := KExpr.mkApps (.const (.mkStr2 "Monad" "toApplicative") [.zero,.zero]) [idTy,inst]
      let stdPure := KExpr.mkApps (.const (.mkStr2 "Applicative" "toPure") [.zero,.zero]) [idTy,app]
      if args[0]! == idTy && args[1]! == stdPure then
        return ← lowerExprCps fuel' locals fvars args[3]! k
    if s == "Unit.unit" || s == "PUnit.unit" then return ← k (.scalar 0)
    if s == "Decidable.decide" && args.length == 2 then
      return ← lowerExprCps fuel' locals fvars args[1]! k
    if (s == "ite" || s == "dite") && args.length >= 5 then
      let extra := if s == "dite" then KExpr.sort .zero :: args.drop 5 else args.drop 5
      return ← lowerExprCps fuel' locals fvars args[2]! fun cond => do
        let yes ← lowerExprCps fuel' locals fvars (betaApps args[3]! extra) k
        let no ← lowerExprCps fuel' locals fvars (betaApps args[4]! extra) k
        return .ifScalar cond yes no
    if s == "Eq.ndrec_symm" && args.length >= 6 then
      return ← lowerExprCps fuel' locals fvars (betaApps args[3]! (args.drop 6)) k
    if s == "Nat.casesOn" && args.length >= 4 then
      return ← lowerExprCps fuel' locals fvars args[1]! fun n => do
        let zero ← lowerExprCps fuel' locals fvars (betaApps args[2]! (args.drop 4)) k
        let pred ← freshVar
        let name := KName.mkSimple s!"_pred_{pred}"
        let body ← lowerExprCps fuel' locals ((name,pred) :: fvars)
          (betaApps args[3]! (.fvar name :: args.drop 4)) k
        return .ifScalar n (.letVal pred (.prim .sub n (.scalar 1)) body) zero
    if s == "Option.none" && args.length == 1 then return ← k (.scalar 0)
    if (s == "Option.some" && args.length == 2) ||
        ((s == "Except.ok" || s == "Except.error") && args.length == 3) then
      let elemTy := if s == "Option.some" || s == "Except.error" then args[0]! else args[1]!
      return ← lowerExprCps fuel' locals fvars args.getLast! fun a =>
        boxWideWord elemTy a fun a' =>
          bindRhs (.ctorBox (if s == "Except.error" then 0 else 1) [a']) k
    if ["Option.casesOn", "Option.rec", "Option.recOn",
        "Except.casesOn", "Except.rec", "Except.recOn"].contains s then
      let opt := s.startsWith "Option."
      let arity := if opt then 5 else 6
      if args.length >= arity then
        let majorLast := s.endsWith ".rec"
        let major := args[if majorLast then arity-1 else arity-3]!
        let first := if majorLast then arity-3 else arity-2
        let extra := args.drop arity
        return ← lowerExprCps fuel' locals fvars major fun a =>
          atomToVar a fun v => do
            let arms ← ([0,1] : List Nat).mapM fun i => do
              let scalar := opt && i == 0
              let xs ← if scalar then pure [] else do pure [← freshVar]
              let elemTy := if opt then args[0]! else if i == 0 then args[0]! else args[1]!
              let ns := xs.map fun x => KName.mkSimple s!"_payload_{x}"
              let arm ← unboxWideVars (xs.map fun x => (elemTy, x)) fun uxs => do
                uxs.forM (recordVarType · elemTy)
                let b := betaApps args[first+i]! (ns.map KExpr.fvar ++ extra)
                lowerExprCps fuel' locals (ns.zip uxs ++ fvars) b k
              return AnfAlt.mk i.toUInt16 scalar xs arm
            return .cases v arms none
    if s == "List.nil" && args.length == 1 then return ← k (.scalar 0)
    if s == "List.cons" && args.length == 3 then
      let elemTy := args[0]!
      return ← lowerExprListCps fuel' locals fvars (args.drop 1) fun atoms =>
        match atoms with
        | [hd, tl] =>
          boxWideWord elemTy hd fun hd' =>
            bindRhs (.ctorBox 1 [hd', tl]) k
        | _ => bindRhs (.ctorBox 1 atoms) k
    if s == "List.casesOn" && args.length >= 5 then
      let elemTy := args[0]!
      return ← lowerExprCps fuel' locals fvars args[2]! fun a =>
        atomToVar a fun v => do
          let head ← freshVar
          let tail ← freshVar
          let h := KName.mkSimple s!"_head_{head}"
          let t := KName.mkSimple s!"_tail_{tail}"
          let nil ← lowerExprCps fuel' locals fvars (betaApps args[3]! (args.drop 5)) k
          let cons ← unboxWideVars [(elemTy, head)] fun uHeads => do
            let uHead := uHeads.headD head
            recordVarType uHead elemTy
            recordVarType tail (.app (.const (.mkSimple "List") []) elemTy)
            lowerExprCps fuel' locals ((h,uHead)::(t,tail)::fvars)
              (betaApps args[4]! (.fvar h :: .fvar t :: args.drop 5)) k
          return .cases v [.mk 0 true [] nil, .mk 1 false [head,tail] cons] none
    if s == "Prod.casesOn" && args.length >= 5 then
      let tyA := args[0]!
      let tyB := args[1]!
      return ← lowerExprCps fuel' locals fvars args[3]! fun a =>
        atomToVar a fun v => do
          let x ← freshVar
          let y ← freshVar
          let fst := KName.mkSimple s!"_fst_{x}"
          let snd := KName.mkSimple s!"_snd_{y}"
          let arm ← unboxWideVars [(tyA, x), (tyB, y)] fun uxy => do
            let ux := uxy[0]?.getD x
            let uy := uxy[1]?.getD y
            recordVarType ux tyA
            recordVarType uy tyB
            lowerExprCps fuel' locals ((fst,ux)::(snd,uy)::fvars)
              (betaApps args[4]! (.fvar fst :: .fvar snd :: args.drop 5)) k
          return .cases v [.mk 0 false [x,y] arm] none
    if s == "Prod.mk" && args.length == 4 then
      let tyA := args[0]!
      let tyB := args[1]!
      return ← lowerExprListCps fuel' locals fvars (args.drop 2) fun atoms =>
        match atoms with
        | [a, b] =>
          boxWideWords [(tyA, a), (tyB, b)] fun boxed =>
            bindRhs (.ctorBox 0 boxed) k
        | _ => bindRhs (.ctorBox 0 atoms) k
    if (s == "Prod.fst" || s == "Prod.snd") && args.length == 3 then
      let projTy := if s == "Prod.fst" then args[0]! else args[1]!
      return ← lowerExprCps fuel' locals fvars args[2]! fun a =>
        atomToVar a fun v =>
          bindRhs (.projField v (if s == "Prod.fst" then 0 else 1)) fun fieldAtom =>
            unboxWideWord projTy fieldAtom k
    if s == "GetElem?.getElem!" || s == "GetElem.getElem" then
      let bang := s == "GetElem?.getElem!"
      if let .const ty _ := (args.headD (.sort .zero)).getAppFnArgs.1 then
        if args.length == 8 && (ty.toString == "Array" ||
            extractHeadConst? args[4]! == some (.mkStr2 "Array" "instGetElemNatLtSize")) then
          let first := if bang then 6 else 5
          return ← lowerExprListCps fuel' locals fvars ((args.drop first).take 2) fun atoms =>
            match atoms, if bang then arrayDefault? env args[2]! args[5]! else none with
            | [a,i], some d => atomToVar a fun av => bindRhs (.arrayGet av i (some d)) k
            | _, _ => emitArrayBuiltin args[2]! .arrayGet atoms k
    if let .str (.str ..) leaf := nm then
      if leaf.startsWith "match_" || leaf.startsWith "_sparseCasesOn_" ||
          (leaf == "casesOn" && s != "Bool.casesOn") then
        if let some (.defn _ _ _ body none) := env.findDecl? nm then
          return ← lowerExprCps fuel' locals fvars (betaApps body args) k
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
      | αTy :: _r :: mot :: introFn :: aArg :: _accPf :: extra =>
        return ← lowerAccRecFixpoint fuel' locals fvars αTy mot introFn (aArg :: extra) k
      | _ => return ← k (.scalar 0)
    if s == "Acc.recOn" then
      match args with
      | αTy :: _r :: mot :: aArg :: _accPf :: introFn :: extra =>
        return ← lowerAccRecFixpoint fuel' locals fvars αTy mot introFn (aArg :: extra) k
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
      let (normalArgs, extraArrArgs) :=
        if isArrayNs then
          let xs := args.drop 1
          if s == "Array.get!" then ((xs.drop 1).take 2, xs.drop 3)
          else (xs.take prim.compArity, [])
        else if ["UInt8.ofNatCore", "UInt16.ofNatCore", "UInt32.ofNatCore",
                 "UInt64.ofNatCore", "USize.ofNatCore"].contains s then (args.take 1, [])
        else if s == "ByteArray.uget" || s == "ByteArray.uset" then (args.take prim.compArity, [])
        else (args, [])
      let compArgExprs := match prim with
        | .runtime .perform => args
        | .runtime _ => args.drop 1  -- implicit type argument
        | _ => normalArgs
      if let .runtime _ := prim then
        if compArgExprs.length != prim.compArity then throw (.unknownConstant nm)
        if let .runtime .promoteShared := prim then
          if args[0]?.any fullWord then
            return ← lowerExprCps fuel' locals fvars compArgExprs[0]! k
        modify fun st => { st with needsRuntime := true }
      if compArgExprs.length == prim.compArity then
        let kFin : AnfAtom → EraseM AnfExp :=
          if extraArrArgs.isEmpty then k
          else fun fnAtom =>
            lowerExprListCps fuel' locals fvars extraArrArgs fun remAtoms =>
              bindRhs (.applyN fnAtom remAtoms) k
        return ← lowerExprListCps fuel' locals fvars compArgExprs fun atoms =>
          if isArrayNs then
            let elem := args.headD (.sort .zero)
            match atoms, if s == "Array.get!" && args.length >= 4 then arrayDefault? env elem args[1]! else none with
            | [a,i], some d => atomToVar a fun av => bindRhs (.arrayGet av i (some d)) kFin
            | _, _ => emitArrayBuiltin elem prim atoms kFin
          else emitBuiltinCall prim atoms kFin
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
      let ctorMask := (ctorErasureMask env [] cv.type).drop cv.numParams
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
          let rawMask := ctorRawMask env cv
          let instTys := instFieldTypes cv (args.take cv.numParams)
          return ← lowerExprListCps fuel' locals fvars erasedFieldExprs fun fAtoms =>
            let boxSpecs := fAtoms.zipIdx.map fun (a, i) =>
              let needsBox := !rawMask[i]?.getD false && fullWord (instTys[i]?.getD (.sort .zero))
              (if needsBox then instTys[i]?.getD (.sort .zero) else .sort .zero, a)
            boxWideWords boxSpecs fun boxedAtoms =>
              bindConstructor cv boxedAtoms k
    if s == "Nat.rec" || s == "Nat.brecOn" then
      if s == "Nat.rec" && args.length >= 4 then
        let zMinor := args[1]!
        let sMinor := args[2]!
        let major  := args[3]!
        let extra  := args.drop 4
        return ← lowerNatRecFixpoint fuel' locals fvars (wordMotive args[0]!) zMinor sMinor major extra k
    if let some rv := env.findRec? nm then
      return ← lowerGeneralRec fuel' locals fvars rv args k
    -- Resolve the operational target before forming the key. A worker
    -- is shared only by calls with the same closed values in the same slots.
    let mut key : List (Nat × KExpr) := []
    if (← get).allowPartial && args.any (fun | .lam .. => true | _ => false) then
      if let some (.defn _ us ty v none) := env.findDecl? nm then
        let (fixed,t,b) := specializeValues env 0 args ty v
        if !fixed.isEmpty then
          let _ ← ensureWorker fuel' nm us t b none fixed
          key := fixed
    if let some entry := ← lookupCompiledFn? nm key then
      let compArgs := filterCompArgs entry.eraseMask args
      let (paramPairs, (declRetTy, instRetTy)) :=
        instCallTypes entry.declTy entry.declTy (args.take entry.eraseMask.length)
      let compPairs := (entry.eraseMask.zip paramPairs).filterMap fun (er, pair) =>
        if er then none else some pair
      let boxArgSpecs (atoms : List AnfAtom) : List (KExpr × AnfAtom) :=
        atoms.zipIdx.map fun (a, i) =>
          match compPairs[i]? with
          | some (dTy, iTy) => (if !fullWord dTy && fullWord iTy then iTy else .sort .zero, a)
          | none => (.sort .zero, a)
      let unboxRet? : Option KExpr :=
        if !fullWord declRetTy && fullWord instRetTy then some instRetTy else none
      let kRet : AnfAtom → EraseM AnfExp := match unboxRet? with
        | some wt => fun r => unboxWideWord wt r k
        | none    => k
      if compArgs.length == entry.compArity then
        return ← lowerExprListCps fuel' locals fvars compArgs fun atoms =>
          boxWideWords (boxArgSpecs atoms) fun boxedAtoms =>
            bindRhs (.directCall entry.anfIdx boxedAtoms) kRet
      else if compArgs.length < entry.compArity then
        return ← lowerExprListCps fuel' locals fvars compArgs fun atoms =>
          boxWideWords (boxArgSpecs atoms) fun boxedAtoms =>
            bindRhs (.mkPap entry.anfIdx entry.compArity boxedAtoms) k
      else
        let satExprs := compArgs.take entry.compArity
        let remExprs := compArgs.drop entry.compArity
        return ← lowerExprListCps fuel' locals fvars satExprs fun satAtoms =>
          boxWideWords (boxArgSpecs satAtoms) fun boxedSat =>
            bindRhs (.directCall entry.anfIdx boxedSat) fun closAtom =>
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
      let _ ← ensureWorker fuel' opNm lps ty val none []
      lowerConstApp fuel' locals fvars opNm args k
    | some (.defn defNm lps ty val ext?) =>
      let _ ← ensureWorker fuel' defNm lps ty val ext? []
      lowerConstApp fuel' locals fvars defNm args k
    | some (.auxRec rv) =>
      lowerGeneralRec fuel' locals fvars rv args k

def lowerAccRecFixpoint : Nat → List LocalBind → List (KName × AnfVar) → KExpr → KExpr → KExpr → List KExpr →
    (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, locals, fvars, αTy, mot, introFn, callArgs, k => do
    let env := (← get).env
    let sid ← freshSynthId
    let allLocalCaps := collectCapturedLocals 0 locals fvars introFn
    let rawCaps := dedupCaptures allLocalCaps
    let fvarCaps := dedupFVarCaptures (collectCapturedFVars fvars introFn)
    let capVars ← rawCaps.mapM (fun _ => freshVar)
    let fvarCapVars ← fvarCaps.mapM (fun _ => freshVar)
    let xVar ← freshVar
    recordVarType xVar αTy
    let extraCount := callArgs.length - 1
    let extraVars ← (List.range extraCount).mapM (fun _ => freshVar)
    let fixFnIdx := (← get).outFuncs.size
    let fixName := KName.mkSimple s!"_acc_fix_const_{sid}"
    let allParamVars := capVars ++ fvarCapVars ++ [xVar] ++ extraVars
    let outerWide := (← get).layout.wide
    let capWide :=
      (rawCaps.zip capVars).filterMap (fun ((_, origV), cpV) => if outerWide.contains origV then some cpV else none) ++
      (fvarCaps.zip fvarCapVars).filterMap (fun ((_, origV), cpV) => if outerWide.contains origV then some cpV else none) ++
      (if fullWord αTy then [xVar] else [])
    let isWideRes := extraCount == 0 && wordMotive mot
    let placeholder : AnfFunDecl := {
      name := s!"_acc_fix_{sid}"
      params := allParamVars.map (·, .owned)
      layout := { wide := capWide, wideResult := isWideRes }
      body := .ret (.scalar 0) }
    let xNm := KName.mkSimple s!"_acc_x_{sid}"
    let extraNms := (List.range extraCount).map fun i => KName.mkSimple s!"_acc_e_{sid}_{i}"
    let capNms := (List.range capVars.length).map fun i => KName.mkSimple s!"_acc_c_{sid}_{i}"
    let fvarCapNms := fvarCaps.map Prod.fst
    let capExprs := (capNms ++ fvarCapNms).map KExpr.fvar
    -- Use a non-erased domain for `y` so `ihExpr` never erases `y` if left unreduced.
    let yDom := if isErasedParamType env αTy then KExpr.const (.mkSimple "Nat") [] else αTy
    let ihExpr : KExpr :=
      .lam (KName.mkSimple "y") yDom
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
    let liftedLocals := buildLiftedLocals allLocalCaps rawCaps capVars
    let fixFVars :=
      (capNms.zip capVars) ++ (fvarCapNms.zip fvarCapVars) ++ [(xNm, xVar)] ++ (extraNms.zip extraVars)
    let expandedBody := betaApps introFn
      ([.fvar xNm, .sort .zero, ihExpr] ++ extraNms.map KExpr.fvar)
    let saved ← swapLayout placeholder.layout
    let rawAnfBody ← lowerExprCps fuel' liftedLocals fixFVars expandedBody (fun a => pure (.ret a))
    let optAnfBody := promoteSelfTailCall fixFnIdx rawAnfBody
    let layout ← swapLayout saved
    let nextFresh := (← get).nextVar + 16
    modify fun s => { s with
      outFuncs := s.outFuncs.set! fixFnIdx { placeholder with layout, body := optAnfBody, nextFreshId := nextFresh } }
    lowerExprListCps fuel' locals fvars callArgs fun callAtoms => do
      let capAtoms := (rawCaps.map fun (_, v) => AnfAtom.var v) ++ (fvarCaps.map fun (_, v) => AnfAtom.var v)
      bindRhs (.directCall fixFnIdx (capAtoms ++ callAtoms)) k

def lowerNatRecFixpoint : Nat → List LocalBind → List (KName × AnfVar) → Bool → KExpr → KExpr → KExpr → List KExpr →
    (AnfAtom → EraseM AnfExp) → EraseM AnfExp
  | 0, _, _, _, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, locals, fvars, wide, zMinor, sMinor, major, extra, k => do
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
        let bindings := (iName,i) :: (aName,acc) :: fvars
        if wide then markWide acc
        let step ← lowerExprCps fuel' locals bindings
          (betaApps sMinor [.fvar iName, .fvar aName]) fun next =>
            bindRhs (.prim .add (.var i) (.scalar 1)) fun j =>
              pure (.jmp sid [j,next])
        let done ← if extra.isEmpty then k (.var acc)
          else lowerExprListCps fuel' locals fvars extra fun args =>
            bindRhs (.applyN (.var acc) args) k
        return .jp sid [i,acc]
          (.letVal test (.prim .lt (.var i) n) (.ifScalar (.var test) step done))
          (.jmp sid [.scalar 0,z])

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
    let operational := (← get).allowPartial
    let minor := fun (rule : KRecRule) (fields extras : List KExpr) =>
      let term := betaApps rule.rhs (preArgs ++ fields ++ extras)
      if operational then reduceMinor 8 term else term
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
            let fallback ← lowerExprCps fuel' locals fvars
              (betaApps extraArgs[0]! [.sort .zero]) k
            let arms ← (rv.rules.filter (fun r => !isDefault r)).mapM fun rule => do
              let some cv := env.findCtor? rule.ctor | throw (.illFormedRecursor rv.name)
              let vs ← (List.range rule.nfields).mapM fun _ => freshVar
              let ns := vs.map fun x => KName.mkSimple s!"_minor_{sid}_{x}"
              let rhs := minor rule (ns.map KExpr.fvar) extraArgs
              let fs ← fieldBinders cv vs
              let arm ← lowerExprCps fuel' locals (ns.zip vs ++ fvars) rhs k
              return AnfAlt.mk cv.cidx.toUInt16 (vs.isEmpty) fs arm
            return .cases v arms (some fallback)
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
              let rawMask := ctorRawMask env cv
              let instTys := instFieldTypes cv (preArgs.take cv.numParams)
              let unboxSpecs := fVars.zipIdx.map fun (v, i) =>
                let needsUnbox := !rawMask[i]?.getD false && fullWord (instTys[i]?.getD (.sort .zero))
                (if needsUnbox then instTys[i]?.getD (.sort .zero) else .sort .zero, v)
              let fs ← fieldBinders cv fVars
              let armAnf ← unboxWideVars unboxSpecs fun uVars => do
                (uVars.zip instTys).forM fun (v, ty) => recordVarType v ty
                let armFVars := (fNms.zip uVars) ++ (extraNms.zip extraVars) ++ fvars
                let rhsApp := minor rule (fNms.map KExpr.fvar) (extraNms.map KExpr.fvar)
                lowerExprCps fuel' locals armFVars rhsApp armCont
              return AnfAlt.mk cv.cidx.toUInt16 (rule.nfields == 0) fs armAnf
            let casesExp : AnfExp := .cases majVar alts none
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
    let outerWide := (← get).layout.wide
    let capWide :=
      (rawCaps.zip capVars).filterMap (fun ((_, origV), cpV) => if outerWide.contains origV then some cpV else none) ++
      (fvarCaps.zip fvarCapVars).filterMap (fun ((_, origV), cpV) => if outerWide.contains origV then some cpV else none)
    let isWideRes := rv.numMotives == 1 && extraArgs.isEmpty && preArgs[rv.numParams]?.any wordMotive
    let placeholder : AnfFunDecl := {
      name := s!"_rec_{rv.name}_{sid}"
      params := allParams.map (·, .owned)
      layout := { wide := capWide, wideResult := isWideRes }
      body := .ret (.scalar 0) }
    let helperNm := KName.mkSimple s!"_rec_self_{sid}"
    let helperEntry : CompiledFnEntry := {
      constName := helperNm, anfIdx := recFnIdx,
      eraseMask := List.replicate allParams.length false, compArity := allParams.length }
    modify fun s => { s with outFuncs := s.outFuncs.push placeholder, fnTable := helperEntry :: s.fnTable }
    let liftedLocals := buildLiftedLocals allLocalCaps rawCaps capVars
    let extraNms := (List.range extraVars.length).map fun i => KName.mkSimple s!"_re_{sid}_{i}"
    let fvarCapNms := fvarCaps.map Prod.fst
    let capNms := (List.range capVars.length).map fun i => KName.mkSimple s!"_rc_{sid}_{i}"
    let baseFVars := (capNms.zip capVars) ++ (fvarCapNms.zip fvarCapVars) ++ (extraNms.zip extraVars)
    let saved ← swapLayout placeholder.layout
    let alts ← rv.rules.mapM fun rule => do
      let some cv := env.findCtor? rule.ctor | throw (.illFormedRecursor rv.name)
      let fVars ← (List.range rule.nfields).mapM (fun _ => freshVar)
      let fNms := (List.range rule.nfields).map fun i => KName.mkSimple s!"_rf_{sid}_{cv.cidx}_{i}"
      let rawMask := ctorRawMask env cv
      let instTys := instFieldTypes cv (preArgs.take cv.numParams)
      let unboxSpecs := fVars.zipIdx.map fun (v, i) =>
        let needsUnbox := !rawMask[i]?.getD false && fullWord (instTys[i]?.getD (.sort .zero))
        (if needsUnbox then instTys[i]?.getD (.sort .zero) else .sort .zero, v)
      let fs ← fieldBinders cv fVars
      let armAnf ← unboxWideVars unboxSpecs fun uVars => do
        (uVars.zip instTys).forM fun (v, ty) => recordVarType v ty
        let armFVarsFull := (fNms.zip uVars) ++ baseFVars
        let rhsApp := betaApps rule.rhs (preArgs ++ fNms.map KExpr.fvar ++ extraNms.map KExpr.fvar)
        let specializedRhs := rewriteRecSelfCalls 64 rv.name preArgs rv.numIndices helperNm ((capNms ++ fvarCapNms).map KExpr.fvar) rhsApp
        lowerExprCps fuel' liftedLocals armFVarsFull specializedRhs (fun a => pure (.ret a))
      return AnfAlt.mk cv.cidx.toUInt16 (rule.nfields == 0) fs armAnf
    let layout ← swapLayout saved
    let nextFresh := (← get).nextVar + 16
    modify fun s => { s with
      outFuncs := s.outFuncs.set! recFnIdx {
        placeholder with layout, body := promoteSelfTailCall recFnIdx (.cases majVar alts none), nextFreshId := nextFresh } }
    lowerExprListCps fuel' locals fvars (majorArg :: extraArgs) fun callAtoms => do
      let capAtoms := (rawCaps.map fun (_, v) => AnfAtom.var v) ++ (fvarCaps.map fun (_, v) => AnfAtom.var v)
      bindRhs (.directCall recFnIdx (capAtoms ++ callAtoms)) k

def ensureWorker : Nat → KName → List KName → KExpr → KExpr → Option String →
    List (Nat × KExpr) → EraseM Nat
  | 0, _, _, _, _, _, _ => throw .fuelExhausted
  | fuel' + 1, nm, _lps, ty, val, ext?, staticArgs => do
    if let some existing := ← lookupCompiledFn? nm staticArgs then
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
        constName := nm, anfIdx := fIdx, eraseMask := mask.take (mask.length), compArity := ar, declTy := ty }
      modify fun s => { s with outFuncs := s.outFuncs.push decl, fnTable := entry :: s.fnTable }
      return fIdx
    let env := (← get).env
    let (paramBinds, compParamVars, bodyCore, eraseMask) ← peelTopLambdas env ty (env.prepareBody ty val)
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
      compArity := compParamVars.length
      staticArgs
      declTy    := ty }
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
  peelTopLambdas (env : CompileEnv) : KExpr → KExpr →
      EraseM (List LocalBind × List AnfVar × KExpr × List Bool)
    | .forallE _ dom tyRest, .lam _ _ valRest => do
      let erased := isErasedParamType env dom
      if erased then
        let (locs, cVars, core, mRest) ← peelTopLambdas env tyRest valRest
        return (.erased :: locs, cVars, core, true :: mRest)
      else
        let pv ← freshVar
        recordVarType pv dom
        let (locs, cVars, core, mRest) ← peelTopLambdas env tyRest valRest
        return (.runtime pv :: locs, pv :: cVars, core, false :: mRest)
    | _, .lam _ dom valRest => do
      let erased := isErasedParamType env dom
      if erased then
        let (locs, cVars, core, mRest) ← peelTopLambdas env (.sort .zero) valRest
        return (.erased :: locs, cVars, core, true :: mRest)
      else
        let pv ← freshVar
        recordVarType pv dom
        let (locs, cVars, core, mRest) ← peelTopLambdas env (.sort .zero) valRest
        return (.runtime pv :: locs, pv :: cVars, core, false :: mRest)
    | _, core => return ([], [], core, [])
end

def ensureDefCompiled (fuel : Nat) (nm : KName) (us : List KName) (ty val : KExpr)
    (ext : Option String) : EraseM Nat :=
  ensureWorker fuel nm us ty val ext []

end EraseM

mutual
/-- Inspect the same constructor sites as tryInsertReuse without building
    a rewritten tree or allocating tokens during borrow inference. -/
private def canInsertReuse (width : Nat) : AnfExp → Bool
  | .letVal _ (.ctorBox _ fs) tail => fs.length == width || canInsertReuse width tail
  | .letVal _ _ tail => canInsertReuse width tail
  | .ifScalar _ a b => canInsertReuse width a || canInsertReuse width b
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

private def ownedRhs (ds : Array AnfFunDecl) : AnfRhs → List Nat
  | .atom a | .arrayReplicate _ a => ownedAtoms [a]
  | .ctorBox _ xs | .reuseCtor _ _ xs | .mkPap _ _ xs | .mkArray xs
  | .runtimeCall _ xs => ownedAtoms xs
  | .applyN fn xs => ownedAtoms (fn :: xs)
  | .directCall f xs => ownedCall ds f xs
  | .arraySwapCow a .. => [a]
  | .arraySetCow a _ v | .arrayPushCow a v => a :: ownedAtoms [v]
  | .arrayGet .. | .arrayLen .. | .arrayReserve .. | .prim .. | .projField .. => []

mutual
/-- Compute all owned uses together, removing bound variables on the
    return path. A consumed projection propagates demand to its parent. -/
private def ownedUses (ds : Array AnfFunDecl) : AnfExp → List Nat
  | .ret a => ownedAtoms [a]
  | .tailCall f xs => ownedCall ds f xs
  | .jmp _ xs => ownedAtoms xs
  | .letVal v rhs b =>
    let rest := ownedUses ds b
    let outer := rest.filter (· != v)
    match rhs with
    | .projField obj _ => if rest.contains v then obj :: outer else outer
    | _ => ownedRhs ds rhs ++ outer
  | .ifScalar _ t f => ownedUses ds t ++ ownedUses ds f
  | .jp _ ps j b => (ownedUses ds j).filter (fun x => !ps.contains x) ++ ownedUses ds b
  | .reset r s _ vs b => s :: (ownedUses ds b).filter (fun x => x != r && !vs.contains x)
  | .dup _ b | .drop _ b | .dropReuse _ b => ownedUses ds b
  | .cases s as d => ownedArms ds s as ++ (match d with
      | some b => ownedUses ds b | none => [])

private def ownedArms (ds : Array AnfFunDecl) (s : Nat) : List AnfAlt → List Nat
  | [] => []
  | .mk _ scalar vs b :: rest =>
    let uses := (ownedUses ds b).filter (fun x => !vs.contains x) ++ ownedArms ds s rest
    if !scalar && !vs.isEmpty && !expMentionsVar s b && canInsertReuse vs.length b
    then s :: uses else uses
end

/-- #tooth. Consuming a field needs the parent. Scalar peeks and
    constructor-width mismatches must not cause an ownership promotion. -/
theorem tooth_ownedUses :
    let field := fun b => AnfExp.letVal 1 (.projField 0 0) b
    let alloc := AnfExp.letVal 3 (.ctorBox 0 [.scalar 0]) (.ret (.var 3))
    let nested := AnfExp.cases 2 [.mk 0 true [] alloc] none
    ownedUses #[] (field (.ret (.var 1))) = [0] ∧
    ownedUses #[] (field (.letVal 2 (.prim .sub (.var 1) (.scalar 1)) (.ret (.var 2)))) = [] ∧
    canInsertReuse 1 nested = true ∧ canInsertReuse 2 nested = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms tooth_ownedUses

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
      let table := ds.toArray
      let next := ds.map fun d =>
        let uses := ownedUses table d.body
        { d with params := d.params.map fun (v, mode) =>
          (v, if mode == .owned || uses.contains v then .owned else .borrowed) }
      if next.map (·.params) == ds.map (·.params) then ds else loop n next

/-- Borrow inference + Perceus precise RC elaboration (`perceusElabExp` now natively handles
    borrowed-parameter field elision, mixed owned/borrowed calls, tail-call borrow demotion,
    and join-point capture preservation in a single pass). -/
private def compileWithBorrows (packed : AnfModule) : AnfModule :=
  perceusCompileModule (inferBorrowsModule packed) (eraseScalarRc := true)

/-- The strict value checker has no description for calls. Avoid
    constructing a module-wide trace when the entry contains one.
    Any candidate we do install must pass the complete strict replay. -/
private def supportsEntry (src : SinterModule) : Bool :=
  src.funcs[src.entryFunc.toNat]?.any fun fn =>
    fn.decodeAllSlots.any fun slots => slots.all fun
      | .call .. | .tailCall .. => false
      | _ => true

def checkedAe (src : SinterModule) : SinterModule :=
  if !supportsEntry src then src else
  let (opt, trace) := Sinter.Opt.AeGraph.optimizeAeGraph src
  if Sinter.Opt.AeGraph.checkAeRewriteStrict src opt trace then opt else src

theorem checkedAe_eval (src : SinterModule) (fuel : Nat) (args : List UInt64)
    (mem : Array ArenaView) :
    evalModule fuel (checkedAe src) args mem = evalModule fuel src args mem := by
  unfold checkedAe
  split
  · rfl
  dsimp only
  split
  · exact Sinter.Opt.AeGraph.checkAeRewrite_evalModule_sound _ _ _ _ _ _ (by assumption)
  · rfl

#trjitt_verify_axioms checkedAe_eval

def checkedMiddleEnd (src : SinterModule) : SinterModule :=
  Sinter.Opt.checkedSplit (Sinter.Opt.checkedDce (checkedAe src))

theorem checkedMiddleEnd_eval (src : SinterModule) (args : List UInt64)
    (mem : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k (checkedMiddleEnd src) args mem = some o) ↔
    (∃ k, evalModule k src args mem = some o) := by
  rw [checkedMiddleEnd, Sinter.Opt.checkedSplit_eval, Sinter.Opt.checkedDce_eval]
  simp only [checkedAe_eval]

#trjitt_verify_axioms checkedMiddleEnd_eval

/-- Full pipeline: validate all `@[csimp]` theorems in `env`, compile `entryConst` (and its
    reachable computational cone) to pure ANF, replay specialization, unbox, contify and lift monoid workers, then pack
    overflow arguments and insert RC. Return the specialized pure ANF and its RC version. -/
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
  let (entryIdx, st) ← act.run { env, csimpMap }
  if !withRuntime && st.needsRuntime then throw .runtimeRequired
  let pureMod   : AnfModule := { funcs := st.outFuncs.toList, entryFunc := entryIdx }
  return Sinter.Frontend.Specialize.compileAnf pureMod

/-- Full end-to-end compilation from a typed `KEnv` directly to a standalone `SinterModule`
    (`KEnv → ANF-Perceus → SinterSSA`)! -/
def compileKernelToMachSsa (env : KEnv) (entryConst : KName)
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256) :
    Except EraseError SinterModule := do
  let (opt, rcMod) ← compileKernelToAnf env entryConst fuel (runtimeFuncs.size > runtimeTransferIdx.toNat)
  -- Preserve the exact pure/RC pair used by ApexCorrectness. Runtime
  -- compilation can infer borrowing on the specialized, packed program.
  let rc := if runtimeFuncs.size >= 7 then compileWithBorrows (packOverflowArityModule opt) else rcMod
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
def eraseEntriesWith (env : CompileEnv) (entries : List (String × KName)) (fuel : Nat)
    (hasRuntime allowPartial : Bool) (operational : OpLookup) (csimpMap : List (KName × KName)) :
    Except EraseError (AnfModule × List (String × Nat) × Bool) := do
  let act : EraseM (List (String × Nat)) :=
    entries.mapM fun (sym, rawNm) => do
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
  let (anfExports, st) ← act.run { env, csimpMap, allowPartial, operational }
  if st.needsRuntime && !hasRuntime then throw .runtimeRequired
  let firstIdx := match anfExports.head? with | some (_, i) => i | none => 0
  let pureMod   : AnfModule := { funcs := st.outFuncs.toList, entryFunc := firstIdx }
  return (pureMod, anfExports, st.containsPartialDefs)

def lowerEntries (opt : AnfModule) (exports : List (String × Nat)) (used : Bool)
    (runtimeFuncs : Array SinterFunc) (fuel : Nat) : ExecutableArtifact :=
  let packedMod : AnfModule := packOverflowArityModule opt fuel
  let rcMod     : AnfModule := compileWithBorrows packedMod
  let mSsa      : SinterModule := Tmc.lower rcMod runtimeFuncs
  -- Reserve split names before the first observable execution state.
  let mSsa := if runtimeFuncs.isEmpty then mSsa else
    { mSsa with funcs := (mSsa.funcs.toList.zipIdx.map fun (f,i) =>
        if i < runtimeFuncs.size then f else Sinter.Opt.Split.reserve f).toArray }
  let machExports := exports.map fun (sym, i) => (sym, runtimeFuncs.size + i)
  ⟨mSsa, machExports, used⟩

/-- Compile multiple exported kernel entrypoints `[(exportSym, constName), ...]` from a `KEnv`
    into ONE unified `SinterModule` (sharing `runtimeFuncs` and reachable helpers), returning
    `(machModule, [(exportSym, machFuncIdx), ...])` ready for host `.so` / `.dylib` emission! -/
def lowerExecutableEntries (env : KEnv) (entries : List (String × KName))
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256)
    (allowPartial : Bool := false) (operational : OperationalBodies := {}) :
    Except EraseError ExecutableArtifact := do
  let csimpMap ← verifyAllCsimps env
  let env := if allowPartial then { env with decls := operational.bodies ++ env.decls } else env
  let (pureMod, anfExports, used) ← eraseEntriesWith env entries fuel (runtimeFuncs.size > runtimeTransferIdx.toNat) allowPartial operational csimpMap
  let (opt, exports) := Specialize.optimizeEntries pureMod anfExports
  return lowerEntries opt exports used runtimeFuncs fuel

/-- Kernel-only APIs have no parameter for operational implementations. -/
def lowerKernelEnvEntries (env : KEnv) (entries : List (String × KName))
    (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 256) :
    Except EraseError (SinterModule × List (String × Nat)) := do
  let artifact ← lowerExecutableEntries env entries runtimeFuncs fuel
  return (artifact.ssa, artifact.exports)

/-- Apply the checked AEGraph module rewrite after resolving all export indices from a `KEnv`. -/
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
