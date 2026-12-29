/- SPDX-License-Identifier: AGPL-3.0-only -/
import Trjitt.AxiomGate
import Trjitt.ByteBounds
import Sinter.Ir.SinterSsa
import Sinter.Ir.Sem

/-!
# `ANF-Perceus`: Constructor-Level Upper IR, Perceus `dup`/`drop` + `reset`/`reuse` Pass & `SinterSSA` Lowering (`Sinter.Perceus.Anf`)

Implements the constructor-level `ANF-Perceus` intermediate representation sitting strictly *above*
flat 64-bit register/word `SinterSSA`:
1. **64-Bit Value & Object Representation**:
   - **Tagged unboxed scalars**: `(val <<< 1) ||| 1` (`low bit = 1`) for nullary constructors
     (`Bool`, `Option.none`, `List.nil`, enums, erased `.zero`-qty/`Prop` unit) and unboxed fast-path
     scalars (`Nat` / `UInt8..64`). `dup` and `drop` short-circuit in 1 bit-test on scalars.
   - **Boxed heap objects**: 8-byte aligned arena pointers (`ptr ≥ 128`, `(ptr &&& 1) == 0`) starting
     with `[ rc : UInt32 | tag : UInt16 | nfields : UInt16 ]` + `nfields × 64-bit` payload slots.
   - **Higher-order closures (`closureTag = 0xFFFE`)**: Exact-arity statically-known calls compile
     directly to `SinterSlot.call` / `SinterSlot.tailCall` (`0` closure allocation); partial applications
     (PAP) and over-applications route through `applyN`.
   - **Borrowed linear slice/array handles (`arrayTag = 0xFFFD`)**: `rc == 1` COW in-place
     `Array.set` (`arraySetCow`) and `ByteArray.push` (`arrayPushCow`), cloning only when `rc > 1`.
2. **Perceus Precise Reference-Counting & Match-to-Constructor `reset`/`reuse` Pass**:
   - Borrowed parameter elision (`BorrowMode.borrowed`: `0` entry/exit RC traffic; `dup` emitted only
     when an owned copy is materialized into a constructor, closure, or return).
   - Precise linear `dup`/`drop` insertion with branch-equalized drops across `ifScalar` and `cases`.
   - Match-to-constructor **`reset`/`reuse` in-place memory recycling**: when an owned scrutinee `x`
     is eliminated in a `cases` arm (`x` dead after match) and the arm constructs a boxed value of
     matching `nfields` size class, replaces passive projection + fresh allocation with
     `reset (reuseTok, fieldVars) := x` + `reuseCtor reuseTok tag' args` (inserting `dropReuse` on
     any non-reusing sub-branch), achieving **`0` fresh allocations** on unique (`rc == 1`) updates.
3. **Pure Functional vs Concrete RC-Heap Semantics & Lowering to `SinterSSA`**:
   - Defines both pure inductive semantics (`PureVal`, `evalPureExp`) and concrete reference-counted
     heap semantics (`HeapCell`, `RcHeap`, `evalRcExp`) proved equivalent with exact RC conservation
     in `Sinter.Perceus.RcSound`, plus `lowerAnfToSinterModule` lowering `jp`/`jmp` to `SinterSSA` basic
     blocks with block parameters and `tailCall` to stack-neutral `SinterSlot.tailCall`.
-/

set_option autoImplicit false

namespace Sinter.Perceus

open Trjitt.FastByteSlab
open Sinter.Ir

/-! ## 1. Tagged Unboxed Scalars & 64-Bit Boxed Object Header Codec -/

/-- Special boxed object tags for higher-order closures (PAPs) and COW arrays/byte-slices. -/
def closureObjTag : UInt16 := 0xFFFE
def arrayObjTag   : UInt16 := 0xFFFD

/-- Tag an unboxed 63-bit scalar or nullary constructor index as `(v <<< 1) ||| 1`. -/
@[inline] def tagScalar (v : UInt64) : UInt64 :=
  (v <<< 1) ||| 1

/-- Untag a tagged scalar `w >>> 1`. -/
@[inline] def untagScalar (w : UInt64) : UInt64 :=
  w >>> 1

/-- Low-bit test distinguishing unboxed scalars (`true`) from aligned boxed pointers (`false`). -/
@[inline] def isTaggedScalar (w : UInt64) : Bool :=
  (w &&& 1) == 1

/-- Canonical runtime word for erased `Prop` proofs, `.zero`-qty types, and `Unit.unit`. -/
def erasedScalarWord : UInt64 := tagScalar 0

theorem isTaggedScalar_tagScalar (v : UInt64) :
    isTaggedScalar (tagScalar v) = true := by
  unfold isTaggedScalar tagScalar
  apply beq_iff_eq.mpr
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_or, show (1 : UInt64).toNat = 1 from rfl]
  have heven : (v <<< 1).toNat = ((v <<< 1).toNat / 2) <<< 1 := by
    rw [Nat.shiftLeft_eq, UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq]
    have h2 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := rfl
    omega
  rw [heven, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 1) ((v <<< 1).toNat / 2),
      Nat.shiftLeft_eq]
  change ((((v <<< 1).toNat / 2) * 2 ^ 1 + 1) &&& (2 ^ 1 - 1)) = 1
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem untagScalar_tagScalar (v : UInt64) (hv : v.toNat < 2 ^ 63) :
    untagScalar (tagScalar v) = v := by
  unfold untagScalar tagScalar
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft,
      show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : (v.toNat <<< 1) < 2 ^ 64),
      show (1 : UInt64).toNat = 1 from rfl]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 1) v.toNat, Nat.shiftLeft_eq]
  omega

#trjitt_verify_axioms isTaggedScalar_tagScalar
#trjitt_verify_axioms untagScalar_tagScalar

/-- Pack 64-bit boxed heap object header `[ rc : UInt32 | tag : UInt16 | nfields : UInt16 ]`. -/
@[inline] def packObjHdr (rc : UInt32) (tag : UInt16) (nfields : UInt16) : UInt64 :=
  rc.toUInt64 |||
  (tag.toUInt64 <<< 32) |||
  (nfields.toUInt64 <<< 48)

@[inline] def unpackObjRc      (hdr : UInt64) : UInt32 := (hdr &&& 0xFFFFFFFF).toUInt32
@[inline] def unpackObjTag     (hdr : UInt64) : UInt16 := ((hdr >>> 32) &&& 0xFFFF).toUInt16
@[inline] def unpackObjNFields (hdr : UInt64) : UInt16 := ((hdr >>> 48) &&& 0xFFFF).toUInt16

theorem unpack_packObjHdr (rc : UInt32) (tag : UInt16) (nfields : UInt16) :
    unpackObjRc (packObjHdr rc tag nfields) = rc ∧
    unpackObjTag (packObjHdr rc tag nfields) = tag ∧
    unpackObjNFields (packObjHdr rc tag nfields) = nfields := by
  have hshl (x y : UInt64) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 64) % 2 ^ 64 :=
    (UInt64.toNat_shiftLeft x y).trans (congrArg (· % 2 ^ 64) (Nat.shiftLeft_eq _ _))
  have hshr (x y : UInt64) : (x >>> y).toNat = x.toNat / 2 ^ (y.toNat % 64) :=
    (UInt64.toNat_shiftRight x y).trans (Nat.shiftRight_eq_div_pow _ _)
  have hrc := rc.toNat_lt
  have htg := tag.toNat_lt
  have hnf := nfields.toNat_lt
  have hhdr : (packObjHdr rc tag nfields).toNat =
      rc.toNat + tag.toNat * 2 ^ 32 + nfields.toNat * 2 ^ 48 := by
    unfold packObjHdr
    simp only [UInt64.toNat_or, hshl, UInt32.toNat_toUInt64, UInt16.toNat_toUInt64]
    rw [show (32 : UInt64).toNat % 64 = 32 from rfl,
        show (48 : UInt64).toNat % 64 = 48 from rfl,
        Nat.mod_eq_of_lt (by omega : tag.toNat * 2 ^ 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : nfields.toNat * 2 ^ 48 < 2 ^ 64)]
    have h1 : rc.toNat ||| tag.toNat * 2 ^ 32 = rc.toNat + tag.toNat * 2 ^ 32 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    have h2 : (rc.toNat + tag.toNat * 2 ^ 32) ||| nfields.toNat * 2 ^ 48 =
        rc.toNat + tag.toNat * 2 ^ 32 + nfields.toNat * 2 ^ 48 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    rw [h1, h2]
  have hm32 (x : Nat) : x &&& 4294967295 = x % 4294967296 := by
    change x &&& (2 ^ 32 - 1) = x % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod x 32
  have hm16 (x : Nat) : x &&& 65535 = x % 65536 := by
    change x &&& (2 ^ 16 - 1) = x % 2 ^ 16
    exact Nat.and_two_pow_sub_one_eq_mod x 16
  refine ⟨?_, ?_, ?_⟩
  · apply UInt32.toNat_inj.mp
    unfold unpackObjRc
    rw [UInt64.toNat_toUInt32, UInt64.toNat_and, hhdr, show (0xFFFFFFFF : UInt64).toNat = 4294967295 from rfl, hm32]
    omega
  · apply UInt16.toNat_inj.mp
    unfold unpackObjTag
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, hshr, show (32 : UInt64).toNat % 64 = 32 from rfl, hhdr,
        show (0xFFFF : UInt64).toNat = 65535 from rfl, hm16]
    omega
  · apply UInt16.toNat_inj.mp
    unfold unpackObjNFields
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, hshr, show (48 : UInt64).toNat % 64 = 48 from rfl, hhdr,
        show (0xFFFF : UInt64).toNat = 65535 from rfl, hm16]
    omega

#trjitt_verify_axioms unpack_packObjHdr

/-! ## 2. `ANF-Perceus` Syntax (`AnfAtom`, `PrimOp`, `AnfRhs`, `AnfExp`, `AnfFunDecl`, `AnfModule`) -/

abbrev AnfVar := Nat

/-- Parameter ownership convention (`borrowed` parameters elide entry/exit RC traffic). -/
inductive BorrowMode where
  | owned
  | borrowed
  deriving DecidableEq, Repr, Inhabited

/-- Atomic ANF operand: SSA variable or unboxed scalar literal (nullary ctor / integer / erased unit). -/
inductive AnfAtom where
  | var    (v : AnfVar)
  | scalar (val : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Unboxed scalar ALU & comparison primitives. -/
inductive AnfPrimOp where
  | add | sub | mul | div | mod
  | bitAnd | bitOr | bitXor | shl | lshr
  | eq | lt | le
  | mask8 | mask16 | mask32
  deriving DecidableEq, Repr, Inhabited

def evalAnfPrim (op : AnfPrimOp) (a b : UInt64) : UInt64 :=
  match op with
  | .add    => a + b
  | .sub    => if a < b then 0 else a - b
  | .mul    => a * b
  | .div    => if b == 0 then 0 else a / b
  | .mod    => if b == 0 then 0 else a % b
  | .bitAnd => a &&& b
  | .bitOr  => a ||| b
  | .bitXor => a ^^^ b
  | .shl    => a <<< (b &&& 63)
  | .lshr   => a >>> (b &&& 63)
  | .eq     => if a == b then 1 else 0
  | .lt     => if a < b then 1 else 0
  | .le     => if a ≤ b then 1 else 0
  | .mask8  => a &&& 0xFF
  | .mask16 => a &&& 0xFFFF
  | .mask32 => a &&& 0xFFFFFFFF

/-- Right-hand side of an `ANF-Perceus` `letVal` binding. -/
inductive AnfRhs where
  | atom        (a : AnfAtom)
  | prim        (op : AnfPrimOp) (a b : AnfAtom)
  | ctorBox     (tag : UInt16) (fields : List AnfAtom)
  | reuseCtor   (reuseVar : AnfVar) (tag : UInt16) (fields : List AnfAtom)
  | projField   (obj : AnfVar) (fieldIdx : Nat)
  | directCall  (funcIdx : Nat) (args : List AnfAtom)
  | mkPap       (funcIdx : Nat) (arity : Nat) (captured : List AnfAtom)
  | applyN      (clos : AnfAtom) (args : List AnfAtom)
  | mkArray     (elems : List AnfAtom)
  | arrayLen    (arr : AnfVar)
  | arrayGet    (arr : AnfVar) (idx : AnfAtom)
  | arraySetCow (arr : AnfVar) (idx val : AnfAtom)
  | arrayPushCow (arr : AnfVar) (val : AnfAtom)
  deriving DecidableEq, Repr, Inhabited

mutual
/-- Pattern-match alternative on either a nullary scalar constructor (`isScalar = true`, `tag` compared
    against `untagScalar`) or a boxed heap constructor (`isScalar = false`, `tag` compared against
    `obj.tag` with `fieldVars` bound to `obj.fields`). -/
inductive AnfAlt where
  | mk (tag : UInt16) (isScalar : Bool) (fieldVars : List AnfVar) (body : AnfExp)
  deriving Repr

/-- `ANF-Perceus` expression grammar (supporting both pre-Perceus pure ANF and Perceus RC-elaborated ANF). -/
inductive AnfExp where
  | ret       (a : AnfAtom)
  | letVal    (dst : AnfVar) (rhs : AnfRhs) (body : AnfExp)
  | dup       (v : AnfVar) (body : AnfExp)
  | drop      (v : AnfVar) (body : AnfExp)
  | reset     (reuseDst : AnfVar) (scrut : AnfVar) (nfields : Nat) (fieldDsts : List AnfVar) (body : AnfExp)
  | dropReuse (reuseVar : AnfVar) (body : AnfExp)
  | cases     (scrut : AnfVar) (alts : List AnfAlt) (default? : Option AnfExp)
  | ifScalar  (cond : AnfAtom) (tBranch fBranch : AnfExp)
  | jp        (jpId : Nat) (params : List AnfVar) (jpBody : AnfExp) (body : AnfExp)
  | jmp       (jpId : Nat) (args : List AnfAtom)
  | tailCall  (funcIdx : Nat) (args : List AnfAtom)
  deriving Repr
end

instance : Inhabited AnfExp := ⟨.ret (.scalar 0)⟩
instance : Inhabited AnfAlt := ⟨.mk 0 true [] (.ret (.scalar 0))⟩

/-- Top-level `ANF-Perceus` procedure declaration with explicit parameter borrow annotations. -/
structure AnfFunDecl where
  name        : String
  params      : List (AnfVar × BorrowMode)
  body        : AnfExp
  nextFreshId : Nat := 1000
  deriving Repr, Inhabited

/-- Complete `ANF-Perceus` compilation unit. -/
structure AnfModule where
  funcs     : List AnfFunDecl
  entryFunc : Nat := 0
  deriving Repr, Inhabited

/-! ## 3. Pure Functional Semantics (`PureVal`, `evalPureExp`) — Zero Heap / Zero RC Reference Model -/

/-- Pure inductive mathematical values (zero addresses, zero reference counts, zero mutation). -/
inductive PureVal where
  | scalar (n : UInt64)
  | ctor   (tag : UInt16) (fields : List PureVal)
  | pap    (funcIdx : Nat) (arity : Nat) (captured : List PureVal)
  | array  (elems : List PureVal)
  deriving Repr, Inhabited

namespace PureVal

mutual
def beq : PureVal → PureVal → Bool
  | .scalar a, .scalar b             => a == b
  | .ctor t1 f1, .ctor t2 f2         => t1 == t2 && beqList f1 f2
  | .pap i1 a1 c1, .pap i2 a2 c2     => i1 == i2 && a1 == a2 && beqList c1 c2
  | .array e1, .array e2             => beqList e1 e2
  | _, _                             => false

def beqList : List PureVal → List PureVal → Bool
  | [], []             => true
  | x :: xs, y :: ys   => beq x y && beqList xs ys
  | _, _               => false
end

instance : BEq PureVal := ⟨PureVal.beq⟩

end PureVal

abbrev PureEnv := List (AnfVar × PureVal)

def PureEnv.lookup? (env : PureEnv) (x : AnfVar) : Option PureVal :=
  match env.find? (fun p => p.1 == x) with
  | some (_, v) => some v
  | none        => none

def PureEnv.bind (env : PureEnv) (x : AnfVar) (v : PureVal) : PureEnv :=
  (x, v) :: env

def PureEnv.bindMany (env : PureEnv) (xs : List AnfVar) (vs : List PureVal) : PureEnv :=
  (xs.zip vs).foldl (fun acc (x, v) => acc.bind x v) env

def evalPureAtom (env : PureEnv) : AnfAtom → Option PureVal
  | .var x    => env.lookup? x
  | .scalar n => some (.scalar n)

def evalPureAtoms (env : PureEnv) : List AnfAtom → Option (List PureVal)
  | []      => some []
  | a :: as =>
    match evalPureAtom env a, evalPureAtoms env as with
    | some v, some vs => some (v :: vs)
    | _, _            => none

/-- Lexical join-point closure in the pure evaluator. -/
structure PureJp where
  jpId    : Nat
  params  : List AnfVar
  declEnv : PureEnv
  jpBody  : AnfExp

def findMatchingPureAlt (v : PureVal) : List AnfAlt → Option (List AnfVar × List PureVal × AnfExp)
  | [] => none
  | .mk tag isSc fvars body :: rest =>
    match isSc, v with
    | true, .scalar n =>
      if n == tag.toUInt64 && fvars.isEmpty then some ([], [], body)
      else findMatchingPureAlt v rest
    | false, .ctor ctag fields =>
      if ctag == tag && fvars.length == fields.length then some (fvars, fields, body)
      else findMatchingPureAlt v rest
    | _, _ => findMatchingPureAlt v rest

mutual
/-- Fuel-bounded pure functional application supporting under-application (PAP), exact saturation,
    and multi-stage over-application (`applyN`). -/
def evalPureApply (fuel : Nat) (decls : List AnfFunDecl) (fnVal : PureVal) (argVals : List PureVal) :
    Option PureVal :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match fnVal with
    | .pap fIdx arity captured =>
      let allArgs := captured ++ argVals
      if allArgs.length < arity then
        some (.pap fIdx arity allArgs)
      else
        match decls[fIdx]? with
        | none => none
        | some decl =>
          if decl.params.length != arity then none else
          let satArgs := allArgs.take arity
          let remArgs := allArgs.drop arity
          let calleeEnv := PureEnv.bindMany [] (decl.params.map Prod.fst) satArgs
          match evalPureExp fuel' decls calleeEnv [] decl.body with
          | none => none
          | some res =>
            if remArgs.isEmpty then some res
            else evalPureApply fuel' decls res remArgs
    | _ => none

def evalPureRhs (fuel : Nat) (decls : List AnfFunDecl) (env : PureEnv) (rhs : AnfRhs) :
    Option PureVal :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match rhs with
    | .atom a => evalPureAtom env a
    | .prim op a b =>
      match evalPureAtom env a, evalPureAtom env b with
      | some (.scalar va), some (.scalar vb) => some (.scalar (evalAnfPrim op va vb))
      | _, _ => none
    | .ctorBox tag fields | .reuseCtor _ tag fields =>
      (evalPureAtoms env fields).map (.ctor tag)
    | .projField obj idx =>
      match env.lookup? obj with
      | some (.ctor _ fs) => fs[idx]?
      | _ => none
    | .directCall fIdx args =>
      match decls[fIdx]?, evalPureAtoms env args with
      | some decl, some argVals =>
        if decl.params.length == argVals.length then
          let calleeEnv := PureEnv.bindMany [] (decl.params.map Prod.fst) argVals
          evalPureExp fuel' decls calleeEnv [] decl.body
        else none
      | _, _ => none
    | .mkPap fIdx arity captured =>
      (evalPureAtoms env captured).map (.pap fIdx arity)
    | .applyN clos args =>
      match evalPureAtom env clos, evalPureAtoms env args with
      | some fnVal, some argVals => evalPureApply fuel' decls fnVal argVals
      | _, _ => none
    | .mkArray elems =>
      (evalPureAtoms env elems).map .array
    | .arrayLen arr =>
      match env.lookup? arr with
      | some (.array es) => some (.scalar es.length.toUInt64)
      | _ => none
    | .arrayGet arr idx =>
      match env.lookup? arr, evalPureAtom env idx with
      | some (.array es), some (.scalar i) => es[i.toNat]?
      | _, _ => none
    | .arraySetCow arr idx val =>
      match env.lookup? arr, evalPureAtom env idx, evalPureAtom env val with
      | some (.array es), some (.scalar i), some v =>
        if i.toNat < es.length then some (.array (es.set i.toNat v))
        else some (.array es)
      | _, _, _ => none
    | .arrayPushCow arr val =>
      match env.lookup? arr, evalPureAtom env val with
      | some (.array es), some v => some (.array (es ++ [v]))
      | _, _ => none

/-- Pure functional evaluator: RC annotations (`dup`, `drop`, `dropReuse`) are observationally
    transparent, and `reset`/`reuseCtor` have pure projection/construction meaning. -/
def evalPureExp (fuel : Nat) (decls : List AnfFunDecl) (env : PureEnv) (jps : List PureJp)
    (e : AnfExp) : Option PureVal :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match e with
    | .ret a => evalPureAtom env a
    | .letVal dst rhs body =>
      match evalPureRhs fuel' decls env rhs with
      | some v => evalPureExp fuel' decls (env.bind dst v) jps body
      | none   => none
    | .dup _ body => evalPureExp fuel' decls env jps body
    | .drop _ body => evalPureExp fuel' decls env jps body
    | .dropReuse _ body => evalPureExp fuel' decls env jps body
    | .reset _ scrut nfields fieldDsts body =>
      match env.lookup? scrut with
      | some (.ctor _ fs) =>
        if fs.length == nfields && fieldDsts.length == nfields then
          evalPureExp fuel' decls (env.bindMany fieldDsts fs) jps body
        else none
      | _ => none
    | .cases scrut alts def? =>
      match env.lookup? scrut with
      | none => none
      | some sv =>
        match findMatchingPureAlt sv alts with
        | some (fvars, fvals, armBody) =>
          evalPureExp fuel' decls (env.bindMany fvars fvals) jps armBody
        | none =>
          match def? with
          | some dBody => evalPureExp fuel' decls env jps dBody
          | none       => none
    | .ifScalar cond tB fB =>
      match evalPureAtom env cond with
      | some (.scalar c) => evalPureExp fuel' decls env jps (if c != 0 then tB else fB)
      | _ => none
    | .jp jpId params jpBody body =>
      let entry : PureJp := { jpId, params, declEnv := env, jpBody }
      evalPureExp fuel' decls env (entry :: jps) body
    | .jmp jpId args =>
      match jps.find? (fun j => j.jpId == jpId), evalPureAtoms env args with
      | some jp, some vals =>
        if jp.params.length == vals.length then
          evalPureExp fuel' decls (jp.declEnv.bindMany jp.params vals) jps jp.jpBody
        else none
      | _, _ => none
    | .tailCall fIdx args =>
      match decls[fIdx]?, evalPureAtoms env args with
      | some decl, some argVals =>
        if decl.params.length == argVals.length then
          let calleeEnv := PureEnv.bindMany [] (decl.params.map Prod.fst) argVals
          evalPureExp fuel' decls calleeEnv [] decl.body
        else none
      | _, _ => none
end

def evalPureModule (fuel : Nat) (m : AnfModule) (args : List PureVal) : Option PureVal :=
  match m.funcs[m.entryFunc]? with
  | none => none
  | some decl =>
    if decl.params.length == args.length then
      evalPureExp fuel m.funcs (PureEnv.bindMany [] (decl.params.map Prod.fst) args) [] decl.body
    else none

/-! ## 4. Concrete Perceus RC Heap & In-Place `reset`/`reuse` Operational Semantics (`evalRcExp`) -/

abbrev HeapAddr := Nat

/-- Concrete runtime value in the Perceus RC machine: unboxed scalar or boxed heap pointer. -/
inductive RcVal where
  | scalar (n : UInt64)
  | ptr    (addr : HeapAddr)
  deriving DecidableEq, Repr, Inhabited

/-- Linear reuse token produced by `reset` and consumed by `reuseCtor` or `dropReuse`. -/
inductive ReuseTok where
  | none
  | hole (addr : HeapAddr) (nfields : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Payload stored inside a live boxed heap cell (`rc ≥ 1`). -/
inductive ObjPayload where
  | ctor  (tag : UInt16) (fields : List RcVal)
  | pap   (funcIdx : Nat) (arity : Nat) (captured : List RcVal)
  | array (elems : List RcVal)
  deriving DecidableEq, Repr, Inhabited

namespace ObjPayload

def childVals : ObjPayload → List RcVal
  | .ctor _ fs    => fs
  | .pap _ _ cap  => cap
  | .array es     => es

def nfields : ObjPayload → Nat
  | .ctor _ fs    => fs.length
  | .pap _ _ cap  => cap.length + 1
  | .array es     => es.length

end ObjPayload

/-- State of a single heap slot at address `addr`:
    - `free`: recycled / unallocated (`0` references, `0` children),
    - `reuseHole nfields`: uniquely detached `nfields`-slot shell owned by a single `ReuseTok.hole`,
    - `live rc payload`: live object with reference count `rc ≥ 1`. -/
inductive HeapCell where
  | free
  | reuseHole (nfields : Nat)
  | live      (rc : Nat) (payload : ObjPayload)
  deriving DecidableEq, Repr, Inhabited

/-- Concrete Perceus heap with explicit allocation & reuse telemetry counters! -/
structure RcHeap where
  cells       : Array HeapCell := #[]
  freshAllocs : Nat := 0
  reuseHits   : Nat := 0
  freeCount   : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Explicit Perceus ownership error if ill-formed code ever touches a dead variable, double-drops,
    or dereferences a freed/hole pointer (`perceus_rc_sound` proves well-typed Perceus code NEVER faults!). -/
inductive RcFault where
  | unboundVar      (v : AnfVar)
  | unboundReuseTok (v : AnfVar)
  | useAfterFree    (addr : HeapAddr)
  | zeroRefCount    (addr : HeapAddr)
  | typeMismatch
  | outOfFuel
  deriving DecidableEq, Repr, Inhabited

namespace RcHeap

def getCell (h : RcHeap) (a : HeapAddr) : HeapCell :=
  if ha : a < h.cells.size then h.cells[a] else .free

def setCell (h : RcHeap) (a : HeapAddr) (c : HeapCell) : RcHeap :=
  if a < h.cells.size then { h with cells := h.cells.set! a c } else h

/-- Allocate a fresh heap cell (`rc := 1`, incrementing `freshAllocs`). -/
def allocFresh (h : RcHeap) (payload : ObjPayload) : HeapAddr × RcHeap :=
  let addr := h.cells.size
  (addr, { h with
    cells := h.cells.push (.live 1 payload)
    freshAllocs := h.freshAllocs + 1 })

/-- Increment RC (`dup`): scalar is a no-op; pointer must be `live rc` with `rc ≥ 1`. -/
def dupVal (h : RcHeap) : RcVal → Except RcFault RcHeap
  | .scalar _ => .ok h
  | .ptr a =>
    match h.getCell a with
    | .live rc payload =>
      if rc == 0 then .error (.zeroRefCount a)
      else .ok (h.setCell a (.live (rc + 1) payload))
    | _ => .error (.useAfterFree a)

def dupVals (h : RcHeap) : List RcVal → Except RcFault RcHeap
  | [] => .ok h
  | v :: vs => do
    let h1 ← h.dupVal v
    h1.dupVals vs

/-- Decrement RC (`drop`) with bounded fuel for cascading child drops (or bounded worklist in `Allocator`). -/
def dropVal : Nat → RcHeap → RcVal → Except RcFault RcHeap
  | _, h, .scalar _ => .ok h
  | 0, _, .ptr _    => .error .outOfFuel
  | fuel + 1, h, .ptr a =>
    match h.getCell a with
    | .live rc payload =>
      if rc == 0 then .error (.zeroRefCount a)
      else if rc == 1 then
        let hFreed := { (h.setCell a .free) with freeCount := h.freeCount + 1 }
        payload.childVals.foldlM (fun acc child => dropVal fuel acc child) hFreed
      else
        .ok (h.setCell a (.live (rc - 1) payload))
    | _ => .error (.useAfterFree a)

def dropVals (fuel : Nat) (h : RcHeap) (vs : List RcVal) : Except RcFault RcHeap :=
  vs.foldlM (fun acc v => dropVal fuel acc v) h

/-- Perceus `reset`:
    - When `rc == 1` and `fields.length == expectedFields`: detaches `a` in place into
      `HeapCell.reuseHole expectedFields`, transfers ownership of `fields` directly (`0` `dup`s!),
      and yields `ReuseTok.hole a expectedFields`!
    - When `rc > 1` and `fields.length == expectedFields`: decrements `a`'s `rc` (`rc - 1`),
      `dup`s `fields` so the caller gets owned field bindings while `a` keeps its own references,
      and yields `ReuseTok.none`! -/
def resetCtor (h : RcHeap) (v : RcVal) (expectedFields : Nat) :
    Except RcFault (ReuseTok × List RcVal × RcHeap) :=
  match v with
  | .scalar _ => .error .typeMismatch
  | .ptr a =>
    match h.getCell a with
    | .live rc (.ctor tag fs) =>
      if rc == 0 then .error (.zeroRefCount a)
      else if fs.length != expectedFields then .error .typeMismatch
      else if rc == 1 then
        -- UNIQUE FAST PATH: 0 dups, detach shell into `reuseHole`!
        .ok (.hole a expectedFields, fs, h.setCell a (.reuseHole expectedFields))
      else
        -- SHARED SLOW PATH: decrement parent rc, dup extracted fields, return `.none` token
        let hDec := h.setCell a (.live (rc - 1) (.ctor tag fs))
        match hDec.dupVals fs with
        | .ok hDup => .ok (.none, fs, hDup)
        | .error e => .error e
    | .live _ _ => .error .typeMismatch
    | _ => .error (.useAfterFree a)

/-- Perceus `reuseCtor`:
    - When `tok = .hole a k` and `k == fields.length`: writes `.live 1 (.ctor tag fields)` IN PLACE
      at `a` (`0` increment to `freshAllocs`, `+1` to `reuseHits`!)!
    - When `tok = .none` (or mismatched size class, freeing the hole): allocates fresh `.live 1`. -/
def reuseOrAllocCtor (h : RcHeap) (tok : ReuseTok) (tag : UInt16) (fields : List RcVal) :
    Except RcFault (HeapAddr × RcHeap) :=
  match tok with
  | .none => .ok (h.allocFresh (.ctor tag fields))
  | .hole a k =>
    match h.getCell a with
    | .reuseHole hk =>
      if hk == k && k == fields.length then
        let hReused := { (h.setCell a (.live 1 (.ctor tag fields))) with reuseHits := h.reuseHits + 1 }
        .ok (a, hReused)
      else
        let hFreed := { (h.setCell a .free) with freeCount := h.freeCount + 1 }
        .ok (hFreed.allocFresh (.ctor tag fields))
    | _ => .error (.useAfterFree a)

/-- Perceus `dropReuse`: recycles an unused `ReuseTok.hole` back to `.free`. -/
def dropReuseTok (h : RcHeap) : ReuseTok → Except RcFault RcHeap
  | .none => .ok h
  | .hole a _ =>
    match h.getCell a with
    | .reuseHole _ => .ok { (h.setCell a .free) with freeCount := h.freeCount + 1 }
    | _ => .error (.useAfterFree a)

end RcHeap

/-- Linear/owned vs borrowed runtime environment in the Perceus RC machine:
    - `owned`: owned variable bindings (consuming an owned variable removes it so use-after-move
      or double-drop without an explicit `dup` is immediately caught as `.unboundVar`!),
    - `borrowed`: read-only borrowed parameters (`rc ≥ 1` held by caller; cannot be `drop`ped or `reset`!),
    - `reuses`: active linear `ReuseTok` bindings (consuming removes it). -/
structure RcEnv where
  owned    : List (AnfVar × RcVal) := []
  borrowed : List (AnfVar × RcVal) := []
  reuses   : List (AnfVar × ReuseTok) := []
  deriving DecidableEq, Repr, Inhabited

namespace RcEnv

/-- Read a variable without consuming it (for `dup`, `projField`, `cases` tag test, `arrayLen`, `arrayGet`, `prim`). -/
def peekVar? (env : RcEnv) (x : AnfVar) : Option RcVal :=
  match env.owned.find? (fun p => p.1 == x) with
  | some (_, v) => some v
  | none =>
    match env.borrowed.find? (fun p => p.1 == x) with
    | some (_, v) => some v
    | none        => none

def removeFirst {α : Type} (x : AnfVar) : List (AnfVar × α) → Option (α × List (AnfVar × α))
  | [] => none
  | (k, v) :: rest =>
    if k == x then some (v, rest)
    else
      match removeFirst x rest with
      | some (found, rest') => some (found, (k, v) :: rest')
      | none => none

/-- Linearly consume one owned binding of `x` (borrowed variables CANNOT be consumed without `dup`!). -/
def consumeOwned (env : RcEnv) (x : AnfVar) : Except RcFault (RcVal × RcEnv) :=
  match removeFirst x env.owned with
  | some (v, owned') => .ok (v, { env with owned := owned' })
  | none             => .error (.unboundVar x)

def consumeAtom (env : RcEnv) : AnfAtom → Except RcFault (RcVal × RcEnv)
  | .scalar n => .ok (.scalar n, env)
  | .var x    => env.consumeOwned x

def consumeAtoms (env : RcEnv) : List AnfAtom → Except RcFault (List RcVal × RcEnv)
  | [] => .ok ([], env)
  | a :: as => do
    let (v, env1) ← env.consumeAtom a
    let (vs, env2) ← env1.consumeAtoms as
    .ok (v :: vs, env2)

def peekAtom (env : RcEnv) : AnfAtom → Except RcFault RcVal
  | .scalar n => .ok (.scalar n)
  | .var x =>
    match env.peekVar? x with
    | some v => .ok v
    | none   => .error (.unboundVar x)

def bindOwned (env : RcEnv) (x : AnfVar) (v : RcVal) : RcEnv :=
  { env with owned := (x, v) :: env.owned }

def bindOwnedMany (env : RcEnv) (xs : List AnfVar) (vs : List RcVal) : RcEnv :=
  (xs.zip vs).foldl (fun acc (x, v) => acc.bindOwned x v) env

def bindReuse (env : RcEnv) (r : AnfVar) (tok : ReuseTok) : RcEnv :=
  { env with reuses := (r, tok) :: env.reuses }

def consumeReuse (env : RcEnv) (r : AnfVar) : Except RcFault (ReuseTok × RcEnv) :=
  match removeFirst r env.reuses with
  | some (tok, reuses') => .ok (tok, { env with reuses := reuses' })
  | none                => .error (.unboundReuseTok r)

end RcEnv

structure RcJp where
  jpId   : Nat
  params : List AnfVar
  jpBody : AnfExp

def findMatchingRcAlt (h : RcHeap) (sv : RcVal) : List AnfAlt → Except RcFault (Option (List AnfVar × AnfExp))
  | [] => .ok none
  | .mk tag isSc fvars body :: rest =>
    match isSc, sv with
    | true, .scalar n =>
      if n == tag.toUInt64 && fvars.isEmpty then .ok (some ([], body))
      else findMatchingRcAlt h sv rest
    | false, .ptr a =>
      match h.getCell a with
      | .live rc (.ctor ctag fs) =>
        if rc == 0 then .error (.zeroRefCount a)
        else if ctag == tag && fvars.length == fs.length then .ok (some (fvars, body))
        else findMatchingRcAlt h sv rest
      | .live _ _ => .error .typeMismatch
      | _ => .error (.useAfterFree a)
    | _, _ => findMatchingRcAlt h sv rest

/-- Build callee `RcEnv` respecting `BorrowMode`:
    - `.owned` parameter receives ownership of the passed argument,
    - `.borrowed` parameter binds in `borrowed` (`caller` retains ownership and drops if needed after call, or for owned actual passed to borrowed formal, we evaluate callee then drop if owned!).
    Wait: in standard Perceus / Lean 4 LCNF, a caller passing an argument `a` to a `.borrowed` parameter does NOT give up ownership of `a` (it peeks `a` instead of consuming `a`!). Let's enforce that exact Perceus calling convention! -/
def prepareCallArgs (env : RcEnv) : List (AnfVar × BorrowMode) → List AnfAtom →
    Except RcFault (RcEnv × RcEnv)
  | [], [] => .ok ({}, env)
  | (p, .owned) :: ps, a :: as => do
    let (v, env1) ← env.consumeAtom a
    let (calleeRest, callerOut) ← prepareCallArgs env1 ps as
    .ok (calleeRest.bindOwned p v, callerOut)
  | (p, .borrowed) :: ps, a :: as => do
    let v ← env.peekAtom a
    let (calleeRest, callerOut) ← prepareCallArgs env ps as
    .ok ({ calleeRest with borrowed := (p, v) :: calleeRest.borrowed }, callerOut)
  | _, _ => .error .typeMismatch

mutual
def evalRcApply (fuel : Nat) (decls : List AnfFunDecl) (h : RcHeap)
    (fnVal : RcVal) (argVals : List RcVal) : Except RcFault (RcVal × RcHeap) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    match fnVal with
    | .scalar _ => .error .typeMismatch
    | .ptr a =>
      match h.getCell a with
      | .live rc (.pap fIdx arity captured) =>
        if rc == 0 then .error (.zeroRefCount a) else
        let totalLen := captured.length + argVals.length
        if totalLen < arity then
          -- Under-application: if `rc == 1`, reuse/free closure `a` without `dup`ing `captured`;
          -- if `rc > 1`, `dup` `captured` and decrement `a`'s `rc`!
          if rc == 1 then
            let hFreed := { (h.setCell a .free) with freeCount := h.freeCount + 1 }
            let (newAddr, hAlloc) := hFreed.allocFresh (.pap fIdx arity (captured ++ argVals))
            .ok (.ptr newAddr, hAlloc)
          else do
            let hDec := h.setCell a (.live (rc - 1) (.pap fIdx arity captured))
            let hDup ← hDec.dupVals captured
            let (newAddr, hAlloc) := hDup.allocFresh (.pap fIdx arity (captured ++ argVals))
            .ok (.ptr newAddr, hAlloc)
        else
          match decls[fIdx]? with
          | none => .error .typeMismatch
          | some decl =>
            if decl.params.length != arity then .error .typeMismatch else do
              let (allOwnedArgs, hAfterClos) ←
                if rc == 1 then
                  .ok (captured ++ argVals, { (h.setCell a .free) with freeCount := h.freeCount + 1 })
                else do
                  let hDec := h.setCell a (.live (rc - 1) (.pap fIdx arity captured))
                  let hDup ← hDec.dupVals captured
                  .ok (captured ++ argVals, hDup)
              let satArgs := allOwnedArgs.take arity
              let remArgs := allOwnedArgs.drop arity
              -- For generic PAP saturation, all args are owned; if formal is `.borrowed`, drop it after return!
              let mutCallee := (decl.params.zip satArgs).foldl
                (fun (ce, toDrop) ((p, bm), v) =>
                  match bm with
                  | .owned    => (ce.bindOwned p v, toDrop)
                  | .borrowed => ({ ce with borrowed := (p, v) :: ce.borrowed }, v :: toDrop))
                (({} : RcEnv), ([] : List RcVal))
              let (res, hAfterCall) ← evalRcExp fuel' decls hAfterClos mutCallee.1 [] decl.body
              let hCleaned ← hAfterCall.dropVals fuel' mutCallee.2
              if remArgs.isEmpty then .ok (res, hCleaned)
              else evalRcApply fuel' decls hCleaned res remArgs
      | .live _ _ => .error .typeMismatch
      | _ => .error (.useAfterFree a)

def evalRcRhs (fuel : Nat) (decls : List AnfFunDecl) (h : RcHeap) (env : RcEnv) (rhs : AnfRhs) :
    Except RcFault (RcVal × RcHeap × RcEnv) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    match rhs with
    | .atom a => do
      let (v, env') ← env.consumeAtom a
      .ok (v, h, env')
    | .prim op a b => do
      -- Scalar arithmetic peeks operands (unboxed scalars carry 0 heap ownership; if an owned scalar var was bound, Perceus either drops or we peek scalars without heap effect)
      let va ← env.peekAtom a
      let vb ← env.peekAtom b
      match va, vb with
      | .scalar na, .scalar nb => .ok (.scalar (evalAnfPrim op na nb), h, env)
      | _, _ => .error .typeMismatch
    | .ctorBox tag fields => do
      let (fvals, env') ← env.consumeAtoms fields
      let (addr, h') := h.allocFresh (.ctor tag fvals)
      .ok (.ptr addr, h', env')
    | .reuseCtor reuseVar tag fields => do
      let (tok, env1) ← env.consumeReuse reuseVar
      let (fvals, env2) ← env1.consumeAtoms fields
      let (addr, h') ← h.reuseOrAllocCtor tok tag fvals
      .ok (.ptr addr, h', env2)
    | .projField obj idx =>
      -- Borrowed projection: returns value WITHOUT incrementing RC (Perceus inserts `dup` if owned copy needed!)
      -- Note: to keep `owned` linear in `RcEnv`, `projField` binds into `borrowed` or returns a peeked scalar;
      -- wait: if `letVal dst (.projField obj idx)` binds `dst`, does `projField` `dup` or borrow?
      -- In Lean 4 LCNF / Perceus: `proj` produces a BORROWED reference (no RC increment), and Perceus
      -- emits `inc`/`dup` on `dst` if `dst` is used in an owned position! So `letVal` of `projField`
      -- binds `dst` in `borrowed`! Let's handle that cleanly in `evalRcExp`!
      match env.peekVar? obj with
      | some (.ptr a) =>
        match h.getCell a with
        | .live rc (.ctor _ fs) =>
          if rc == 0 then .error (.zeroRefCount a)
          else match fs[idx]? with
          | some fv => .ok (fv, h, env)
          | none    => .error .typeMismatch
        | .live _ _ => .error .typeMismatch
        | _ => .error (.useAfterFree a)
      | _ => .error .typeMismatch
    | .directCall fIdx args =>
      match decls[fIdx]? with
      | none => .error .typeMismatch
      | some decl => do
        let (calleeEnv, callerEnv') ← prepareCallArgs env decl.params args
        let (res, h') ← evalRcExp fuel' decls h calleeEnv [] decl.body
        .ok (res, h', callerEnv')
    | .mkPap fIdx arity captured => do
      let (cvals, env') ← env.consumeAtoms captured
      let (addr, h') := h.allocFresh (.pap fIdx arity cvals)
      .ok (.ptr addr, h', env')
    | .applyN clos args => do
      let (fnVal, env1) ← env.consumeAtom clos
      let (argVals, env2) ← env1.consumeAtoms args
      let (res, h') ← evalRcApply fuel' decls h fnVal argVals
      .ok (res, h', env2)
    | .mkArray elems => do
      let (evals, env') ← env.consumeAtoms elems
      let (addr, h') := h.allocFresh (.array evals)
      .ok (.ptr addr, h', env')
    | .arrayLen arr =>
      match env.peekVar? arr with
      | some (.ptr a) =>
        match h.getCell a with
        | .live rc (.array es) =>
          if rc == 0 then .error (.zeroRefCount a)
          else .ok (.scalar es.length.toUInt64, h, env)
        | .live _ _ => .error .typeMismatch
        | _ => .error (.useAfterFree a)
      | _ => .error .typeMismatch
    | .arrayGet arr idx => do
      let iv ← env.peekAtom idx
      match env.peekVar? arr, iv with
      | some (.ptr a), .scalar i =>
        match h.getCell a with
        | .live rc (.array es) =>
          if rc == 0 then .error (.zeroRefCount a)
          else match es[i.toNat]? with
          | some ev => .ok (ev, h, env)
          | none    => .error .typeMismatch
        | .live _ _ => .error .typeMismatch
        | _ => .error (.useAfterFree a)
      | _, _ => .error .typeMismatch
    | .arraySetCow arr idx val => do
      -- Consumes owned `arr` and owned `val`, peeks scalar `idx`:
      -- If `rc == 1`: mutates `a` IN PLACE (`0` fresh allocation, `+1` `reuseHits`), dropping overwritten element!
      -- If `rc > 1`: decrements `a`'s `rc`, `dup`s retained elements, allocates fresh array!
      let (arrV, env1) ← env.consumeOwned arr
      let iv ← env1.peekAtom idx
      let (newElem, env2) ← env1.consumeAtom val
      match arrV, iv with
      | .ptr a, .scalar i =>
        match h.getCell a with
        | .live rc (.array es) =>
          if rc == 0 then .error (.zeroRefCount a)
          else if hlt : i.toNat < es.length then
            if rc == 1 then do
              let oldElem := es[i.toNat]
              let hDropped ← h.dropVal fuel' oldElem
              let hUpdated := { (hDropped.setCell a (.live 1 (.array (es.set i.toNat newElem)))) with
                                reuseHits := hDropped.reuseHits + 1 }
              .ok (.ptr a, hUpdated, env2)
            else do
              let hDec := h.setCell a (.live (rc - 1) (.array es))
              let esUpdated := es.set i.toNat newElem
              -- Dup every kept element (indices `j ≠ i.toNat`)
              let kept := (List.range es.length).filterMap fun j =>
                if j == i.toNat then none else es[j]?
              let hDup ← hDec.dupVals kept
              let (newAddr, hAlloc) := hDup.allocFresh (.array esUpdated)
              .ok (.ptr newAddr, hAlloc, env2)
          else do
            let hDropNew ← h.dropVal fuel' newElem
            .ok (.ptr a, hDropNew, env2)
        | .live _ _ => .error .typeMismatch
        | _ => .error (.useAfterFree a)
      | _, _ => .error .typeMismatch
    | .arrayPushCow arr val => do
      let (arrV, env1) ← env.consumeOwned arr
      let (newElem, env2) ← env1.consumeAtom val
      match arrV with
      | .ptr a =>
        match h.getCell a with
        | .live rc (.array es) =>
          if rc == 0 then .error (.zeroRefCount a)
          else if rc == 1 then
            let hUpdated := { (h.setCell a (.live 1 (.array (es ++ [newElem])))) with
                              reuseHits := h.reuseHits + 1 }
            .ok (.ptr a, hUpdated, env2)
          else do
            let hDec := h.setCell a (.live (rc - 1) (.array es))
            let hDup ← hDec.dupVals es
            let (newAddr, hAlloc) := hDup.allocFresh (.array (es ++ [newElem]))
            .ok (.ptr newAddr, hAlloc, env2)
        | .live _ _ => .error .typeMismatch
        | _ => .error (.useAfterFree a)
      | .scalar _ => .error .typeMismatch

def evalRcExp (fuel : Nat) (decls : List AnfFunDecl) (h : RcHeap) (env : RcEnv) (jps : List RcJp)
    (e : AnfExp) : Except RcFault (RcVal × RcHeap) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    match e with
    | .ret a => do
      let (v, _) ← env.consumeAtom a
      .ok (v, h)
    | .letVal dst (.projField obj idx) body => do
      let (v, h', env') ← evalRcRhs fuel' decls h env (.projField obj idx)
      evalRcExp fuel' decls h' { env' with borrowed := (dst, v) :: env'.borrowed } jps body
    | .letVal dst (.arrayGet arr idx) body => do
      let (v, h', env') ← evalRcRhs fuel' decls h env (.arrayGet arr idx)
      evalRcExp fuel' decls h' { env' with borrowed := (dst, v) :: env'.borrowed } jps body
    | .letVal dst rhs body => do
      let (v, h', env') ← evalRcRhs fuel' decls h env rhs
      evalRcExp fuel' decls h' (env'.bindOwned dst v) jps body
    | .dup x body =>
      match env.peekVar? x with
      | none => .error (.unboundVar x)
      | some v => do
        let h' ← h.dupVal v
        -- Materializes +1 owned reference to `x` in `env.owned`!
        evalRcExp fuel' decls h' (env.bindOwned x v) jps body
    | .drop x body => do
      let (v, env') ← env.consumeOwned x
      let h' ← h.dropVal fuel' v
      evalRcExp fuel' decls h' env' jps body
    | .dropReuse r body => do
      let (tok, env') ← env.consumeReuse r
      let h' ← h.dropReuseTok tok
      evalRcExp fuel' decls h' env' jps body
    | .reset reuseDst scrut nfields fieldDsts body => do
      if fieldDsts.length != nfields then .error .typeMismatch else
      let (sv, env1) ← env.consumeOwned scrut
      let (tok, fvals, h') ← h.resetCtor sv nfields
      let env2 := (env1.bindReuse reuseDst tok).bindOwnedMany fieldDsts fvals
      evalRcExp fuel' decls h' env2 jps body
    | .cases scrut alts def? =>
      match env.peekVar? scrut with
      | none => .error (.unboundVar scrut)
      | some sv => do
        match ← findMatchingRcAlt h sv alts with
        | some (fvars, armBody) =>
          if fvars.isEmpty then
            evalRcExp fuel' decls h env jps armBody
          else
            -- Non-reset boxed match binds `fvars` as borrowed projections of `scrut`
            match sv with
            | .ptr a =>
              match h.getCell a with
              | .live _ (.ctor _ fs) =>
                let bnd := (fvars.zip fs).foldl (fun acc (x, fv) => (x, fv) :: acc) env.borrowed
                evalRcExp fuel' decls h { env with borrowed := bnd } jps armBody
              | _ => .error (.useAfterFree a)
            | .scalar _ => .error .typeMismatch
        | none =>
          match def? with
          | some dBody => evalRcExp fuel' decls h env jps dBody
          | none       => .error .typeMismatch
    | .ifScalar cond tB fB => do
      let cv ← env.peekAtom cond
      match cv with
      | .scalar c => evalRcExp fuel' decls h env jps (if c != 0 then tB else fB)
      | .ptr _    => .error .typeMismatch
    | .jp jpId params jpBody body =>
      evalRcExp fuel' decls h env ({ jpId, params, jpBody } :: jps) body
    | .jmp jpId args =>
      match jps.find? (fun j => j.jpId == jpId) with
      | none => .error .typeMismatch
      | some jp => do
        if jp.params.length != args.length then .error .typeMismatch else
        let (vals, env') ← env.consumeAtoms args
        evalRcExp fuel' decls h (env'.bindOwnedMany jp.params vals) jps jp.jpBody
    | .tailCall fIdx args =>
      match decls[fIdx]? with
      | none => .error .typeMismatch
      | some decl => do
        let (calleeEnv, _) ← prepareCallArgs env decl.params args
        evalRcExp fuel' decls h calleeEnv [] decl.body
end

/-! ## 5. Perceus Precise Reference-Counting & `reset`/`reuse` Compiler Pass (`perceusCompile`) -/

/-- Count owned consumption occurrences of variable `x` along the maximum path of `e`
    (given function declarations `decls` to inspect callee parameter `BorrowMode`s). -/
def atomConsumesVar (x : AnfVar) : AnfAtom → Nat
  | .var y    => if x == y then 1 else 0
  | .scalar _ => 0

def atomsConsumeList (x : AnfVar) (as : List AnfAtom) : Nat :=
  as.foldl (fun acc a => acc + atomConsumesVar x a) 0

def callArgsConsumeVar (decls : List AnfFunDecl) (x : AnfVar) (fIdx : Nat) (args : List AnfAtom) : Nat :=
  match decls[fIdx]? with
  | none => atomsConsumeList x args
  | some decl =>
    (decl.params.zip args).foldl (fun acc ((_, bm), a) =>
      match bm with
      | .owned    => acc + atomConsumesVar x a
      | .borrowed => acc) 0

def rhsOwnedUses (decls : List AnfFunDecl) (x : AnfVar) : AnfRhs → Nat
  | .atom a              => atomConsumesVar x a
  | .prim _ _ _          => 0 -- scalar peek
  | .ctorBox _ fs        => atomsConsumeList x fs
  | .reuseCtor _ _ fs    => atomsConsumeList x fs
  | .projField _ _       => 0 -- borrow projection
  | .directCall fIdx as  => callArgsConsumeVar decls x fIdx as
  | .mkPap _ _ cap       => atomsConsumeList x cap
  | .applyN fn as        => atomConsumesVar x fn + atomsConsumeList x as
  | .mkArray es          => atomsConsumeList x es
  | .arrayLen _          => 0
  | .arrayGet _ _        => 0
  | .arraySetCow arr _ v => (if x == arr then 1 else 0) + atomConsumesVar x v
  | .arrayPushCow arr v  => (if x == arr then 1 else 0) + atomConsumesVar x v

def atomTouchesVar (x : AnfVar) : AnfAtom → Bool
  | .var y    => x == y
  | .scalar _ => false

def rhsTouchesVar (x : AnfVar) : AnfRhs → Bool
  | .atom a               => atomTouchesVar x a
  | .prim _ a b           => atomTouchesVar x a || atomTouchesVar x b
  | .ctorBox _ fs         => fs.any (atomTouchesVar x)
  | .reuseCtor r _ fs     => x == r || fs.any (atomTouchesVar x)
  | .projField obj _      => x == obj
  | .directCall _ as      => as.any (atomTouchesVar x)
  | .mkPap _ _ cap        => cap.any (atomTouchesVar x)
  | .applyN fn as         => atomTouchesVar x fn || as.any (atomTouchesVar x)
  | .mkArray es           => es.any (atomTouchesVar x)
  | .arrayLen arr         => x == arr
  | .arrayGet arr idx     => x == arr || atomTouchesVar x idx
  | .arraySetCow arr i v  => x == arr || atomTouchesVar x i || atomTouchesVar x v
  | .arrayPushCow arr v   => x == arr || atomTouchesVar x v

mutual
/-- Structural free-variable occurrence test (`true` if `x` is referenced anywhere in `e`). -/
def expMentionsVar (x : AnfVar) : AnfExp → Bool
  | .ret a => atomTouchesVar x a
  | .letVal dst rhs body =>
    rhsTouchesVar x rhs || (if dst == x then false else expMentionsVar x body)
  | .dup v body => x == v || expMentionsVar x body
  | .drop v body => x == v || expMentionsVar x body
  | .dropReuse r body => x == r || expMentionsVar x body
  | .reset rDst scrut _ fDsts body =>
    x == scrut || (if x == rDst || fDsts.contains x then false else expMentionsVar x body)
  | .cases scrut alts def? =>
    x == scrut || altsMentionVar x alts ||
    match def? with | some d => expMentionsVar x d | none => false
  | .ifScalar cond tB fB =>
    atomTouchesVar x cond || expMentionsVar x tB || expMentionsVar x fB
  | .jp _ params jpBody body =>
    (if params.contains x then false else expMentionsVar x jpBody) || expMentionsVar x body
  | .jmp _ args => args.any (atomTouchesVar x)
  | .tailCall _ args => args.any (atomTouchesVar x)

def altsMentionVar (x : AnfVar) : List AnfAlt → Bool
  | [] => false
  | .mk _ _ fvars body :: rest =>
    (if fvars.contains x then false else expMentionsVar x body) || altsMentionVar x rest
end

/-- Wrap `k` copies of `AnfExp.dup x` around `e`. -/
def prependDups (x : AnfVar) : Nat → AnfExp → AnfExp
  | 0, e     => e
  | k + 1, e => .dup x (prependDups x k e)

/-- Wrap `AnfExp.drop x` for each variable in `xs` around `e`. -/
def prependDrops (xs : List AnfVar) (e : AnfExp) : AnfExp :=
  xs.foldr AnfExp.drop e

/-- Match-to-Constructor **`reset`/`reuse` Rewriter**:
    Searches `e` for the first `letVal dst (.ctorBox tag fields) rest` where `fields.length == nfields`
    and replaces it with `letVal dst (.reuseCtor reuseTokVar tag fields) rest`!
    Across branches (`ifScalar`), rewrites branches that allocate `nfields` and inserts
    `dropReuse reuseTokVar` on branches that do not allocate `nfields`, returning `(e', didRewrite)`. -/
def tryInsertReuse (reuseTokVar : AnfVar) (nfields : Nat) : AnfExp → AnfExp × Bool
  | .letVal dst (.ctorBox tag fields) rest =>
    if fields.length == nfields then
      (.letVal dst (.reuseCtor reuseTokVar tag fields) rest, true)
    else
      let (rest', hit) := tryInsertReuse reuseTokVar nfields rest
      (.letVal dst (.ctorBox tag fields) rest', hit)
  | .letVal dst rhs rest =>
    let (rest', hit) := tryInsertReuse reuseTokVar nfields rest
    (.letVal dst rhs rest', hit)
  | .ifScalar cond tB fB =>
    let (tB', hitT) := tryInsertReuse reuseTokVar nfields tB
    let (fB', hitF) := tryInsertReuse reuseTokVar nfields fB
    if hitT && hitF then
      (.ifScalar cond tB' fB', true)
    else if hitT then
      (.ifScalar cond tB' (.dropReuse reuseTokVar fB), true)
    else if hitF then
      (.ifScalar cond (.dropReuse reuseTokVar tB) fB', true)
    else
      (.ifScalar cond tB fB, false)
  | other => (other, false)

private def atomVarOpt : AnfAtom → Option AnfVar
  | .var x    => some x
  | .scalar _ => none

private def dedupVars (xs : List AnfVar) : List AnfVar :=
  xs.foldl (init := ([] : List AnfVar)) fun acc x =>
    if acc.contains x then acc else acc ++ [x]

mutual
/-- Bottom-up Perceus precise reference-counting & `reset`/`reuse` elaboration (structurally bounded
    by `fuel` for zero-`WellFounded.fix` kernel WHNF reduction)! -/
def perceusElabExp : Nat → List AnfFunDecl → List AnfVar → Nat → AnfExp → AnfExp × Nat
  | 0, _, _, freshId, e => (e, freshId)
  | fuel + 1, decls, ownedVars, freshId, e =>
    match e with
    | .ret a =>
      let consumed := match a with | .var x => if ownedVars.contains x then [x] else [] | .scalar _ => []
      let needDup  := match a with | .var x => if !ownedVars.contains x then [x] else [] | .scalar _ => []
      let toDrop   := ownedVars.filter (fun v => !consumed.contains v)
      let e0 := prependDrops toDrop (.ret a)
      let e1 := needDup.foldr AnfExp.dup e0
      (e1, freshId)
    | .tailCall fIdx args =>
      let consumedVars : List AnfVar := match decls[fIdx]? with
        | none => args.filterMap atomVarOpt
        | some d =>
          (d.params.zip args).filterMap fun ((_, bm), a) =>
            match bm, a with
            | BorrowMode.owned, AnfAtom.var x => some x
            | _, _                            => none
      let toDrop := ownedVars.filter (fun v => !consumedVars.contains v)
      let uniqueMentioned := dedupVars consumedVars
      let e0 := prependDrops toDrop (.tailCall fIdx args)
      let e1 := uniqueMentioned.foldl (fun acc x =>
        let k := consumedVars.foldl (fun c y => if y == x then c + 1 else c) 0
        let extra := if ownedVars.contains x then k - 1 else k
        prependDups x extra acc) e0
      (e1, freshId)
    | .jmp jpId args =>
      let consumedVars := args.filterMap atomVarOpt
      let toDrop := ownedVars.filter (fun v => !consumedVars.contains v)
      let uniqueMentioned := dedupVars consumedVars
      let e0 := prependDrops toDrop (.jmp jpId args)
      let e1 := uniqueMentioned.foldl (fun acc x =>
        let k := consumedVars.foldl (fun c y => if y == x then c + 1 else c) 0
        let extra := if ownedVars.contains x then k - 1 else k
        prependDups x extra acc) e0
      (e1, freshId)
    | .letVal dst rhs body =>
      -- An owned parent may die before a later use of the borrowed field.
      -- Retain live projections here, before any drop of the parent, and
      -- account for the new reference throughout the continuation.
      let parent := match rhs with
        | .projField obj _ | .arrayGet obj _ => some obj
        | _ => none
      let retain := parent.any (fun obj => ownedVars.contains obj && expMentionsVar dst body)
      let bodyOwnedBase :=
        let kept := ownedVars.filter (fun v => expMentionsVar v body && v != dst)
        if parent.isSome && !retain then kept else dst :: kept
      let (body', fresh1) := perceusElabExp fuel decls bodyOwnedBase freshId body
      let rhsVars : List AnfVar :=
        match rhs with
        | .atom (.var x) => [x]
        | .ctorBox _ fs | .reuseCtor _ _ fs | .mkPap _ _ fs | .mkArray fs =>
          fs.filterMap atomVarOpt
        | .directCall fIdx as =>
          match decls[fIdx]? with
          | none => as.filterMap atomVarOpt
          | some d =>
            (d.params.zip as).filterMap fun ((_, bm), a) =>
              match bm, a with | BorrowMode.owned, AnfAtom.var x => some x | _, _ => none
        | .applyN fn as =>
          (fn :: as).filterMap atomVarOpt
        | .arraySetCow arr _ v | .arrayPushCow arr v =>
          arr :: ([v].filterMap atomVarOpt)
        | _ => []
      let deadOwned := ownedVars.filter (fun v => !rhsVars.contains v && !(expMentionsVar v body && v != dst))
      let allConsumedCandidates := dedupVars rhsVars
      let (dropAfterRhs, dropBeforeRhs) := deadOwned.partition (fun v => rhsTouchesVar v rhs)
      let innerBody := prependDrops dropAfterRhs body'
      let coreLet := AnfExp.letVal dst rhs (if retain then .dup dst innerBody else innerBody)
      let withDups := allConsumedCandidates.foldl (fun acc x =>
        let kRhs := rhsVars.foldl (fun c y => if y == x then c + 1 else c) 0
        let kBody := if ownedVars.contains x && expMentionsVar x body && x != dst then 1 else 0
        let totalNeeded := kRhs + kBody
        let haveOwned := if ownedVars.contains x then 1 else 0
        prependDups x (totalNeeded - haveOwned) acc) coreLet
      (prependDrops dropBeforeRhs withDups, fresh1)
    | .ifScalar cond tB fB =>
      let (tB', fresh1) := perceusElabExp fuel decls ownedVars freshId tB
      let (fB', fresh2) := perceusElabExp fuel decls ownedVars fresh1 fB
      (.ifScalar cond tB' fB', fresh2)
    | .cases scrut alts def? =>
      let scrutOwned := ownedVars.contains scrut
      let otherOwned := ownedVars.filter (fun v => v != scrut)
      let (alts', fresh1) := perceusElabAlts fuel decls scrut scrutOwned otherOwned freshId alts
      let (def', fresh2) := match def? with
        | none => (none, fresh1)
        | some d =>
          let (d', fd) := perceusElabExp fuel decls ownedVars fresh1 d
          (some d', fd)
      (.cases scrut alts' def', fresh2)
    | .jp jpId params jpBody body =>
      let jpOwned := params ++ ownedVars.filter (fun v => !params.contains v && expMentionsVar v jpBody)
      let (jpBody', fresh1) := perceusElabExp fuel decls jpOwned freshId jpBody
      let (body', fresh2) := perceusElabExp fuel decls ownedVars fresh1 body
      (.jp jpId params jpBody' body', fresh2)
    | .dup v body =>
      let (body', f1) := perceusElabExp fuel decls (v :: ownedVars) freshId body
      (.dup v body', f1)
    | .drop v body =>
      let (body', f1) := perceusElabExp fuel decls (ownedVars.filter (· != v)) freshId body
      (.drop v body', f1)
    | .dropReuse r body =>
      let (body', f1) := perceusElabExp fuel decls ownedVars freshId body
      (.dropReuse r body', f1)
    | .reset rDst scrut nf fDsts body =>
      let nextOwned := fDsts ++ ownedVars.filter (· != scrut)
      let (body', f1) := perceusElabExp fuel decls nextOwned freshId body
      (.reset rDst scrut nf fDsts body', f1)

def perceusElabAlts : Nat → List AnfFunDecl → AnfVar → Bool → List AnfVar → Nat →
    List AnfAlt → List AnfAlt × Nat
  | 0, _, _, _, _, freshId, alts => (alts, freshId)
  | _, _, _, _, _, freshId, [] => ([], freshId)
  | fuel + 1, decls, scrut, scrutOwned, otherOwned, freshId, .mk tag isSc fvars armBody :: rest =>
    if scrutOwned && !isSc && !fvars.isEmpty && !expMentionsVar scrut armBody then
      let reuseVar := freshId
      let (rewritten, hit) := tryInsertReuse reuseVar fvars.length armBody
      if hit then
        let armOwned := fvars ++ otherOwned.filter (fun v => !fvars.contains v)
        let (elabBody, f1) := perceusElabExp fuel decls armOwned (freshId + 1) rewritten
        let resetArm := AnfAlt.mk tag false fvars (.reset reuseVar scrut fvars.length fvars elabBody)
        let (rest', f2) := perceusElabAlts fuel decls scrut scrutOwned otherOwned f1 rest
        (resetArm :: rest', f2)
      else
        let armOwned := fvars ++ otherOwned.filter (fun v => !fvars.contains v)
        let (elabBody, f1) := perceusElabExp fuel decls armOwned (freshId + 1) armBody
        let resetDropArm := AnfAlt.mk tag false fvars
          (.reset reuseVar scrut fvars.length fvars (.dropReuse reuseVar elabBody))
        let (rest', f2) := perceusElabAlts fuel decls scrut scrutOwned otherOwned f1 rest
        (resetDropArm :: rest', f2)
    else
      let retainedFVars := if !isSc then fvars.filter (fun fv => expMentionsVar fv armBody) else []
      let baseOwned := if scrutOwned then scrut :: otherOwned else otherOwned
      let fullOwned := retainedFVars ++ baseOwned.filter (fun v => !retainedFVars.contains v)
      let (elabBody0, f1) := perceusElabExp fuel decls fullOwned freshId armBody
      let elabBody := retainedFVars.foldr AnfExp.dup elabBody0
      let (rest', f2) := perceusElabAlts fuel decls scrut scrutOwned otherOwned f1 rest
      (.mk tag isSc fvars elabBody :: rest', f2)
end

/-- Compile a pure `AnfFunDecl` with Perceus precise RC (`dup`/`drop` + `reset`/`reuse` + borrow elision). -/
def perceusCompileDecl (decls : List AnfFunDecl) (d : AnfFunDecl) (fuel : Nat := 256) : AnfFunDecl :=
  let initOwned := d.params.filterMap fun (v, bm) =>
    match bm with | .owned => some v | .borrowed => none
  let (body', fresh') := perceusElabExp fuel decls initOwned d.nextFreshId d.body
  { d with body := body', nextFreshId := fresh' }

/-- Compile an entire `AnfModule` with Perceus precise RC. -/
def perceusCompileModule (m : AnfModule) : AnfModule :=
  { m with funcs := m.funcs.map (perceusCompileDecl m.funcs) }

/-! ## 5b. High-Arity (`> 5` Params) Overflow Argument Tuple Packing for Native `X64`/`Arm64` ABI -/

mutual
/-- Rewrite direct & tail calls targeting functions with `> 5` parameters (`arityMap fIdx = some k`
    with `k > 5`) to pack arguments `4 .. k-1` into a single boxed tuple (`ctorBox 0 overflow`)
    passed in the 5th ABI register (`a4`), before `perceusCompileModule` elaborates `dup`/`drop`/`reuse`! -/
def packOverflowCallsExp : Nat → List (Nat × Nat) → Nat → AnfExp → AnfExp × Nat
  | 0, _, freshId, e => (e, freshId)
  | fuel + 1, arMap, freshId, e =>
    match e with
    | .ret a => (.ret a, freshId)
    | .jmp j as => (.jmp j as, freshId)
    | .tailCall fIdx as =>
      if as.length > 5 then
        let head4 := as.take 4
        let rest  := as.drop 4
        let tupV  := freshId
        (.letVal tupV (.ctorBox 0 rest) (.tailCall fIdx (head4 ++ [.var tupV])), freshId + 1)
      else
        (.tailCall fIdx as, freshId)
    | .letVal dst (.directCall fIdx as) body =>
      let (body', f1) := packOverflowCallsExp fuel arMap freshId body
      if as.length > 5 then
        let head4 := as.take 4
        let rest  := as.drop 4
        let tupV  := f1
        (.letVal tupV (.ctorBox 0 rest) (.letVal dst (.directCall fIdx (head4 ++ [.var tupV])) body'), f1 + 1)
      else
        (.letVal dst (.directCall fIdx as) body', f1)
    | .letVal dst rhs body =>
      let (body', f1) := packOverflowCallsExp fuel arMap freshId body
      (.letVal dst rhs body', f1)
    | .dup v body =>
      let (body', f1) := packOverflowCallsExp fuel arMap freshId body
      (.dup v body', f1)
    | .drop v body =>
      let (body', f1) := packOverflowCallsExp fuel arMap freshId body
      (.drop v body', f1)
    | .dropReuse r body =>
      let (body', f1) := packOverflowCallsExp fuel arMap freshId body
      (.dropReuse r body', f1)
    | .reset r sc nf fs body =>
      let (body', f1) := packOverflowCallsExp fuel arMap freshId body
      (.reset r sc nf fs body', f1)
    | .ifScalar c tB fB =>
      let (tB', f1) := packOverflowCallsExp fuel arMap freshId tB
      let (fB', f2) := packOverflowCallsExp fuel arMap f1 fB
      (.ifScalar c tB' fB', f2)
    | .jp j ps jB body =>
      let (jB', f1) := packOverflowCallsExp fuel arMap freshId jB
      let (body', f2) := packOverflowCallsExp fuel arMap f1 body
      (.jp j ps jB' body', f2)
    | .cases sc alts def? =>
      let (alts', f1) := packOverflowCallsAlts fuel arMap freshId alts
      let (def', f2) := match def? with
        | none => (none, f1)
        | some d =>
          let (d', fd) := packOverflowCallsExp fuel arMap f1 d
          (some d', fd)
      (.cases sc alts' def', f2)

def packOverflowCallsAlts : Nat → List (Nat × Nat) → Nat → List AnfAlt → List AnfAlt × Nat
  | 0, _, freshId, alts => (alts, freshId)
  | _, _, freshId, [] => ([], freshId)
  | fuel + 1, arMap, freshId, .mk tg isS fv b :: rest =>
    let (b', f1) := packOverflowCallsExp fuel arMap freshId b
    let (rest', f2) := packOverflowCallsAlts fuel arMap f1 rest
    (.mk tg isS fv b' :: rest', f2)
end

/-- Lower any `> 5`-parameter `AnfFunDecl` in `m` to `5` parameters (`a0..a3` + boxed tuple `a4`)
    before Perceus elaboration so all lowered `SinterFunc`s satisfy native `X64`/`Arm64` `arity ≤ 5`. -/
def packOverflowArityModule (m : AnfModule) (fuel : Nat := 256) : AnfModule :=
  if m.funcs.all (fun d => d.params.length <= 5) then m
  else
    let arMap := (List.range m.funcs.length).map fun i => (i, m.funcs[i]!.params.length)
    let funcs' := m.funcs.map fun d =>
      let startFresh := Nat.max d.nextFreshId 10000
      let (bRew, f1) := packOverflowCallsExp fuel arMap startFresh d.body
      if d.params.length <= 5 then
        { d with body := bRew, nextFreshId := f1 }
      else
        let head4 := d.params.take 4
        let over  := d.params.drop 4
        let tupParam : AnfVar := f1
        let unpackedBody := (List.range over.length).foldr
          (fun idx acc =>
            let (origV, _) := over[idx]!
            AnfExp.letVal origV (.projField tupParam idx) acc)
          bRew
        { d with
          params      := head4 ++ [(tupParam, .owned)]
          body        := unpackedBody
          nextFreshId := f1 + 8 }
    { m with funcs := funcs' }

/-! ## 6. Lowering `ANF-Perceus` to `SinterSSA` (`lowerAnfToSinterModule`) -/

/-- Runtime procedure indices in a lowered `SinterModule` (matching `Sinter.Runtime.Allocator.runtimeFuncs`):
    `0 = mach_alloc_obj`, `1 = mach_dup_val`, `2 = mach_drop_lazy`, `3 = mach_reset_obj`,
    `4 = mach_reuse_or_alloc`, `5 = mach_free_shell`, `6 = mach_drain_drops`.
    User ANF procedures start at index `runtimeBaseFuncs` (`7` when linked with `runtimeFuncs`,
    or `0` in standalone scalar/unboxed lowering). -/
def runtimeAllocIdx      : UInt16 := 0
def runtimeDupIdx        : UInt16 := 1
def runtimeDropIdx       : UInt16 := 2
def runtimeResetIdx      : UInt16 := 3
def runtimeReuseAllocIdx : UInt16 := 4
def runtimeFreeShellIdx  : UInt16 := 5
def runtimeDrainDropsIdx : UInt16 := 6

/-- SSA basic-block & linear-token lowering state for `ANF-Perceus → SinterSSA`. -/
structure LowerSt where
  regTypes  : Array ValTy := #[]
  blocks    : Array SinterBlock := #[]
  slots     : Array SinterSlot := #[]
  args      : Array VReg := #[]
  curStart  : Nat := 0
  curParO   : UInt16 := 0
  curParC   : UInt8 := 0
  curTokP   : VReg := 0
  liveTok   : VReg := 0
  varMap    : List (AnfVar × VReg) := []
  jpBlkMap  : List (Nat × UInt16) := []
  nextObsId : UInt32 := 100
  baseFuncs : Nat := 0
  /-- Dominating literal registers seeded once by the optional scalar pass. -/
  scalarPool : Option (List (UInt64 × VReg)) := none

/-- Iota-strict state monad (`0` `StateT` $2^N$ beta-duplication in kernel WHNF!). -/
structure LowerM (α : Type) where
  run : LowerSt → α × LowerSt

instance : Monad LowerM where
  pure a := ⟨fun s => (a, s)⟩
  bind m f := ⟨fun s =>
    match m.run s with
    | (a, ⟨rt, bl, sl, ar, cs, po, pc, tp, lt, vm, jm, no, bf, pool⟩) =>
      (f a).run ⟨rt, bl, sl, ar, cs, po, pc, tp, lt, vm, jm, no, bf, pool⟩⟩

instance : MonadStateOf LowerSt LowerM where
  get := ⟨fun s => (s, s)⟩
  set s' := ⟨fun _ => ((), s')⟩
  modifyGet f := ⟨fun s =>
    match f s with
    | (a, ⟨rt, bl, sl, ar, cs, po, pc, tp, lt, vm, jm, no, bf, pool⟩) =>
      (a, ⟨rt, bl, sl, ar, cs, po, pc, tp, lt, vm, jm, no, bf, pool⟩)⟩

namespace LowerM

def freshVReg (ty : ValTy := .i64) : LowerM VReg := do
  let s ← get
  let r := s.regTypes.size.toUInt16
  set { s with regTypes := s.regTypes.push ty }
  return r

def bindAnfVar (v : AnfVar) (r : VReg) : LowerM Unit :=
  modify fun s => { s with varMap := (v, r) :: s.varMap }

def pushArgRegs (rs : List VReg) : LowerM (UInt16 × UInt8) := do
  let s ← get
  let off := s.args.size.toUInt16
  let args' := rs.foldl Array.push s.args
  set { s with args := args' }
  return (off, rs.length.toUInt8)

def emitSlot (sl : SinterSlot) : LowerM Unit :=
  modify fun s => { s with slots := s.slots.push sl }

def emitConst (imm : UInt64) : LowerM VReg := do
  let r ← freshVReg .i64
  emitSlot (.const64 .i64 r imm)
  return r

def emitObs : LowerM Unit := do
  let s ← get
  let id := s.nextObsId
  set { s with nextObsId := id + 1 }
  emitSlot (.observePt id s.liveTok)

/-- Reserve `n` basic-block IDs up front so forward/join-point/branch targets have exact indices. -/
def allocBlockHeader (paramVars : List AnfVar) : LowerM (UInt16 × List VReg × VReg × UInt16 × UInt8) := do
  let pRegs ← paramVars.mapM (fun _ => freshVReg .i64)
  let tokP ← freshVReg .tok
  let (pOff, pCnt) ← pushArgRegs pRegs
  let s ← get
  let blkId := s.blocks.size.toUInt16
  let placeholder : SinterBlock := { startOp := 0, endOp := 0, paramsOff := pOff, paramsCnt := pCnt, tokParam := tokP }
  set { s with blocks := s.blocks.push placeholder }
  return (blkId, pRegs, tokP, pOff, pCnt)

def startAllocatedBlock (blkId : UInt16) (paramVars : List AnfVar) (pRegs : List VReg)
    (tokP : VReg) (pOff : UInt16) (pCnt : UInt8) : LowerM Unit := do
  (paramVars.zip pRegs).forM fun (v, r) => bindAnfVar v r
  modify fun s => { s with
    curStart := s.slots.size
    curParO  := pOff
    curParC  := pCnt
    curTokP  := tokP
    liveTok  := tokP }
  let _ := blkId

def sealAllocatedBlock (blkId : UInt16) (term : SinterSlot) : LowerM Unit := do
  emitSlot term
  let s ← get
  let blk : SinterBlock := {
    startOp   := s.curStart.toUInt32
    endOp     := s.slots.size.toUInt32
    paramsOff := s.curParO
    paramsCnt := s.curParC
    tokParam  := s.curTokP }
  set { s with blocks := s.blocks.set! blkId.toNat blk }

def resolveAtom (a : AnfAtom) : LowerM VReg := do
  match a with
  | .scalar n => emitConst (tagScalar n)
  | .var x =>
    let s ← get
    match s.varMap.find? (fun p => p.1 == x) with
    | some (_, r) => return r
    | none        => emitConst erasedScalarWord

def emitCallSlot (callee : UInt16) (argRegs : List VReg) : LowerM VReg := do
  let (aOff, aCnt) ← pushArgRegs argRegs
  let dst ← freshVReg .i64
  let tokOut ← freshVReg .tok
  let tokIn := (← get).liveTok
  emitSlot (.call .i64 dst tokOut callee aOff aCnt tokIn)
  modify fun s => { s with liveTok := tokOut }
  return dst

def emitHeapLoad (ptrReg : VReg) (disp : UInt32) : LowerM VReg := do
  let dst ← freshVReg .i64
  let tok := (← get).liveTok
  emitSlot (.sliceLoad .w64 true dst 0 ptrReg tok disp)
  return dst

def emitHeapStore (ptrReg valReg : VReg) (disp : UInt32) : LowerM Unit := do
  let tokOut ← freshVReg .tok
  let tokIn := (← get).liveTok
  emitSlot (.sliceStore .w64 tokOut 0 ptrReg valReg tokIn disp)
  modify fun s => { s with liveTok := tokOut }

/-- Shared arithmetic emitter. Both operands are raw payloads. -/
def emitRawPrim (op : AnfPrimOp) (ua ub : VReg) : LowerM VReg := do
  let raw ← freshVReg .i64
  match op with
  | .add    => emitSlot (.alu .add64 raw ua ub)
  | .sub    =>
    let ltR ← freshVReg .i64
    let zR ← emitConst 0
    let diffR ← freshVReg .i64
    emitSlot (.cmp .ult false ltR ua ub)
    emitSlot (.alu .sub64 diffR ua ub)
    emitSlot (.select .i64 raw ltR zR diffR)
  | .mul    => emitSlot (.alu .mul64 raw ua ub)
  | .div    =>
    let isZ ← freshVReg .i64
    let zR ← emitConst 0
    let oR ← emitConst 1
    let safeB ← freshVReg .i64
    let qR ← freshVReg .i64
    emitSlot (.cmp .eq false isZ ub zR)
    emitSlot (.select .i64 safeB isZ oR ub)
    emitSlot (.alu .udiv64 qR ua safeB)
    emitSlot (.select .i64 raw isZ zR qR)
  | .mod    =>
    let isZ ← freshVReg .i64
    let zR ← emitConst 0
    let oR ← emitConst 1
    let safeB ← freshVReg .i64
    let rR ← freshVReg .i64
    emitSlot (.cmp .eq false isZ ub zR)
    emitSlot (.select .i64 safeB isZ oR ub)
    emitSlot (.alu .urem64 rR ua safeB)
    emitSlot (.select .i64 raw isZ zR rR)
  | .bitAnd => emitSlot (.alu .and64 raw ua ub)
  | .bitOr  => emitSlot (.alu .or64 raw ua ub)
  | .bitXor => emitSlot (.alu .xor64 raw ua ub)
  | .shl    => emitSlot (.alu .shl64 raw ua ub)
  | .lshr   => emitSlot (.alu .lshr64 raw ua ub)
  | .eq     => emitSlot (.cmp .eq false raw ua ub)
  | .lt     => emitSlot (.cmp .ult false raw ua ub)
  | .le     => emitSlot (.cmp .ule false raw ua ub)
  | .mask8  => emitSlot (.aluImm .and64 raw ua 0xFF)
  | .mask16 => emitSlot (.aluImm .and64 raw ua 0xFFFF)
  | .mask32 => emitSlot (.alu .zext32 raw ua ua)
  return raw

def emitTag (raw : VReg) : LowerM VReg := do
  let shl ← freshVReg .i64
  let out ← freshVReg .i64
  emitSlot (.aluImm .shl64 shl raw 1)
  emitSlot (.aluImm .or64 out shl 1)
  return out

/-- Emit tagged-scalar primitive operation (`untag` → `SinterSSA` ALU/CMP → `tagScalar`). -/
def emitTaggedPrim (op : AnfPrimOp) (ra rb : VReg) : LowerM VReg := do
  let ua ← freshVReg .i64
  let ub ← freshVReg .i64
  emitSlot (.aluImm .lshr64 ua ra 1)
  emitSlot (.aluImm .lshr64 ub rb 1)
  emitTag (← emitRawPrim op ua ub)

def lowerRhs (hasRuntime : Bool) (rhs : AnfRhs) : LowerM VReg := do
  match rhs with
  | .atom a => resolveAtom a
  | .prim op a b =>
    let ra ← resolveAtom a
    let rb ← resolveAtom b
    emitTaggedPrim op ra rb
  | .ctorBox tag fields =>
    let fRegs ← fields.mapM resolveAtom
    if hasRuntime then
      let tagR ← emitConst tag.toUInt64
      let nfR  ← emitConst fields.length.toUInt64
      let ptrR ← emitCallSlot runtimeAllocIdx [tagR, nfR]
      (List.range fRegs.length).forM fun i =>
        emitHeapStore ptrR fRegs[i]! ((8 * (i + 1)).toUInt32)
      return ptrR
    else
      emitConst (tagScalar tag.toUInt64)
  | .reuseCtor reuseVar tag fields =>
    let fRegs ← fields.mapM resolveAtom
    if hasRuntime then
      let rTok ← resolveAtom (.var reuseVar)
      let tagR ← emitConst tag.toUInt64
      let nfR  ← emitConst fields.length.toUInt64
      let ptrR ← emitCallSlot runtimeReuseAllocIdx [rTok, tagR, nfR]
      (List.range fRegs.length).forM fun i =>
        emitHeapStore ptrR fRegs[i]! ((8 * (i + 1)).toUInt32)
      return ptrR
    else
      emitConst (tagScalar tag.toUInt64)
  | .projField obj idx =>
    let objR ← resolveAtom (.var obj)
    emitHeapLoad objR ((8 * (idx + 1)).toUInt32)
  | .directCall fIdx args =>
    let aRegs ← args.mapM resolveAtom
    let base := (← get).baseFuncs
    emitCallSlot (base + fIdx).toUInt16 aRegs
  | .mkPap fIdx arity captured =>
    let cRegs ← captured.mapM resolveAtom
    if hasRuntime then
      let tagR ← emitConst closureObjTag.toUInt64
      let nfR  ← emitConst (cRegs.length + 1).toUInt64
      let ptrR ← emitCallSlot runtimeAllocIdx [tagR, nfR]
      let metaWord : UInt64 := fIdx.toUInt64 ||| (arity.toUInt64 <<< 16) ||| (cRegs.length.toUInt64 <<< 32)
      let metaR ← emitConst metaWord
      emitHeapStore ptrR metaR 8
      (List.range cRegs.length).forM fun i =>
        emitHeapStore ptrR cRegs[i]! ((8 * (i + 2)).toUInt32)
      return ptrR
    else
      emitConst erasedScalarWord
  | .applyN clos args =>
    -- Direct value passthrough / dynamic dispatch stub when lowered without trampoline;
    -- full multi-arity PAP saturation runs in `evalPureExp`/`evalRcExp` and static saturation lowers to `directCall`
    let _ ← args.mapM resolveAtom
    resolveAtom clos
  | .mkArray elems =>
    let eRegs ← elems.mapM resolveAtom
    if hasRuntime then
      let tagR ← emitConst arrayObjTag.toUInt64
      let nfR  ← emitConst eRegs.length.toUInt64
      let ptrR ← emitCallSlot runtimeAllocIdx [tagR, nfR]
      (List.range eRegs.length).forM fun i =>
        emitHeapStore ptrR eRegs[i]! ((8 * (i + 1)).toUInt32)
      return ptrR
    else
      emitConst erasedScalarWord
  | .arrayLen arr =>
    let arrR ← resolveAtom (.var arr)
    let hdrR ← emitHeapLoad arrR 0
    let nfR ← freshVReg .i64
    let shlR ← freshVReg .i64
    let tagR ← freshVReg .i64
    emitSlot (.aluImm .lshr64 nfR hdrR 48)
    emitSlot (.aluImm .shl64 shlR nfR 1)
    emitSlot (.aluImm .or64 tagR shlR 1)
    return tagR
  | .arrayGet arr idx =>
    let arrR ← resolveAtom (.var arr)
    let idxR ← resolveAtom idx
    let uIdx ← freshVReg .i64
    let offR ← freshVReg .i64
    let ptrOff ← freshVReg .i64
    emitSlot (.aluImm .lshr64 uIdx idxR 1)
    emitSlot (.aluImm .shl64 offR uIdx 3)
    emitSlot (.alu .add64 ptrOff arrR offR)
    emitHeapLoad ptrOff 8
  | .arraySetCow arr idx val =>
    let arrR ← resolveAtom (.var arr)
    let idxR ← resolveAtom idx
    let valR ← resolveAtom val
    let uIdx ← freshVReg .i64
    let offR ← freshVReg .i64
    let ptrOff ← freshVReg .i64
    emitSlot (.aluImm .lshr64 uIdx idxR 1)
    emitSlot (.aluImm .shl64 offR uIdx 3)
    emitSlot (.alu .add64 ptrOff arrR offR)
    emitHeapStore ptrOff valR 8
    return arrR
  | .arrayPushCow arr val =>
    let arrR ← resolveAtom (.var arr)
    let _ ← resolveAtom val
    return arrR

/-- A local lowering pass may emit a pure scalar prefix and supply an already
decoded condition when its remaining expression starts with an ifScalar. -/
abbrev PrefixLowering := AnfExp → LowerM (AnfExp × Option VReg)
def noFusion : PrefixLowering := fun e => pure (e, none)

mutual
/-- Lower an `AnfExp` terminating current basic block `curBlk`, turning `jp`/`jmp`, `ifScalar`,
    and `cases` into `SinterSSA` CFG blocks with block parameters, and `tailCall` into `SinterSlot.tailCall`! -/
def lowerExpInBlock (fuel : Nat) (hasRuntime : Bool) (curBlk : UInt16) (e : AnfExp)
    (fuse : PrefixLowering := noFusion) : LowerM Unit := do
  match fuel with
  | 0 => sealAllocatedBlock curBlk (.trap 99)
  | fuel' + 1 =>
    let (rest, rawCond) ← fuse e
    match rest with
    | .ret a =>
      let r ← resolveAtom a
      let tok := (← get).liveTok
      sealAllocatedBlock curBlk (.ret .i64 r tok)
    | .tailCall fIdx args =>
      let aRegs ← args.mapM resolveAtom
      let (aOff, aCnt) ← pushArgRegs aRegs
      let base := (← get).baseFuncs
      let tok := (← get).liveTok
      sealAllocatedBlock curBlk (.tailCall (base + fIdx).toUInt16 aOff aCnt tok)
    | .letVal dst rhs body =>
      let r ← lowerRhs hasRuntime rhs
      bindAnfVar dst r
      lowerExpInBlock fuel' hasRuntime curBlk body fuse
    | .dup v body =>
      if hasRuntime then
        let vr ← resolveAtom (.var v)
        let vr' ← emitCallSlot runtimeDupIdx [vr]
        bindAnfVar v vr'
      lowerExpInBlock fuel' hasRuntime curBlk body fuse
    | .drop v body =>
      if hasRuntime then
        let vr ← resolveAtom (.var v)
        let _ ← emitCallSlot runtimeDropIdx [vr]
      lowerExpInBlock fuel' hasRuntime curBlk body fuse
    | .dropReuse r body =>
      if hasRuntime then
        let rr ← resolveAtom (.var r)
        let _ ← emitCallSlot runtimeFreeShellIdx [rr]
      lowerExpInBlock fuel' hasRuntime curBlk body fuse
    | .reset reuseDst scrut nfields fieldDsts body =>
      let sr ← resolveAtom (.var scrut)
      -- Load `fieldDsts` first, `dup` them so `mach_reset_obj` can uniformly decrement/enqueue children!
      (List.range nfields).forM fun i => do
        if h : i < fieldDsts.length then
          let fr ← emitHeapLoad sr ((8 * (i + 1)).toUInt32)
          let frOwned ← if hasRuntime then emitCallSlot runtimeDupIdx [fr] else pure fr
          bindAnfVar fieldDsts[i] frOwned
      let tokR ← if hasRuntime then emitCallSlot runtimeResetIdx [sr] else emitConst 0
      bindAnfVar reuseDst tokR
      lowerExpInBlock fuel' hasRuntime curBlk body fuse
    | .jp jpId params jpBody body =>
      -- Allocate join-point target `SinterBlock` with block parameters `params`!
      let (jpBlk, pRegs, tokP, pOff, pCnt) ← allocBlockHeader params
      let savedMap := (← get).varMap
      let savedJps := (← get).jpBlkMap
      modify fun s => { s with jpBlkMap := (jpId, jpBlk) :: s.jpBlkMap }
      lowerExpInBlock fuel' hasRuntime curBlk body fuse
      -- Now emit `jpBlk` (with `ObservePt` so backward jumps to `jpBlk` satisfy `checkObserveBounded`!)
      modify fun s => { s with varMap := savedMap, jpBlkMap := (jpId, jpBlk) :: savedJps }
      startAllocatedBlock jpBlk params pRegs tokP pOff pCnt
      emitObs
      lowerExpInBlock fuel' hasRuntime jpBlk jpBody fuse
    | .jmp jpId args =>
      let aRegs ← args.mapM resolveAtom
      let jps := (← get).jpBlkMap
      match jps.find? (fun p => p.1 == jpId) with
      | some (_, tgtBlk) =>
        let (aOff, aCnt) ← pushArgRegs aRegs
        let tok := (← get).liveTok
        sealAllocatedBlock curBlk (.br tgtBlk aOff aCnt tok)
      | none =>
        sealAllocatedBlock curBlk (.trap 98)
    | .ifScalar cond tB fB =>
      let uCond ← match rawCond with
        | some r => pure r
        | none => do
          let cr ← resolveAtom cond
          let r ← freshVReg .i64
          emitSlot (.aluImm .lshr64 r cr 1)
          pure r
      let (tBlk, _, tTok, tPOff, tPCnt) ← allocBlockHeader []
      let (fBlk, _, fTok, fPOff, fPCnt) ← allocBlockHeader []
      let (eOff, eCnt) ← pushArgRegs []
      let tok := (← get).liveTok
      sealAllocatedBlock curBlk (.brCond uCond tBlk eOff eCnt fBlk eOff eCnt tok)
      let savedMap := (← get).varMap
      startAllocatedBlock tBlk [] [] tTok tPOff tPCnt
      lowerExpInBlock fuel' hasRuntime tBlk tB fuse
      modify fun s => { s with varMap := savedMap }
      startAllocatedBlock fBlk [] [] fTok fPOff fPCnt
      lowerExpInBlock fuel' hasRuntime fBlk fB fuse
    | .cases scrut alts def? =>
      let sr ← resolveAtom (.var scrut)
      lowerAltsChain fuel' hasRuntime curBlk sr alts def? fuse

def lowerAltsChain (fuel : Nat) (hasRuntime : Bool) (curBlk : UInt16) (sr : VReg)
    (alts : List AnfAlt) (def? : Option AnfExp)
    (fuse : PrefixLowering := noFusion) : LowerM Unit := do
  match fuel with
  | 0 => sealAllocatedBlock curBlk (.trap 97)
  | fuel' + 1 =>
    match alts with
    | [] =>
      match def? with
      | some d => lowerExpInBlock fuel' hasRuntime curBlk d fuse
      | none   => sealAllocatedBlock curBlk (.trap 96)
    | [AnfAlt.mk _ isSc fvars body] =>
      if def?.isNone then
        if !isSc then
          (List.range fvars.length).forM fun i => do
            let fr ← emitHeapLoad sr ((8 * (i + 1)).toUInt32)
            bindAnfVar fvars[i]! fr
        lowerExpInBlock fuel' hasRuntime curBlk body fuse
      else
        -- Still test tag against default branch
        let condR ← emitTagMatch sr isSc (match alts.head? with | some (.mk t _ _ _) => t | none => 0)
        let (armBlk, _, aTok, aPOff, aPCnt) ← allocBlockHeader []
        let (defBlk, _, dTok, dPOff, dPCnt) ← allocBlockHeader []
        let (eOff, eCnt) ← pushArgRegs []
        let tok := (← get).liveTok
        sealAllocatedBlock curBlk (.brCond condR armBlk eOff eCnt defBlk eOff eCnt tok)
        let savedMap := (← get).varMap
        startAllocatedBlock armBlk [] [] aTok aPOff aPCnt
        if !isSc then
          (List.range fvars.length).forM fun i => do
            let fr ← emitHeapLoad sr ((8 * (i + 1)).toUInt32)
            bindAnfVar fvars[i]! fr
        lowerExpInBlock fuel' hasRuntime armBlk body fuse
        modify fun s => { s with varMap := savedMap }
        startAllocatedBlock defBlk [] [] dTok dPOff dPCnt
        match def? with
        | some d => lowerExpInBlock fuel' hasRuntime defBlk d fuse
        | none   => sealAllocatedBlock defBlk (.trap 96)
    | AnfAlt.mk tag isSc fvars body :: rest =>
      let condR ← emitTagMatch sr isSc tag
      let (armBlk, _, aTok, aPOff, aPCnt) ← allocBlockHeader []
      let (nxtBlk, _, nTok, nPOff, nPCnt) ← allocBlockHeader []
      let (eOff, eCnt) ← pushArgRegs []
      let tok := (← get).liveTok
      sealAllocatedBlock curBlk (.brCond condR armBlk eOff eCnt nxtBlk eOff eCnt tok)
      let savedMap := (← get).varMap
      startAllocatedBlock armBlk [] [] aTok aPOff aPCnt
      if !isSc then
        (List.range fvars.length).forM fun i => do
          let fr ← emitHeapLoad sr ((8 * (i + 1)).toUInt32)
          bindAnfVar fvars[i]! fr
      lowerExpInBlock fuel' hasRuntime armBlk body fuse
      modify fun s => { s with varMap := savedMap }
      startAllocatedBlock nxtBlk [] [] nTok nPOff nPCnt
      lowerAltsChain fuel' hasRuntime nxtBlk sr rest def? fuse
where
  emitTagMatch (sr : VReg) (isSc : Bool) (tag : UInt16) : LowerM VReg := do
    if isSc then
      let expected ← emitConst (tagScalar tag.toUInt64)
      let eqR ← freshVReg .i64
      emitSlot (.cmp .eq false eqR sr expected)
      return eqR
    else
      -- Check `(sr &&& 1) == 0` AND `((Arena0[sr] >>> 32) &&& 0xFFFF) == tag`:
      -- Note: branchless masked load on `sr` is always safe in `ArenaView` even when `sr` is scalar!
      let lowBit ← freshVReg .i64
      let zR ← emitConst 0
      let isBox ← freshVReg .i64
      emitSlot (.aluImm .and64 lowBit sr 1)
      emitSlot (.cmp .eq false isBox lowBit zR)
      let hdrR ← emitHeapLoad sr 0
      let shR ← freshVReg .i64
      let tgR ← freshVReg .i64
      let expTg ← emitConst tag.toUInt64
      let tgEq ← freshVReg .i64
      let both ← freshVReg .i64
      emitSlot (.aluImm .lshr64 shR hdrR 32)
      emitSlot (.aluImm .and64 tgR shR 0xFFFF)
      emitSlot (.cmp .eq false tgEq tgR expTg)
      emitSlot (.alu .and64 both isBox tgEq)
      return both
end

/-- Sort sealed basic blocks into ascending `startOp` order and rewrite intra-procedure
    `.br` / `.brCond` block targets so `blocks` partitions `0 .. numOps` contiguously
    (matching `Sinter.Cert.layoutFunc`'s `blk.startOp == first` invariant!). -/
private def canonicalizeFuncBlocks (blocks : Array SinterBlock) (slots : Array SinterSlot) :
    Array SinterBlock × Array SinterSlot :=
  let n := blocks.size
  let indexed : List (Nat × SinterBlock) := (List.range n).map fun i => (i, blocks[i]!)
  let rec insertByStart (x : Nat × SinterBlock) : List (Nat × SinterBlock) → List (Nat × SinterBlock)
    | [] => [x]
    | y :: ys => if x.2.startOp.toNat < y.2.startOp.toNat then x :: y :: ys else y :: insertByStart x ys
  let sorted := indexed.foldr insertByStart []
  let isAlreadySorted := (List.range n).all fun i =>
    match (sorted.drop i).head? with
    | some (oldIdx, _) => oldIdx == i
    | none => true
  if isAlreadySorted then (blocks, slots)
  else
    let remapList : List (Nat × UInt16) :=
      (List.range sorted.length).filterMap fun newIdx =>
        ((sorted.drop newIdx).head?).map fun (oldIdx, _) => (oldIdx, newIdx.toUInt16)
    let mapBlk (b : UInt16) : UInt16 :=
      match remapList.find? (fun p => p.1 == b.toNat) with
      | some (_, nb) => nb
      | none         => b
    let newBlocks := (sorted.map Prod.snd).toArray
    let newSlots := (slots.toList.map fun sl =>
      match sl with
      | .br tgt aO aC tIn => .br (mapBlk tgt) aO aC tIn
      | .brCond c tb tO tC fb fO fC tIn => .brCond c (mapBlk tb) tO tC (mapBlk fb) fO fC tIn
      | other => other).toArray
    (newBlocks, newSlots)

/-- Lower a single `AnfFunDecl` into a `SinterFunc` (`ObservePt` emitted at procedure entry so mutual
    tail-calls and self-loops satisfy `checkObserveBounded`). -/
def lowerAnfDecl (runtimeFuncs : Array SinterFunc) (d : AnfFunDecl) (fuel : Nat := 512)
    (fuse : PrefixLowering := noFusion) : SinterFunc :=
  let paramVars := d.params.map Prod.fst
  let hasRt := runtimeFuncs.size >= 7
  let act : LowerM Unit := do
    let (b0, pRegs, tokP, pOff, pCnt) ← allocBlockHeader paramVars
    startAllocatedBlock b0 paramVars pRegs tokP pOff pCnt
    emitObs
    lowerExpInBlock fuel hasRt b0 d.body fuse
  let (_, st) := act.run { baseFuncs := runtimeFuncs.size }
  let (cBlocks, cSlots) := canonicalizeFuncBlocks st.blocks st.slots
  SinterFunc.ofSlots d.name paramVars.length.toUInt8 .i64 st.regTypes cBlocks cSlots st.args

/-- Lower a complete `ANF-Perceus` module (linking `runtimeFuncs` at `0..k-1` when provided) into a `SinterModule`. -/
def lowerAnfToSinterModule (m : AnfModule) (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 512)
    (fuse : PrefixLowering := noFusion) : SinterModule :=
  let userFuncs := (m.funcs.map fun d => lowerAnfDecl runtimeFuncs d fuel fuse).toArray
  { funcs     := runtimeFuncs ++ userFuncs
    entryFunc := (runtimeFuncs.size + m.entryFunc).toUInt16 }

end LowerM

export LowerM (lowerAnfDecl lowerAnfToSinterModule)

end Sinter.Perceus
