/- SPDX-License-Identifier: AGPL-3.0-only -/
import Std.Data.HashSet.Lemmas
import Std.Data.TreeMap.Basic
import Sinter.Perceus.BigNatLayout
import Sinter.Perceus.Ref
import Sinter.Ir.SinterSsa
import Sinter.Ir.Sem
import Sinter.Ir.WfFast
import Sinter.Perceus.ByteLayout
import Sinter.Perceus.ReturnABI
import Sinter.Perceus.WorkerOrigin
import Sinter.Runtime.FlightLayout

/-!
# `ANF-Perceus`: Constructor-Level Upper IR, Perceus `dup`/`drop` + `reset`/`reuse` Pass & `SinterSSA` Lowering (`Sinter.Perceus.Anf`)

Implements the constructor-level `ANF-Perceus` intermediate representation sitting strictly *above*
flat 64-bit register/word `SinterSSA`:
1. **64-Bit Value & Object Representation**:
   - **Tagged unboxed scalars**: `(val <<< 1) ||| 1` (`low bit = 1`) for nullary constructors
     (`Bool`, `Option.none`, `List.nil`, enums, erased `.zero`-qty/`Prop` unit) and unboxed fast-path
     scalars (small Nat and small Int). Typed unsigned words travel raw. Exact numbers
     outside the immediate range use non-scanned limb storage.
   - **Boxed heap objects**: 8-byte aligned arena pointers (`ptr ≥ 128`, `(ptr &&& 1) == 0`) starting
     with `[ rc : UInt32 | tag : UInt16 | scan : UInt8 | raw : UInt8 ]` followed by the
     scanned prefix and an unboxed, unscanned tail.
   - **Higher-order closures (`closureTag = 0xFFFE`)**: Exact-arity statically-known calls compile
     directly to `SinterSlot.call` / `SinterSlot.tailCall` (`0` closure allocation); partial applications
     (PAP) and over-applications route through `applyN`.
   - **Borrowed linear slice/array handles (`arrayTag = 0xFFFD`)**: `rc == 1` COW in-place
     `Array.set` (`arraySetCow`) and packed `ByteArray.push` (`ByteOp.push`) when capacity permits.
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

namespace Sinter.Core
/-- Shared demand lattice for ownership lowering and FIP certificates. -/
inductive FIPGrade where
  | zero | uniq | lin | linExact | omega | bot
  deriving BEq, DecidableEq, Repr, Inhabited

namespace FIPGrade

def add : FIPGrade → FIPGrade → FIPGrade
  | .zero, b | b, .zero => b
  | .lin, .lin | .lin, .omega | .omega, .lin | .omega, .omega => .omega
  | _,_ => .bot

end FIPGrade
end Sinter.Core

namespace Sinter.Perceus

open Sinter.Ir.Slab
open Sinter.Ir

/-! ## 1. Tagged Unboxed Scalars & 64-Bit Boxed Object Header Codec -/

/-- Special boxed object tags for higher-order closures (PAPs) and COW arrays/byte-slices. -/
def closureObjTag : UInt16 := 0xFFFE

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

/-- The scalar subset only. The ANF value and constructor representations
    are raw words. Only the SSA instructions between bitcasts use FP registers. -/
inductive F64Prim where
  | add | sub | mul | div | sqrt | neg | eq | lt | le | fromUInt
  deriving DecidableEq, Repr, Inhabited

open Sinter.Isa.FloatSimd in
def F64Prim.opcode : F64Prim → FpSimdOp
  | .add => .f64AddRaw
  | .sub => .f64SubRaw
  | .mul => .f64MulRaw
  | .div => .f64DivRaw
  | .sqrt => .f64SqrtRaw
  | .neg => .f64NegRaw
  | .eq => .f64Eq
  | .lt => .f64Lt
  | .le => .f64Le
  | .fromUInt => .f64ConvertUI64

def F64Prim.isComparison : F64Prim → Bool
  | .eq | .lt | .le => true
  | _ => false

def F64Prim.unary : F64Prim → Bool
  | .sqrt | .neg | .fromUInt => true
  | _ => false

open Sinter.Isa.FloatSimd in
def F64Prim.eval (op : F64Prim) (a b : UInt64) : UInt64 :=
  match op with
  | .add => (Float.ofBits a + Float.ofBits b).toBits
  | .sub => (Float.ofBits a - Float.ofBits b).toBits
  | .mul => (Float.ofBits a * Float.ofBits b).toBits
  | .div => (Float.ofBits a / Float.ofBits b).toBits
  | .sqrt => (Float.ofBits a).sqrt.toBits
  | .neg => a ^^^ 0x8000000000000000
  | .eq => evalF64Cmp .eq a b
  | .lt => evalF64Cmp .lt a b
  | .le => evalF64Cmp .le a b
  | .fromUInt => evalF64ConvertI64 false a

theorem F64Prim.opcode_correct (op : F64Prim) (a b ah bh : UInt64) :
    Sinter.Isa.FloatSimd.evalFpSimdCode op.opcode.code a ah b bh 0 0 0 =
      some (op.eval a b, 0) := by cases op <;> rfl

/-- Unboxed scalar ALU & comparison primitives. -/
inductive AnfPrimOp where
  | add | sub | sub64 | mul | div | mod
  | bitAnd | bitOr | bitXor | shl | lshr
  | eq | lt | le
  | mask8 | mask16 | mask32
  | fp (op : F64Prim)
  deriving DecidableEq, Repr, Inhabited

def evalAnfPrim (op : AnfPrimOp) (a b : UInt64) : UInt64 :=
  match op with
  | .add    => a + b
  | .sub64  => a - b
  | .sub    => if a < b then 0 else a - b
  | .mul    => a * b
  | .div    => if b == 0 then 0 else a / b
  | .mod    => if b == 0 then a else a % b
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
  | .fp op => op.eval a b

/-- Process calls take up to two owned tagged values. The process port
    borrows both until it returns. File operations and writes return
    zero on error and an owned nonzero word on success. -/
inductive ProcessOp where
  | write | readFile | writeFile | nanos | append | decimal | parseNat | length
  | openHandle | readHandle | writeBytes | getLine | isEof | readBinFile | writeBinFile
  | createDir | createDirAll | removeFile | metadata | symlinkMetadata | pathExists | isDir | readDir
  | closeHandle | getpid | rename | chmod | getEnv | realPath
  | foreign (slot : Nat)
  /-- Local ownership observation. The emitter uses the ordinary write
      port only on the nonexclusive branch, returning the second argument
      with its original ownership. No new launcher operation is required. -/
  | traceIfShared
  deriving DecidableEq, Repr, Inhabited

def ProcessOp.code : ProcessOp → UInt8
  | .write => 0
  | .readFile => 1
  | .writeFile => 2
  | .nanos => 3
  | .append => 4
  | .decimal => 5
  | .parseNat => 6
  | .length => 7
  -- 8 is reserved for the launcher's untagged argv pointer.
  | .openHandle => 9
  | .readHandle => 10
  | .writeBytes => 11
  | .getLine => 12
  | .isEof => 13
  | .readBinFile => 14
  | .writeBinFile => 15
  | .createDir => 16
  | .createDirAll => 17
  | .removeFile => 18
  | .metadata => 19
  | .symlinkMetadata => 20
  | .pathExists => 21
  | .isDir => 22
  | .readDir => 23
  | .closeHandle => 24
  | .getpid => 25
  | .rename => 26
  | .chmod => 27
  | .getEnv => 28
  | .realPath => 29
  | .foreign _ => 64
  | .traceIfShared => 30  -- internal only, never sent to a port

/-- Builtin selectors fit the port mask. An import uses a distinct
full-width selector and a single owned argument packet. -/
def ProcessOp.selector (op : ProcessOp) : UInt64 :=
  match op with
  | .foreign slot => (64 + slot).toUInt64
  | _ => op.code.toUInt64

theorem ProcessOp.foreign_selector (i : Nat) (h : 64 + i < 2^31) :
    (ProcessOp.foreign i).selector.toNat = 64 + i := by
  exact Nat.mod_eq_of_lt (show 64 + i < 2^64 by omega)

def ProcessOp.fallible : ProcessOp → Bool
  | .nanos | .append | .decimal | .parseNat | .length | .pathExists | .isDir | .closeHandle | .getpid
  | .getEnv | .foreign _ => false
  | _ => true

/-- Process-only object with one scanned read buffer and two raw words (fd, cursor). -/
def handleObjTag : UInt16 := 0xfff8

/-- Scalar operations with binary32 operands or a third input. The ANF
    ABI uses raw words. Only the SSA instruction uses SIMD registers. -/
inductive ScalarFp where
  | add | sub | mul | div | sqrt | eq | lt | le | promote | demote | fma32 | fma64
  deriving DecidableEq, Repr, Inhabited

def ScalarFp.arity : ScalarFp → Nat
  | .fma32 | .fma64 => 3
  | .sqrt | .promote | .demote => 1
  | _ => 2

def ScalarFp.comparison : ScalarFp → Bool
  | .eq | .lt | .le => true
  | _ => false

open Sinter.Isa.FloatSimd in
def ScalarFp.opcode : ScalarFp → FpSimdOp
  | .add => .f32AddRaw
  | .sub => .f32SubRaw
  | .mul => .f32MulRaw
  | .div => .f32DivRaw
  | .sqrt => .f32SqrtRaw
  | .eq => .f32Eq
  | .lt => .f32Lt
  | .le => .f32Le
  | .promote => .f32PromoteRaw
  | .demote => .f64DemoteRaw
  | .fma32 => .f32FmaRaw
  | .fma64 => .f64FmaRaw

/-- Runtime calls consume owned arguments, including boxed natural numbers. -/
inductive RuntimeOp where
  | promoteShared | sendLinear | recvLinear | perform
  | atomicLoadU64 | atomicStoreU64 | atomicCasU64 | atomicFetchAddU64 | atomicFetchOrU64 | atomicFenceSeqCst
  | numeric (op : NumOp)
  | natLiteral (n : Nat)
  | ref (op : RefOp)
  | process (op : ProcessOp)
  | scalarFp (op : ScalarFp)
  | objectTag
  | arrayPop
  | bytes (op : ByteOp)
  | flat (stride : Nat) (op : FlatOp)
  | literal (bytes : List UInt8)
  deriving DecidableEq, Repr, Inhabited

/-- Changing sharing can change a diagnostic, a linear transfer, or a
    foreign observer's view of an owner, even through a projected field. -/
def RuntimeOp.observesOwnership : RuntimeOp → Bool
  | .sendLinear | .promoteShared | .perform
  | .process .traceIfShared | .process (.foreign _) => true
  | _ => false

def RuntimeOp.observesIdentity : RuntimeOp → Bool
  | .ref .ptrEq => true
  | _ => false

/-- Common UTF-8 decision tree for the intrinsic proof and the frontend.
The first argument to a builder is a temporary number within the step.
Only the selected arm reads the indicated number of continuation bytes. -/
def utf8Lead {α : Type} (test : Nat → UInt64 → α → α → α) (ascii : α)
    (multi : UInt64 → Nat → α) : α :=
  test 0 128 ascii (test 1 224 (multi 31 1) (test 2 240 (multi 15 2) (multi 7 3)))

def utf8Continue {α : Type}
    (emit : Nat → AnfPrimOp → AnfAtom → AnfAtom → (AnfAtom → α) → α)
    (acc byte : AnfAtom) (k : AnfAtom → α) : α :=
  emit 0 .shl acc (.scalar 6) fun hi =>
  emit 1 .bitAnd byte (.scalar 63) fun lo =>
  emit 2 .bitOr hi lo k

/-- Right-hand side of an `ANF-Perceus` `letVal` binding. -/
inductive AnfRhs where
  | atom        (a : AnfAtom)
  | prim        (op : AnfPrimOp) (a b : AnfAtom)
  | ctorBox     (tag : UInt16) (fields : List AnfAtom)
  | reuseCtor   (reuseVar : AnfVar) (tag : UInt16) (fields : List AnfAtom)
  | projField   (obj : AnfVar) (fieldIdx : Nat)
  | directCall  (funcIdx : Nat) (args : List AnfAtom)
  /-- A constructed result without a heap shell. The declaration supplies
      its discriminant and lane convention. -/
  | returnFields (tag : UInt16) (fields : List AnfAtom)
  /-- Select the discriminant (none) or transfer one active payload lane. -/
  | readResult (source : AnfVar) (field : Option Nat) (raw : Bool)
  /-- A closed continuation carries a constructor label and payload.
      The code table is static. Interpret its label, even in the logical
      semantics, so retagging a closure can change its target. -/
  | papData (label : UInt16) (targets : List (Nat × Nat)) (arity : Nat) (captures : List AnfAtom)
  | dispatch (targets : List (Nat × Nat)) (clos : AnfAtom) (args : List AnfAtom)
  | mkPap       (funcIdx : Nat) (arity : Nat) (captured : List AnfAtom)
  | applyN      (clos : AnfAtom) (args : List AnfAtom)
  | mkArray     (elems : List AnfAtom)
  | arrayReserve (cap : AnfAtom)
  | arrayReplicate (count val : AnfAtom)
  | arraySwapCow (arr : AnfVar) (i j : AnfAtom)
  | arrayLen    (arr : AnfVar)
  /-- A resolved immediate default belongs to an inhabiting dictionary.
      With no such evidence the old partial read still faults on a miss. -/
  | arrayGet    (arr : AnfVar) (idx : AnfAtom) (fallback : Option UInt64 := none)
  | arraySetCow (arr : AnfVar) (idx val : AnfAtom)
  | arrayPushCow (arr : AnfVar) (val : AnfAtom)
  | runtimeCall (op : RuntimeOp) (args : List AnfAtom)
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
  | letVal    (dst : AnfVar) (rhs : AnfRhs) (body : AnfExp) (rep : SlotRep := .scannedPtr 0)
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

/-- A projection of the actual binders for analyses that need lookup by
    name. The flag describes the source field (a tagged value can be read
    from an unscanned field and re-tagged). -/
structure FieldLayout where
  slots : List (AnfVar × SlotRep × Bool) := []
  result : SlotRep := .scannedPtr 0
  returns : Option ResultShape := none
  deriving Repr, DecidableEq, Inhabited

namespace FieldLayout

def rep (l : FieldLayout) (x : AnfVar) : SlotRep :=
  ((l.slots.lookup x).map Prod.fst).getD (.scannedPtr 0)

def bind (l : FieldLayout) (x : AnfVar) (r : SlotRep) (read := false) : FieldLayout :=
  {l with slots := (x,r,read) :: l.slots}

def rawCount (l : FieldLayout) (x : AnfVar) := (l.rep x).rawCount

def rawCounts (l : FieldLayout) := l.slots.filterMap fun (x,r,_) =>
  if r.rawCount == 0 then none else some (x,r.rawCount)

def rawReads (l : FieldLayout) := l.slots.filterMap fun (x,_,read) =>
  if read then some x else none

def wide (l : FieldLayout) := l.slots.filterMap fun (x,r,_) =>
  if r.wide then some x else none

def scalarParams (l : FieldLayout) := l.slots.filterMap fun (x,r,read) =>
  if r == .tagged63 && !read then some x else none

def hasFloat (l : FieldLayout) :=
  l.slots.any (fun (_,r,_) => r == .f64) || l.result == .f64

def scalarResult (l : FieldLayout) := l.result == .tagged63
def wideResult (l : FieldLayout) := l.result.wide

def isEmpty (l : FieldLayout) : Bool :=
  !l.slots.any (fun (_,r,read) => r.wide || read || r.rawCount != 0) &&
    !l.wideResult && l.returns.isNone

def scalars (ps : List Nat) (result := false) : FieldLayout :=
  {slots := ps.map (·,.tagged63,false)
   result := if result then .tagged63 else .scannedPtr 0}

def words (ps : List Nat) (result := false) : FieldLayout :=
  {slots := ps.map (·,.rawWord 64,false)
   result := if result then .rawWord 64 else .scannedPtr 0}

def reads (ps : List Nat) : FieldLayout := {slots := ps.map (·,.tagged63,true)}

end FieldLayout

/-- Parameters and case/join formals are identified by their SSA name.
    A multi-result signature has a separate typed payload per arm. -/
structure AnfFunDecl where
  name        : String
  params      : List (AnfVar × BorrowMode)
  body        : AnfExp
  nextFreshId : Nat := 1000
  signature   : FieldLayout := {}
  origin      : Option WorkerOrigin := none
  deriving Repr, Inhabited

mutual
private def slotsOf : AnfExp → FieldLayout → FieldLayout
  | .letVal x r b rep, l =>
    let rest := slotsOf b l
    if rep == .scannedPtr 0 then rest else
      rest.bind x rep (match r with | .projField .. => rep.wide || rep == .tagged63 | _ => false)
  | .dup _ b, l | .drop _ b, l | .reset _ _ _ _ b, l | .dropReuse _ b, l => slotsOf b l
  | .jp _ _ a b, l | .ifScalar _ a b, l => slotsOf a (slotsOf b l)
  | .cases _ as d, l => armSlots as (match d with | some b => slotsOf b l | _ => l)
  | _, l => l
private def armSlots : List AnfAlt → FieldLayout → FieldLayout
  | [], l => l
  | .mk _ _ _ b :: as, l => slotsOf b (armSlots as l)
end

def AnfFunDecl.layout (d : AnfFunDecl) : FieldLayout := slotsOf d.body d.signature

def AnfFunDecl.paramReps (d : AnfFunDecl) := d.params.map fun p => d.signature.rep p.1

/-- Repeated lookups in a dense domain. A missing key remains distinct
    from zero. Preserve the first duplicate and keep the reference lookup
    outside the domain, even for malformed or sparse input tables. -/
private def denseRows {α : Type} (width : Nat) (rows : List (Nat × α)) :
    Array (Option α) :=
  rows.foldr (fun (k,v) a => a.setIfInBounds k (some v)) (Array.replicate width none)

-- A concrete value prevents eta expansion from rebuilding the array
-- inside each consumer's lookup loop.
structure DenseIndex (α : Type) where
  private mk ::
  entries : Array (Option α)
  fallback : List (Nat × α)

def DenseIndex.ofList {α : Type} (width : Nat) (rows : List (Nat × α)) : DenseIndex α :=
  ⟨denseRows width rows, rows⟩

@[inline] def DenseIndex.lookup {α : Type} (index : DenseIndex α) (k : Nat) : Option α :=
  match index.entries[k]? with
  | some value => value
  | none => index.fallback.lookup k

private theorem denseRows_size {α : Type} (width : Nat) (rows : List (Nat × α)) :
    (denseRows width rows).size = width := by
  induction rows with
  | nil => simp [denseRows]
  | cons p xs ih =>
    simp only [denseRows,List.foldr_cons,Array.size_setIfInBounds] at ih ⊢
    exact ih

theorem DenseIndex.lookup_ofList {α : Type} (width : Nat) (rows : List (Nat × α)) (k : Nat) :
    (ofList width rows).lookup k = rows.lookup k := by
  simp only [lookup,ofList]
  induction rows with
  | nil => by_cases h : k < width <;> simp [denseRows, Array.getElem?_replicate, h]
  | cons p rows ih =>
    rcases p with ⟨j,v⟩
    rw [show denseRows width ((j,v)::rows) =
          (denseRows width rows).setIfInBounds j (some v) from rfl,
        Array.getElem?_setIfInBounds, denseRows_size, List.lookup_cons]
    by_cases e : j = k
    · subst j; by_cases h : k < width <;> simp [h]
    · have ne : (k == j) = false := by simpa using Ne.symm e
      simpa only [e,ne,ite_false] using ih

-- During CPS erasure the continuation runs before its let is built.
-- Move the inferred representation onto the binder when closing the
-- declaration. Only parameter, join and alternative entries survive.
mutual
private def annotate (l : FieldLayout) : AnfExp → AnfExp
  | .letVal x r b rep =>
    .letVal x r (annotate l b) (if rep == .scannedPtr 0 then l.rep x else rep)
  | .jp j ps a b => .jp j ps (annotate l a) (annotate l b)
  | .ifScalar c a b => .ifScalar c (annotate l a) (annotate l b)
  | .cases x as d => .cases x (annotateArms l as) (match d with
    | some b => some (annotate l b) | none => none)
  | .dup x b => .dup x (annotate l b)
  | .drop x b => .drop x (annotate l b)
  | .reset t x n ps b => .reset t x n ps (annotate l b)
  | .dropReuse t b => .dropReuse t (annotate l b)
  | e => e
private def annotateArms (l : FieldLayout) : List AnfAlt → List AnfAlt
  | [] => []
  | .mk t sc ps b :: as => .mk t sc ps (annotate l b) :: annotateArms l as
end

def AnfFunDecl.closeSlots (d : AnfFunDecl) : AnfFunDecl :=
  let l := d.signature
  if l.slots.isEmpty then d else
    let body := annotate l d.body
    let bound := (slotsOf body {}).slots
    {d with body, signature := {l with slots := l.slots.filter fun p => (bound.lookup p.1).isNone}}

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

def PureVal.ofPayload : NatPayload → PureVal
  | .small w => .scalar w
  | .boxed ds => .ctor bigNatObjTag (ds.map PureVal.scalar)

def PureVal.nat (n : Nat) := ofPayload (NatPayload.encode n)

def PureVal.limbs? : List PureVal → Option Runtime.BigNat.Limbs
  | [] => some []
  | .scalar w :: xs => (limbs? xs).map (w :: ·)
  | _ => none

def PureVal.payload? : PureVal → Option NatPayload
  | .scalar w => some (.small w)
  | .ctor tag xs =>
    if tag == bigNatObjTag then (limbs? xs).map NatPayload.boxed else none
  | _ => none

def PureVal.nat? (v : PureVal) : Option Nat := v.payload?.map NatPayload.decode

theorem PureVal.payload_roundtrip (p : NatPayload) : (ofPayload p).payload? = some p := by
  have h (ds : Runtime.BigNat.Limbs) : limbs? (ds.map PureVal.scalar) = some ds := by
    induction ds <;> simp_all [limbs?]
  cases p <;> simp [ofPayload,payload?,h]

theorem PureVal.nat_roundtrip (n : Nat) : (nat n).nat? = some n := by
  simp [nat?,nat,payload_roundtrip,NatPayload.roundtrip]

/-- Use the same representation boundary as Nat literals. Compute before
    encoding so the carry out of a machine word is preserved. Other
    primitives retain their scalar domains and arity checks. -/
def NumOp.evalPayload (op : NumOp) (xs : List NatPayload) : Option NatPayload := do
  match op, xs with
  | .add, [a,b] => return .encode (a.decode + b.decode)
  | .sub, [a,b] => return .encode (a.decode - b.decode)
  | .mul, [a,b] => return .encode (a.decode * b.decode)
  | .eq, [a,b] => return .small (if a.decode = b.decode then 1 else 0)
  | .lt, [a,b] => return .small (if a.decode < b.decode then 1 else 0)
  | .le, [a,b] => return .small (if a.decode ≤ b.decode then 1 else 0)
  | .low, [a] => return .small a.decode.toUInt64
  | _, _ =>
    let ws ← xs.mapM fun | .small w => some w | _ => none
    return .small (← op.evalSmall ws)

private def ScalarFp.eval (fp : ScalarFp) (ws : List UInt64) : Option UInt64 := do
  guard (ws.length == fp.arity)
  let (v,_) ← Sinter.Isa.FloatSimd.evalFpSimdCode fp.opcode.code
    (ws.headD 0) 0 (ws[1]?.getD 0) 0 (ws[2]?.getD 0) 0 0
  return v

/-- Logical view of the initialized prefix of a raw literal. The physical
    payload is a concatenation of rows without constructor headers. -/
def flatRows (width : Nat) : Nat → List PureVal → List PureVal
  | 0, _ => []
  | n+1, xs => .ctor 0 (xs.take width) :: flatRows width n (xs.drop width)

/-- Like the ordinary array operations, use logical row indices and expose
    no capacity or addresses. A leaf buffer is the one-column case. -/
def FlatOp.eval (k : Nat) : FlatOp → List PureVal → Option PureVal
  | .reserve, [.scalar _] => some (.array [])
  | .literal, xs =>
    if xs.length % k = 0 then some (.array (flatRows k (xs.length / k) xs)) else none
  | .replicate, .scalar n :: xs =>
    if xs.length = k then some (.array (List.replicate n.toNat (.ctor 0 xs))) else none
  | .push, .array rows :: xs =>
    if xs.length = k then some (.array (rows ++ [.ctor 0 xs])) else none
  | .set, .array rows :: .scalar i :: xs =>
    if xs.length = k then
      some (.array (if i.toNat < rows.length then rows.set i.toNat (.ctor 0 xs) else rows))
    else none
  | .swap, [.array rows,.scalar i,.scalar j] =>
    match rows[i.toNat]?, rows[j.toNat]? with
    | some a, some b => some (.array ((rows.set i.toNat b).set j.toNat a))
    | _, _ => some (.array rows)
  | .read j d, [.array rows,.scalar i] =>
    match rows[i.toNat]? with
    | some (.ctor _ xs) => xs[j]?
    | none => d.map PureVal.scalar
    | _ => none
  | _, _ => none

def RuntimeOp.evalPure (op : RuntimeOp) (args : Option (List PureVal)) : Option PureVal := do
  let vs ← args
  match op, vs with
  | .natLiteral n, [] => some (.nat n)
  | .numeric num, xs =>
    let inputs ← xs.mapM PureVal.payload?
    return .ofPayload (← num.evalPayload inputs)
  | .scalarFp fp, xs =>
    let ws ← xs.mapM fun | .scalar x => some x | _ => none
    return .scalar (← fp.eval ws)
  | .literal bs, [] => some (.array (bs.map fun b => .scalar b.toUInt64))
  | .bytes .equal, [.array x,.array y] => some (.scalar (if PureVal.beqList x y then 1 else 0))
  | .arrayPop, [.array xs] => some (.array xs.dropLast)
  | .flat k op, xs => if 1 ≤ k ∧ k ≤ 8 then FlatOp.eval k op xs else none
  | _, _ => none

theorem RuntimeOp.numeric_arithmetic (op : NatArith) (a b : Nat) :
    (numeric op.numOp).evalPure (some [.nat a,.nat b]) = some (.nat (op.compute a b)) := by
  cases op <;> simp [evalPure,PureVal.nat,PureVal.payload_roundtrip,NatArith.numOp,
    NumOp.evalPayload,NatPayload.roundtrip,NatArith.compute]

theorem RuntimeOp.numeric_eq (a b : Nat) :
    (numeric .eq).evalPure (some [.nat a,.nat b]) =
      some (.scalar (if a = b then 1 else 0)) := by
  simp [evalPure,PureVal.nat,PureVal.payload_roundtrip,NumOp.evalPayload,
    NatPayload.roundtrip] <;> rfl

theorem RuntimeOp.numeric_lt (a b : Nat) :
    (numeric .lt).evalPure (some [.nat a,.nat b]) =
      some (.scalar (if a < b then 1 else 0)) := by
  simp [evalPure,PureVal.nat,PureVal.payload_roundtrip,NumOp.evalPayload,
    NatPayload.roundtrip] <;> rfl

theorem RuntimeOp.numeric_le (a b : Nat) :
    (numeric .le).evalPure (some [.nat a,.nat b]) =
      some (.scalar (if a ≤ b then 1 else 0)) := by
  simp [evalPure,PureVal.nat,PureVal.payload_roundtrip,NumOp.evalPayload,
    NatPayload.roundtrip] <;> rfl

theorem RuntimeOp.numeric_low (a : Nat) :
    (numeric .low).evalPure (some [.nat a]) = some (.scalar a.toUInt64) := by
  simp [evalPure,PureVal.nat,PureVal.payload_roundtrip,NumOp.evalPayload,
    NatPayload.roundtrip] <;> rfl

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
    | .runtimeCall op args => op.evalPure (evalPureAtoms env args)
    | .atom a => evalPureAtom env a
    | .prim op a b =>
      match evalPureAtom env a, evalPureAtom env b with
      | some (.scalar va), some (.scalar vb) => some (.scalar (evalAnfPrim op va vb))
      | _, _ => none
    | .returnFields tag fields | .ctorBox tag fields | .reuseCtor _ tag fields =>
      (evalPureAtoms env fields).map (.ctor tag)
    | .readResult obj idx _ =>
      match env.lookup? obj, idx with
      | some (.ctor t _), none => some (.scalar t.toUInt64)
      | some (.scalar t), none => some (.scalar t)
      | some (.ctor _ fs), some i => fs[i]?
      | _, _ => none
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
    | .papData label targets arity captured =>
      match targets[label.toNat]? with
      | some (f,n) =>
        if n == captured.length then (evalPureAtoms env captured).map (.pap f arity) else none
      | none => none
    | .mkPap fIdx arity captured =>
      (evalPureAtoms env captured).map (.pap fIdx arity)
    | .dispatch _ clos args | .applyN clos args =>
      match evalPureAtom env clos, evalPureAtoms env args with
      | some fnVal, some argVals => evalPureApply fuel' decls fnVal argVals
      | _, _ => none
    | .mkArray elems =>
      (evalPureAtoms env elems).map .array
    | .arrayReserve cap => do
      let .scalar _ ← evalPureAtom env cap | none
      return .array []
    | .arrayReplicate count val => do
      let .scalar n ← evalPureAtom env count | none
      return .array (List.replicate n.toNat (← evalPureAtom env val))
    | .arraySwapCow arr i j => do
      let .array es ← env.lookup? arr | none
      let .scalar x ← evalPureAtom env i | none
      let .scalar y ← evalPureAtom env j | none
      match es[x.toNat]?, es[y.toNat]? with
      | some a, some b => return .array ((es.set x.toNat b).set y.toNat a)
      | _, _ => return .array es
    | .arrayLen arr =>
      match env.lookup? arr with
      | some (.array es) => some (.scalar es.length.toUInt64)
      | _ => none
    | .arrayGet arr idx fallback =>
      match env.lookup? arr, evalPureAtom env idx with
      | some (.array es), some (.scalar i) =>
        es[i.toNat]? <|> fallback.map PureVal.scalar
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
    | .letVal dst rhs body _ =>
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

private def annotateJp (l : FieldLayout) (j : PureJp) : PureJp :=
  {j with jpBody := annotate l j.jpBody}

private theorem annotatedMatch (l : FieldLayout) (v : PureVal) (as : List AnfAlt) :
    findMatchingPureAlt v (annotateArms l as) =
    (findMatchingPureAlt v as).map (fun (ps,vs,b) => (ps,vs,annotate l b)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | mk t sc ps b =>
      cases v <;> cases sc <;> simp only [findMatchingPureAlt,annotateArms] <;>
        first | exact ih | split <;> first | rfl | exact ih

private theorem annotatedFind (l : FieldLayout) (i : Nat) (js : List PureJp) :
    (js.map (annotateJp l)).find? (fun j => j.jpId == i) =
    (js.find? (fun j => j.jpId == i)).map (annotateJp l) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,List.find?_cons]
    by_cases h : (j.jpId == i) = true
    · simp [annotateJp,h]
    · simp [annotateJp,h] at ih ⊢
      exact ih

private theorem annotatedEval (l : FieldLayout) (ds : List AnfFunDecl)
    (n : Nat) (env : PureEnv) (js : List PureJp) (e : AnfExp) :
    evalPureExp n ds env (js.map (annotateJp l)) (annotate l e) =
    evalPureExp n ds env js e := by
  induction n generalizing env js e with
  | zero => rfl
  | succ n ih =>
    cases e <;> simp only [annotate,evalPureExp,ih,annotatedMatch,annotatedFind] <;> try rfl
    case jp j ps u b => exact ih env (⟨j,ps,env,u⟩::js) b
    case jmp i args =>
      cases js.find? (fun j => j.jpId == i) <;> cases evalPureAtoms env args <;>
        simp [annotateJp,ih]
    case ifScalar c a b =>
      cases evalPureAtom env c with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i z
        by_cases h : (z != 0) = true <;> simp [h,ih]
    case cases x as d =>
      cases d <;> simp only [annotate,annotatedMatch] <;>
        cases env.lookup? x <;> try rfl
      all_goals
        rename_i v
        cases h : findMatchingPureAlt v as with
        | none => simp [h,ih]
        | some p =>
          rcases p with ⟨ps,vs,b⟩
          simp [h,ih]

private theorem closeParams (d : AnfFunDecl) : d.closeSlots.params = d.params := by
  simp only [AnfFunDecl.closeSlots]
  split <;> rfl

private theorem closeBody (ds : List AnfFunDecl) (n : Nat) (env : PureEnv) (d : AnfFunDecl) :
    evalPureExp n ds env [] d.closeSlots.body = evalPureExp n ds env [] d.body := by
  simp only [AnfFunDecl.closeSlots]
  split
  · rfl
  · exact annotatedEval d.signature ds n env [] d.body

private theorem closedTable (ds : List AnfFunDecl) (n : Nat) :
    evalPureExp n (ds.map AnfFunDecl.closeSlots) = evalPureExp n ds ∧
    evalPureRhs n (ds.map AnfFunDecl.closeSlots) = evalPureRhs n ds ∧
    evalPureApply n (ds.map AnfFunDecl.closeSlots) = evalPureApply n ds := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨exp,rhs,app⟩ := ih
    refine ⟨?_,?_,?_⟩
    · funext env js e
      cases e <;> simp only [evalPureExp, exp, rhs, List.getElem?_map] <;> try rfl
      rename_i i as
      cases ds[i]? <;> cases evalPureAtoms env as <;> simp [closeParams,closeBody]
    · funext env r
      cases r <;> simp only [evalPureRhs, exp, app, List.getElem?_map] <;> try rfl
      rename_i i as
      cases ds[i]? <;> cases evalPureAtoms env as <;> simp [closeParams,closeBody]
    · funext v vs
      cases v <;> simp only [evalPureApply, exp, app, List.getElem?_map] <;> try rfl
      rename_i i ar xs
      cases ds[i]? <;> simp [closeParams,closeBody]

/-- Moving inferred representations to let binders preserves pure evaluation
at the same fuel, including captured join continuations and PAP calls. -/
theorem evalPureModule_closeSlots (n : Nat) (m : AnfModule) (xs : List PureVal) :
    evalPureModule n {m with funcs := m.funcs.map AnfFunDecl.closeSlots} xs =
    evalPureModule n m xs := by
  simp only [evalPureModule,List.getElem?_map,(closedTable m.funcs n).1]
  cases m.funcs[m.entryFunc]? <;> simp [closeParams,closeBody]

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

/-- The regular allocator uses shift 4 + floor(log₂ n) for n positive
    payload words. A compact heap can only round this stride up. Both
    count bytes together encode at most 510 payload words. -/
def sameSlabClass (m n : Nat) : Bool :=
  m > 0 && n > 0 && m ≤ 510 && n ≤ 510 && m.log2 == n.log2

theorem sameSlabClass_fits {m n : Nat} (h : sameSlabClass m n) :
    8 * (n + 1) ≤ 2 ^ (m.log2 + 4) := by
  simp only [sameSlabClass, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.2, show n.log2 + 4 = n.log2 + 1 + 3 by omega, Nat.pow_add]
  have := Nat.lt_log2_self (n := n)
  omega

/-- Retain exact logical tickets in the abstract machine, including
    zero-width constructors. Only positive slabs generate new credits. -/
def reuseFits (m n : Nat) : Bool := m == n || sameSlabClass m n

@[simp] theorem reuseFits_self (n : Nat) : reuseFits n n = true := by simp [reuseFits]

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

def limbs? : List RcVal → Option Runtime.BigNat.Limbs
  | [] => some []
  | .scalar w :: xs => (limbs? xs).map (w :: ·)
  | _ => none

def payload? (h : RcHeap) : RcVal → Option NatPayload
  | .scalar w => some (.small w)
  | .ptr a =>
    match h.getCell a with
    | .live _ (.ctor tag xs) =>
      if tag == bigNatObjTag then (limbs? xs).map NatPayload.boxed else none
    | _ => none

def storePayload (h : RcHeap) : NatPayload → RcVal × RcHeap
  | .small w => (.scalar w,h)
  | .boxed ds =>
    let (a,g) := h.allocFresh (.ctor bigNatObjTag (ds.map RcVal.scalar))
    (.ptr a,g)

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
    - When `tok = .hole a k` and `reuseFits k fields.length`: writes `.live 1 (.ctor tag fields)` IN PLACE
      at `a` (`0` increment to `freshAllocs`, `+1` to `reuseHits`!)!
    - When `tok = .none` (or mismatched size class, freeing the hole): allocates fresh `.live 1`. -/
def reuseOrAllocCtor (h : RcHeap) (tok : ReuseTok) (tag : UInt16) (fields : List RcVal) :
    Except RcFault (HeapAddr × RcHeap) :=
  match tok with
  | .none => .ok (h.allocFresh (.ctor tag fields))
  | .hole a k =>
    match h.getCell a with
    | .reuseHole hk =>
      if hk == k && reuseFits k fields.length then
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
      -- Arrays and partial applications have no constructor tag.
      -- A failed tag test can still reach a default arm.
      | .live rc _ => if rc == 0 then .error (.zeroRefCount a)
                      else findMatchingRcAlt h sv rest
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

/-- Interpret the same cell program expanded into ordered loads, stores
    and allocator calls by LowerM. Empty fields represent a taken slot. -/
def RcHeap.refSteps (fuel addr rc : Nat) (old new : RcVal) :
    List RefOp.Step → RcHeap → Except RcFault RcHeap
  | [], h => .ok h
  | .retain :: ss, h => do refSteps fuel addr rc old new ss (← h.dupVal old)
  | .release :: ss, h => do refSteps fuel addr rc old new ss (← h.dropVal fuel old)
  | .store :: ss, h => refSteps fuel addr rc old new ss
      (h.setCell addr (.live rc (.ctor refObjTag [new])))
  | .clear :: ss, h => refSteps fuel addr rc old new ss
      (h.setCell addr (.live rc (.ctor refObjTag [])))

def RcHeap.evalRef (h : RcHeap) (fuel : Nat) (op : RefOp) (args : List RcVal) :
    Except RcFault (RcVal × RcHeap) := do
  if let (.new,[v]) := (op,args) then
    let (a,next) := h.allocFresh (.ctor refObjTag [v])
    return (.ptr a,next)
  if let (.ptrEq,[.ptr a,.ptr b]) := (op,args) then
    return (.scalar (if a == b then 1 else 0), ← h.dropVals fuel args)
  let .ptr addr :: rest := args | throw .typeMismatch
  let .live rc (.ctor tag fields) := h.getCell addr | throw (.useAfterFree addr)
  if rc == 0 then throw (.zeroRefCount addr)
  if tag != refObjTag then throw .typeMismatch
  let unit := RcVal.scalar 0
  let (old,new,out) ← match op, fields, rest with
    | .get, [v], [] | .take, [v], [] => pure (v,unit,v)
    | .put, [], [v] => pure (unit,v,unit)
    | .swap, [v], [w] => pure (v,w,v)
    | .set, [v], [w] => pure (v,w,unit)
    | _, _, _ => throw .typeMismatch
  let after ← RcHeap.refSteps fuel addr rc old new op.steps h
  return (out, ← after.dropVal fuel (.ptr addr))

/-- Arbitrary payloads, including objects owning further children. -/
theorem ref_get_steps (h : RcHeap) (fuel addr rc : Nat) (v : RcVal) :
    RcHeap.refSteps fuel addr rc v (.scalar 0) (RefOp.steps .get) h = h.dupVal v := by
  simp only [RefOp.steps, RcHeap.refSteps]
  cases h.dupVal v <;> rfl

theorem ref_set_steps (h : RcHeap) (fuel addr rc : Nat) (old new : RcVal) :
    RcHeap.refSteps fuel addr rc old new (RefOp.steps .set) h =
      (h.dropVal fuel old).map (fun next =>
        next.setCell addr (.live rc (.ctor refObjTag [new]))) := by
  simp only [RefOp.steps, RcHeap.refSteps]
  cases h.dropVal fuel old <;> rfl

/-- #tooth. Retaining before releasing the final cell preserves the
    child. Missing or repeating the old drop changes the actual RC heap. -/
theorem tooth_ref_heap :
    let leaf := HeapCell.live 1 (.ctor 4 [])
    let h : RcHeap := { cells := #[leaf,.live 1 (.ctor refObjTag [.ptr 0])] }
    let replaced := HeapCell.live 1 (.ctor refObjTag [.scalar 9])
    let step := RcHeap.refSteps 8 1 1 (.ptr 0) (.scalar 9)
    h.evalRef 8 .get [.ptr 1] = .ok (.ptr 0, {cells := #[leaf,.free], freeCount := 1}) ∧
    step (RefOp.steps .set) h = .ok {cells := #[.free,replaced],freeCount := 1} ∧
    step [.release,.release,.store] h = .error (.useAfterFree 0) ∧
    step [.store] h ≠ .ok {cells := #[.free,replaced],freeCount := 1} ∧
    h.evalRef 8 .put [.ptr 1,.scalar 0] = .error .typeMismatch :=
  ⟨rfl,rfl,rfl,(by intro h; cases h),rfl⟩

/-- Flat updates transfer just the old array. All fields, including the
    indices, are read before the transfer, so even aliases remain valid. -/
def FlatOp.ownedArgs (op : FlatOp) (as : List AnfAtom) :=
  as.take (if op.consumes then 1 else 0)

/-- A logical row either shares an old value or groups borrowed columns.
    Only the reference interpreter materializes these row constructors.
    The native slab stores their words inline. -/
inductive RcRow where
  | keep (v : RcVal)
  | pack (vs : List RcVal)

inductive RcFlat where
  | field (v : RcVal)
  | array (rows : List RcRow)

def RcRow.group (k : Nat) : Nat → List RcVal → List RcRow
  | 0, _ => []
  | n+1, xs => .pack (xs.take k) :: group k n (xs.drop k)

def RcHeap.flatPlan (h : RcHeap) (k : Nat) : FlatOp → List RcVal → Option RcFlat
  | .reserve, [.scalar _] => some (.array [])
  | .literal, xs =>
    if xs.length % k = 0 then some (.array (RcRow.group k (xs.length / k) xs)) else none
  | .replicate, .scalar n :: xs =>
    if xs.length = k then some (.array (List.replicate n.toNat (.pack xs))) else none
  | .push, .ptr a :: xs => do
    let .live _ (.array rows) := h.getCell a | none
    if xs.length = k then some (.array (rows.map RcRow.keep ++ [.pack xs])) else none
  | .set, .ptr a :: .scalar i :: xs => do
    let .live _ (.array rows) := h.getCell a | none
    if xs.length = k then some (.array ((rows.map RcRow.keep).set i.toNat (.pack xs))) else none
  | .swap, [.ptr a,.scalar i,.scalar j] => do
    let .live _ (.array rows) := h.getCell a | none
    let swapped := match rows[i.toNat]?, rows[j.toNat]? with
      | some x, some y => (rows.set i.toNat y).set j.toNat x
      | _, _ => rows
    some (.array (swapped.map RcRow.keep))
  | .read j d, [.ptr a,.scalar i] => do
    let .live _ (.array rows) := h.getCell a | none
    match rows[i.toNat]? with
    | some (.ptr p) =>
      let .live _ (.ctor _ xs) := h.getCell p | none
      return .field (← xs[j]?)
    | none => return .field (.scalar (← d))
    | _ => none
  | _, _ => none

def RcHeap.retainRow (h : RcHeap) : RcRow → Except RcFault (RcVal × RcHeap)
  | .keep v => do return (v,← h.dupVal v)
  | .pack vs => do
    let (a,g) := (← h.dupVals vs).allocFresh (.ctor 0 vs)
    return (.ptr a,g)

def RcHeap.retainRows (h : RcHeap) : List RcRow → Except RcFault (List RcVal × RcHeap)
  | [] => .ok ([],h)
  | r :: rs => do
    let (xs,g) ← h.retainRows rs
    let (x,j) ← g.retainRow r
    return (x :: xs,j)

def RcHeap.retainFlat (h : RcHeap) : RcFlat → Except RcFault (RcVal × RcHeap)
  | .field v => do return (v,← h.dupVal v)
  | .array rows => do
    let (vs,g) ← h.retainRows rows
    let (a,j) := g.allocFresh (.array vs)
    return (.ptr a,j)

/-- Both array layouts borrow the capacity and own only the initialized
    prefix. Reserving space starts with one live shell and no children. -/
def RcHeap.reserveArray (h : RcHeap) (env : RcEnv) (cap : AnfAtom) :
    Except RcFault (RcVal × RcHeap × RcEnv) := do
  let .scalar _ ← env.peekAtom cap | throw .typeMismatch
  let (a,g) := h.allocFresh (.array [])
  return (.ptr a,g,env)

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
    | .runtimeCall (.literal bs) [] =>
      let (a,g) := h.allocFresh (.array (bs.map fun b => .scalar b.toUInt64))
      .ok (.ptr a,g,env)
    | .runtimeCall (.natLiteral n) [] =>
      let (v,g) := h.storePayload (.encode n)
      .ok (v,g,env)
    | .runtimeCall (.flat k op) args =>
      if 1 ≤ k ∧ k ≤ 8 then do
        let vs ← args.mapM env.peekAtom
        let some plan := h.flatPlan k op vs | throw .typeMismatch
        let (old,rest) ← env.consumeAtoms (op.ownedArgs args)
        let (out,g) ← h.retainFlat plan
        let after ← g.dropVals fuel' old
        return (out,after,rest)
      else .error .typeMismatch
    | .runtimeCall (.ref op) args => do
      let (vs,rest) ← env.consumeAtoms args
      let (out,after) ← h.evalRef fuel' op vs
      return (out,after,rest)
    | .runtimeCall .arrayPop [x] => do
      let (.ptr a,rest) ← env.consumeAtom x | throw .typeMismatch
      let .live rc (.array xs) := h.getCell a | throw .typeMismatch
      if rc == 0 then throw (.zeroRefCount a)
      let some last := xs.getLast? | return (.ptr a,h,rest)
      if rc == 1 then
        let h' ← h.dropVal fuel' last
        return (.ptr a,h'.setCell a (.live 1 (.array xs.dropLast)),rest)
      let h' ← (h.setCell a (.live (rc-1) (.array xs))).dupVals xs.dropLast
      let (p,h'') := h'.allocFresh (.array xs.dropLast)
      return (.ptr p,h'',rest)
    | .runtimeCall kind args => do
      let .numeric op := kind | .error .typeMismatch
      let (vs,env') ← env.consumeAtoms args
      let some xs := vs.mapM h.payload? | .error .typeMismatch
      let some r := op.evalPayload xs | .error .typeMismatch
      -- Read both operands before releasing either one. They may alias.
      let after ← h.dropVals fuel' vs
      let (v,g) := after.storePayload r
      .ok (v,g,env')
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
    | .returnFields tag fields => do
      let (vs, rest) ← env.consumeAtoms fields
      -- A logical cell gives the reference interpreter a stable identity
      -- for a snapshot across nested calls. It has no allocator event.
      .ok (.ptr h.cells.size, { h with cells := h.cells.push (.live 1 (.ctor tag vs)) }, rest)
    | .readResult obj idx _ => do
      match env.peekVar? obj, idx with
      | some (.scalar t), none => return (.scalar t, h, env)
      | some (.ptr a), _ =>
        let .live 1 (.ctor tag vs) := h.getCell a | throw .typeMismatch
        let some v := (match idx with
          | none => some (RcVal.scalar tag.toUInt64)
          | some i => vs[i]?) | throw .typeMismatch
        let after := if idx == some (vs.length - 1) then h.setCell a .free else h
        return (v, after, env)
      | _, _ => throw .typeMismatch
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
    | .papData label targets arity captured => do
      let some (f,n) := targets[label.toNat]? | throw .typeMismatch
      if n != captured.length then throw .typeMismatch
      let (cvals, env') ← env.consumeAtoms captured
      let (addr, h') := h.allocFresh (.pap f arity cvals)
      return (.ptr addr, h', env')
    | .mkPap fIdx arity captured => do
      let (cvals, env') ← env.consumeAtoms captured
      let (addr, h') := h.allocFresh (.pap fIdx arity cvals)
      .ok (.ptr addr, h', env')
    | .dispatch _ clos args | .applyN clos args => do
      let (fnVal, env1) ← env.consumeAtom clos
      let (argVals, env2) ← env1.consumeAtoms args
      let (res, h') ← evalRcApply fuel' decls h fnVal argVals
      .ok (res, h', env2)
    | .mkArray elems => do
      let (evals, env') ← env.consumeAtoms elems
      let (addr, h') := h.allocFresh (.array evals)
      .ok (.ptr addr, h', env')
    | .arrayReserve cap => h.reserveArray env cap
    | .arrayReplicate count val => do
      let .scalar n ← env.peekAtom count | throw .typeMismatch
      let (v,env') ← env.consumeAtom val
      let h' ← if n == 0 then h.dropVal fuel' v else h.dupVals (List.replicate (n.toNat - 1) v)
      let (a,h'') := h'.allocFresh (.array (List.replicate n.toNat v))
      return (.ptr a,h'',env')
    | .arraySwapCow arr i j => do
      let .scalar x ← env.peekAtom i | throw .typeMismatch
      let .scalar y ← env.peekAtom j | throw .typeMismatch
      let (.ptr a,env') ← env.consumeOwned arr | throw .typeMismatch
      let .live rc (.array es) := h.getCell a | throw .typeMismatch
      if rc == 0 then throw (.zeroRefCount a)
      let some vx := es[x.toNat]? | return (.ptr a,h,env')
      let some vy := es[y.toNat]? | return (.ptr a,h,env')
      let swapped := (es.set x.toNat vy).set y.toNat vx
      if rc == 1 then
        return (.ptr a, { h.setCell a (.live 1 (.array swapped)) with reuseHits := h.reuseHits + 1 }, env')
      let h' ← (h.setCell a (.live (rc - 1) (.array es))).dupVals es
      let (a',h'') := h'.allocFresh (.array swapped)
      return (.ptr a',h'',env')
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
    | .arrayGet arr idx fallback => do
      let iv ← env.peekAtom idx
      match env.peekVar? arr, iv with
      | some (.ptr a), .scalar i =>
        match h.getCell a with
        | .live rc (.array es) =>
          if rc == 0 then .error (.zeroRefCount a)
          else match es[i.toNat]? <|> fallback.map RcVal.scalar with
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
    | .letVal dst (.projField obj idx) body _ => do
      let (v, h', env') ← evalRcRhs fuel' decls h env (.projField obj idx)
      evalRcExp fuel' decls h' { env' with borrowed := (dst, v) :: env'.borrowed } jps body
    | .letVal dst (.arrayGet arr idx fallback) body _ => do
      let (v, h', env') ← evalRcRhs fuel' decls h env (.arrayGet arr idx fallback)
      evalRcExp fuel' decls h' { env' with borrowed := (dst, v) :: env'.borrowed } jps body
    | .letVal dst rhs body _ => do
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

abbrev DeclLookup := Nat → Option AnfFunDecl

def indexDecls (table : Array AnfFunDecl) : DeclLookup := fun i => table[i]?

theorem indexDecls_eq (ds : List AnfFunDecl) : indexDecls ds.toArray = fun i => ds[i]? := by
  funext i
  simp [indexDecls]

def callArgsUsing (decls : DeclLookup) (x : AnfVar) (fIdx : Nat) (args : List AnfAtom) : Nat :=
  match decls fIdx with
  | none => atomsConsumeList x args
  | some decl =>
    (decl.params.zip args).foldl (fun acc ((_, bm), a) =>
      match bm with
      | .owned    => acc + atomConsumesVar x a
      | .borrowed => acc) 0

def rhsUsesWith (decls : DeclLookup) (x : AnfVar) : AnfRhs → Nat
  | .atom a              => atomConsumesVar x a
  | .prim _ _ _          => 0 -- scalar peek
  | .readResult .. => 0
  | .returnFields _ fs | .papData _ _ _ fs | .ctorBox _ fs => atomsConsumeList x fs
  | .reuseCtor _ _ fs    => atomsConsumeList x fs
  | .projField _ _       => 0 -- borrow projection
  | .directCall fIdx as  => callArgsUsing decls x fIdx as
  | .mkPap _ _ cap       => atomsConsumeList x cap
  | .dispatch _ fn as | .applyN fn as => atomConsumesVar x fn + atomsConsumeList x as
  | .runtimeCall .objectTag _ => 0
  | .runtimeCall (.flat _ op) es => if op.consumes then atomsConsumeList x (es.take 1) else 0
  | .runtimeCall (.bytes op) es => if op.consumes then atomsConsumeList x (es.take 1) else 0
  | .mkArray es | .runtimeCall _ es => atomsConsumeList x es
  | .arrayReserve _      => 0
  | .arrayReplicate _ v  => atomConsumesVar x v
  | .arraySwapCow a _ _  => if x == a then 1 else 0
  | .arrayLen _          => 0
  | .arrayGet ..         => 0
  | .arraySetCow arr _ v => (if x == arr then 1 else 0) + atomConsumesVar x v
  | .arrayPushCow arr v  => (if x == arr then 1 else 0) + atomConsumesVar x v

def callArgsConsumeVar (ds : List AnfFunDecl) := callArgsUsing (fun i => ds[i]?)
def rhsOwnedUses (ds : List AnfFunDecl) := rhsUsesWith (fun i => ds[i]?)

def atomTouchesVar (x : AnfVar) : AnfAtom → Bool
  | .var y    => x == y
  | .scalar _ => false

def rhsTouchesVar (x : AnfVar) : AnfRhs → Bool
  | .atom a               => atomTouchesVar x a
  | .prim _ a b           => atomTouchesVar x a || atomTouchesVar x b
  | .readResult src .. => x == src
  | .returnFields _ fs | .papData _ _ _ fs | .ctorBox _ fs => fs.any (atomTouchesVar x)
  | .reuseCtor r _ fs     => x == r || fs.any (atomTouchesVar x)
  | .projField obj _      => x == obj
  | .directCall _ as      => as.any (atomTouchesVar x)
  | .mkPap _ _ cap        => cap.any (atomTouchesVar x)
  | .dispatch _ fn as | .applyN fn as => atomTouchesVar x fn || as.any (atomTouchesVar x)
  | .mkArray es | .runtimeCall _ es => es.any (atomTouchesVar x)
  | .arrayReserve c       => atomTouchesVar x c
  | .arrayReplicate n v   => atomTouchesVar x n || atomTouchesVar x v
  | .arraySwapCow a i j   => x == a || atomTouchesVar x i || atomTouchesVar x j
  | .arrayLen arr         => x == arr
  | .arrayGet arr idx _   => x == arr || atomTouchesVar x idx
  | .arraySetCow arr i v  => x == arr || atomTouchesVar x i || atomTouchesVar x v
  | .arrayPushCow arr v   => x == arr || atomTouchesVar x v

mutual
/-- Structural free-variable occurrence test (`true` if `x` is referenced anywhere in `e`). -/
def expMentionsVar (x : AnfVar) : AnfExp → Bool
  | .ret a => atomTouchesVar x a
  | .letVal dst rhs body _ =>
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

mutual
/-- A lexical jump includes one inside a nested join, unless the nested
    declaration binds the target itself. Ignore value arguments here. -/
def jumpsTo (j : Nat) : AnfExp → Bool
  | .jmp k _ => k == j
  | .letVal _ _ b _ | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => jumpsTo j b
  | .cases _ as d => armsJumpTo j as || (match d with | some b => jumpsTo j b | none => false)
  | .ifScalar _ t f => jumpsTo j t || jumpsTo j f
  | .jp k _ jb b => k != j && (jumpsTo j jb || jumpsTo j b)
  | .ret _ | .tailCall .. => false

def armsJumpTo (j : Nat) : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: as => jumpsTo j b || armsJumpTo j as
end

mutual
/-- A reuse token can wait for a join only if every returning path
    enters it. Nested loop edges may stay inside the region, but no
    return, tail call or jump to an unrelated outer target may escape. -/
private def routesTo (targets : List Nat) : AnfExp → Bool
  | .jmp j _ => targets.contains j
  | .letVal _ _ b _ => routesTo targets b
  | .ifScalar _ t f => routesTo targets t && routesTo targets f
  | .cases _ as d => armsRouteTo targets as && (match d with
      | some b => routesTo targets b | none => true)
  | .jp j _ u b => routesTo (j :: targets) u && routesTo (j :: targets) b
  | _ => false

private def armsRouteTo (targets : List Nat) : List AnfAlt → Bool
  | [] => true
  | .mk _ _ _ b :: as => routesTo targets b && armsRouteTo targets as
end

/-- A single-entry continuation may spend a captured credit exactly
    once. For a recursive target, restrict reuse to its initial path. -/
def reuseInJoin (j : Nat) (u b : AnfExp) : Bool :=
  !jumpsTo j u && routesTo [j] b

mutual
/-- Match-to-Constructor **`reset`/`reuse` Rewriter**:
    Searches `e` for the first `letVal dst (.ctorBox tag fields) rest` in the credited slab class
    and replaces it with `letVal dst (.reuseCtor reuseTokVar tag fields) rest`!
    Across branches (`ifScalar` and nested matches), rewrites branches that spend the credit and inserts
    `dropReuse reuseTokVar` on the remaining branches, returning `(e', didRewrite)`. -/
def tryInsertReuse (reuseTokVar : AnfVar) (nfields : Nat) : AnfExp → AnfExp × Bool
  | .letVal dst (.ctorBox tag fields) rest rep =>
    if sameSlabClass nfields fields.length then
      (.letVal dst (.reuseCtor reuseTokVar tag fields) rest rep, true)
    else
      let (rest', hit) := tryInsertReuse reuseTokVar nfields rest
      (.letVal dst (.ctorBox tag fields) rest' rep, hit)
  | .letVal dst rhs rest rep =>
    let (rest', hit) := tryInsertReuse reuseTokVar nfields rest
    (.letVal dst rhs rest' rep, hit)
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
  | .cases x alts fallback =>
    let (alts', hit) := reuseAlts reuseTokVar nfields alts
    let (fallback', other) := match fallback with
      | none => (none, false)
      | some b =>
        let (b', used) := tryInsertReuse reuseTokVar nfields b
        (some (if used then b' else .dropReuse reuseTokVar b), used)
    if hit || other then (.cases x alts' fallback', true)
    else (.cases x alts fallback, false)
  | .jp j ps u b =>
    if reuseInJoin j u b then
      let (u',hit) := tryInsertReuse reuseTokVar nfields u
      (.jp j ps u' b,hit)
    else
      let (b',hit) := tryInsertReuse reuseTokVar nfields b
      (.jp j ps u b',hit)
  | other => (other, false)

/-- Every outgoing arm must consume the token exactly once. The caller
    discards these edits when none of the arms can reuse the shell. -/
def reuseAlts (tok width : Nat) : List AnfAlt → List AnfAlt × Bool
  | [] => ([], false)
  | .mk tag sc vs b :: rest =>
    let (b', used) := tryInsertReuse tok width b
    let (rs, hit) := reuseAlts tok width rest
    (.mk tag sc vs (if used then b' else .dropReuse tok b) :: rs, used || hit)
end

/-- #tooth. The matching branch owns a reuse token. The other branch
    must release it. A mismatch in shell width leaves both arms alone. -/
theorem tooth_nested_reuse :
    let ret := AnfExp.ret (.var 1)
    let box := AnfExp.letVal 1 (.ctorBox 0 [.scalar 0]) ret
    let arm := fun b => AnfExp.cases 2 [.mk 0 true [] b] (some ret)
    tryInsertReuse 3 1 (arm box) =
      (.cases 2 [.mk 0 true [] (.letVal 1 (.reuseCtor 3 0 [.scalar 0]) ret)]
        (some (.dropReuse 3 ret)), true) ∧
    tryInsertReuse 3 2 (arm box) = (arm box, false) := by
  exact ⟨rfl,rfl⟩

/-- #tooth. A diamond and an intervening loop both reach a unique
    exit. An early return or a reentrant exit cannot capture the token. -/
theorem tooth_join_credit :
    let exit := AnfExp.jmp 7 []
    let choose := fun b => AnfExp.ifScalar (.var 1) exit b
    let box := fun r => AnfExp.letVal 2 r (.ret (.var 2))
    let alloc := box (.ctorBox 0 [.var 1])
    let reused := box (.reuseCtor 5 0 [.var 1])
    let loop := AnfExp.jp 8 [] (choose (.jmp 8 [])) (.jmp 8 [])
    tryInsertReuse 5 1 (.jp 7 [] alloc (choose exit)) =
      (.jp 7 [] reused (choose exit), true) ∧
    tryInsertReuse 5 1 (.jp 7 [] alloc loop) = (.jp 7 [] reused loop, true) ∧
    (tryInsertReuse 5 1 (.jp 7 [] alloc (choose (.ret (.var 1))))).2 = false ∧
    (tryInsertReuse 5 1 (.jp 7 [] (choose alloc) exit)).2 = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def atomVarOpt : AnfAtom → Option AnfVar
  | .var x    => some x
  | .scalar _ => none

/-- Erasure allocates names across the entire module. Keep a dense window at
the first binding and index distant names separately. In particular, neither
a large first ID nor a gap around a nested worker is an allocation size. -/
structure VarCells (α : Type) where
  base : Nat := 0
  cells : Array α := #[]
  far : Std.TreeMap Nat α := {}

namespace VarCells
variable {α : Type}

@[inline] def get (t : VarCells α) (x : Nat) (fallback : α) : α :=
  if x >= t.base && x - t.base < t.cells.size then t.cells[x-t.base]?.getD fallback
  else if t.far.isEmpty then fallback else t.far[x]?.getD fallback

def extend (fill : α) : Nat → Array α → Array α
  | 0, a => a
  | n+1, a => extend fill n (a.push fill)

def put (t : VarCells α) (x : Nat) (value fallback : α) : VarCells α :=
  let base := if t.cells.isEmpty then x - x % 16 else t.base
  let i := x - base
  if x < base || i >= 4096 then { t with far := t.far.insert x value }
  else if i < t.cells.size then { t with cells := t.cells.set! i value }
  else { t with base, cells := (extend fallback (i - t.cells.size) t.cells).push value }
end VarCells

/-- Word-indexed variable sets shared by liveness, scalar facts and layout. -/
structure VarBits where
  /-- Keep the first few flags directly reducible for symbolic ANF witnesses. -/
  low : Array Bool := #[]
  words : VarCells UInt64 := {}

namespace VarBits

@[inline] def contains (s : VarBits) (x : AnfVar) : Bool :=
  if x < 16 then s.low[x]?.getD false else
  (s.words.get (x / 64) 0 &&& (1 <<< (x % 64).toUInt64)) != 0

def bind (s : VarBits) (x : AnfVar) (yes : Bool) : VarBits :=
  if x < 16 then
    if s.low[x]?.getD false == yes then s else
    let a := if s.low.isEmpty then Array.replicate 16 false else s.low
    { s with low := a.set! x yes }
  else
  let i := x / 64
  let old := s.words.get i 0
  let bit := (1 : UInt64) <<< (x % 64).toUInt64
  let w := if yes then old ||| bit else old &&& (~~~bit)
  if w == old then s else {s with words := s.words.put i w 0}

def insert (s : VarBits) (x : AnfVar) := s.bind x true
def erase (s : VarBits) (x : AnfVar) := s.bind x false
def add (s : VarBits) (xs : List AnfVar) := xs.foldl insert s
def remove (s : VarBits) (xs : List AnfVar) := xs.foldl erase s
def ofList (xs : List AnfVar) := add {} xs
def isEmpty (s : VarBits) := s.low.isEmpty && s.words.cells.isEmpty && s.words.far.isEmpty

def combine (a : VarBits) (i : Nat) (w : UInt64) : VarBits :=
  let old := a.words.get i 0
  let new := old ||| w
  if old == new then a else {a with words := a.words.put i new 0}

def mergeWords (b : VarCells UInt64) : Nat → VarBits → VarBits
  | 0, a => a
  | n+1, a => mergeWords b n (a.combine (b.base + n) b.cells[n]!)

def mergeLow (b : Array Bool) : Nat → Array Bool → Array Bool
  | 0, a => a
  | n+1, a => mergeLow b n (if b[n]?.getD false then a.set! n true else a)

def union (a b : VarBits) : VarBits :=
  if a.isEmpty then b else
  let a := if b.low.isEmpty then a else if a.low.isEmpty then {a with low := b.low}
    else {a with low := mergeLow b.low b.low.size a.low}
  let r := mergeWords b.words b.words.cells.size a
  if b.words.far.isEmpty then r else
  b.words.far.toList.foldl (fun s (i,w) => s.combine i w) r
end VarBits

/-- Children in lexical order. Only let bodies, join bodies and arms need
a lookup during elaboration. Kill binders *after* recording child facts. -/
structure LiveInfo where
  free : VarBits := {}
  children : List LiveInfo := []
  deriving Inhabited

namespace LiveInfo
def first (a : LiveInfo) := a.children.head?.getD {}
def rest (a : LiveInfo) : LiveInfo := {children := a.children.drop 1}
def second (a : LiveInfo) := a.rest.first

def atom (s : VarBits) : AnfAtom → VarBits
  | .var v => s.insert v
  | _ => s

def rhsVars (s : VarBits) : AnfRhs → VarBits
  | .atom a | .arrayReserve a => atom s a
  | .prim _ a b | .arrayReplicate a b => atom (atom s a) b
  | .readResult x .. | .projField x _ | .arrayLen x => s.insert x
  | .returnFields _ xs | .papData _ _ _ xs | .ctorBox _ xs | .directCall _ xs
  | .mkPap _ _ xs | .runtimeCall _ xs | .mkArray xs => xs.foldl atom s
  | .reuseCtor x _ xs => xs.foldl atom (s.insert x)
  | .dispatch _ f xs | .applyN f xs => xs.foldl atom (atom s f)
  | .arrayGet x a _ | .arrayPushCow x a => atom (s.insert x) a
  | .arraySetCow x a b | .arraySwapCow x a b => atom (atom (s.insert x) a) b

mutual
def build : AnfExp → LiveInfo
  | .ret a => ⟨atom {} a, []⟩
  | .jmp _ xs | .tailCall _ xs => ⟨xs.foldl atom {}, []⟩
  | .letVal x r b _ =>
    let k := build b
    ⟨rhsVars (k.free.erase x) r, [k]⟩
  | .dup x b | .drop x b | .dropReuse x b =>
    let k := build b
    ⟨k.free.insert x, [k]⟩
  | .reset r x _ xs b =>
    let k := build b
    ⟨((k.free.erase r).remove xs).insert x, [k]⟩
  | .ifScalar c a b =>
    let l := build a
    let r := build b
    ⟨atom (l.free.union r.free) c, [l,r]⟩
  | .jp _ ps a b =>
    let l := build a
    let r := build b
    ⟨(l.free.remove ps).union r.free, [l,r]⟩
  | .cases x as d =>
    let arms := buildArms as
    let fallback := match d with | some b => build b | none => {}
    ⟨(arms.free.union fallback.free).insert x, [arms,fallback]⟩

def buildArms : List AnfAlt → LiveInfo
  | [] => {}
  | .mk _ _ xs b :: bs =>
    let arm := build b
    let tail := buildArms bs
    ⟨(arm.free.remove xs).union tail.free, arm :: tail.children⟩
end
end LiveInfo

def dedupVars (xs : List AnfVar) : List AnfVar :=
  match xs with
  | [] | [_] => xs
  | _ =>
    let (_, rev) := xs.foldl (init := (({} : VarBits), ([] : List AnfVar))) fun (seen,acc) x =>
      if seen.contains x then (seen,acc) else (seen.insert x, x :: acc)
    rev.reverse

def countVarOcc (x : AnfVar) (xs : List AnfVar) : Nat :=
  xs.foldl (fun c y => if y == x then c + 1 else c) 0

structure JoinEnv where
  targets : List (Nat × List AnfVar) := []
  captured : VarBits := {}
  -- Native insertion permits a borrowed first parameter only with a
  -- closed producer and an observing target. A shadowed label hides it.
  slotLoans : List Nat := []

def JoinEnv.push (jps : JoinEnv) (j : Nat) (xs : List AnfVar) : JoinEnv :=
  ⟨(j,xs) :: jps.targets, jps.captured.add xs, jps.slotLoans.erase j⟩

def liveWithJps (jps : JoinEnv) (live : LiveInfo) (v : AnfVar) : Bool :=
  jps.captured.contains v || live.free.contains v

/-- Both tagged scalars and raw machine words are RC-free. Only the
    wide layout controls ABI conversions. Never infer tagging from this. -/
private def rcFreeRhs (decls : DeclLookup) (vars : VarBits) : AnfRhs → Bool
  | .runtimeCall (.numeric op) _ => op.rcFree
  | .runtimeCall .objectTag _ => true
  | .runtimeCall (.flat _ (.read ..)) _ => true
  | .runtimeCall (.bytes op) _ => op.scalar
  | .atom (.scalar _) | .prim .. | .arrayLen _ => true
  | .atom (.var y) => vars.contains y
  | .readResult _ i raw => raw || i.isNone
  | .directCall f as => (decls f).any fun d =>
      as.length == d.params.length && (d.signature.scalarResult || d.signature.wideResult || d.signature.returns.isSome)
  | _ => false

mutual
/-- Collect facts at jumps to this lexical target. An unknown nested
    formal shadows the outer fact. Each branch starts with its own scope. -/
private def jumpFacts (ds : DeclLookup) (j : Nat) (vs : VarBits) :
    AnfExp → List (List Bool)
  | .jmp k args =>
    if k != j then [] else [args.map fun
      | .scalar _ => true
      | .var x => vs.contains x]
  | .letVal x rhs b _ => jumpFacts ds j (vs.bind x (rcFreeRhs ds vs rhs)) b
  | .dup _ b | .drop _ b | .dropReuse _ b => jumpFacts ds j vs b
  | .reset r _ _ xs b => jumpFacts ds j ((vs.erase r).remove xs) b
  | .cases _ alts d => jumpAltFacts ds j vs alts ++ (match d with
      | some b => jumpFacts ds j vs b | none => [])
  | .ifScalar _ t f => jumpFacts ds j vs t ++ jumpFacts ds j vs f
  | .jp k ps jb b =>
    if k == j then [] else
    jumpFacts ds j (vs.remove ps) jb ++ jumpFacts ds j vs b
  | _ => []

private def jumpAltFacts (ds : DeclLookup) (j : Nat) (vs : VarBits) :
    List AnfAlt → List (List Bool)
  | [] => []
  | .mk _ _ xs b :: rest =>
    jumpFacts ds j (vs.remove xs) b ++ jumpAltFacts ds j vs rest
end

private theorem anyJump_append (xs ys : List (List Bool)) :
    (!(xs ++ ys).isEmpty) = (!xs.isEmpty || !ys.isEmpty) := by
  cases xs <;> rfl

mutual
/-- The cheap test sees exactly the edges collected for the scalar fixed
    point, independently of all representation facts and argument counts. -/
private theorem jumpsTo_eq (ds : DeclLookup) (j : Nat) (vs : VarBits) (e : AnfExp) :
    jumpsTo j e = !(jumpFacts ds j vs e).isEmpty := by
  cases e with
  | ret | tailCall => rfl
  | jmp k args => by_cases h : k = j <;> simp [jumpsTo, jumpFacts, bne_iff_ne, h]
  | letVal x r b _ => exact jumpsTo_eq ds j (vs.bind x (rcFreeRhs ds vs r)) b
  | dup _ b | drop _ b | dropReuse _ b => exact jumpsTo_eq ds j vs b
  | reset r _ _ xs b => exact jumpsTo_eq ds j ((vs.erase r).remove xs) b
  | ifScalar _ t f =>
    simp [jumpsTo, jumpFacts, anyJump_append, jumpsTo_eq ds j vs t, jumpsTo_eq ds j vs f]
  | cases _ as d =>
    cases d with
    | none => simp [jumpsTo, jumpFacts, armsJumpTo_eq ds j vs as]
    | some b => simp [jumpsTo, jumpFacts, anyJump_append, armsJumpTo_eq ds j vs as, jumpsTo_eq ds j vs b]
  | jp k ps jb b =>
    by_cases h : k = j
    · simp [jumpsTo, jumpFacts, h]
    · simp [jumpsTo, jumpFacts, anyJump_append, bne_iff_ne, h, jumpsTo_eq ds j (vs.remove ps) jb,
        jumpsTo_eq ds j vs b]

private theorem armsJumpTo_eq (ds : DeclLookup) (j : Nat) (vs : VarBits) (as : List AnfAlt) :
    armsJumpTo j as = !(jumpAltFacts ds j vs as).isEmpty := by
  cases as with
  | nil => rfl
  | cons a rest =>
    cases a with
    | mk _ _ xs b =>
      simp [armsJumpTo, jumpAltFacts, anyJump_append, jumpsTo_eq ds j (vs.remove xs) b,
        armsJumpTo_eq ds j vs rest]
end

def scalarEdges (ps : List AnfVar) (edges : List (List Bool)) (x : AnfVar) : Bool :=
  edges.all fun edge => edge.length == ps.length && edge[ps.idxOf x]?.getD false

/-- Only a fixed point can authorize RC erasure. Fail closed on exhausted
    fuel, including on a malformed input with duplicate formals. -/
def stabilizeScalars (ps : List AnfVar) (back : List AnfVar → List (List Bool)) :
    Nat → List AnfVar → List AnfVar
  | 0, _ => []
  | n+1, xs =>
    let ys := xs.filter (scalarEdges ps (back xs))
    if xs == ys then xs else stabilizeScalars ps back n ys

/-- Intersect all entry edges, then remove any fact a recursive edge
    invalidates. At most one strict decrease per parameter is needed. -/
def joinScalarsWith (ds : DeclLookup) (vs : VarBits) (j : Nat) (ps : List AnfVar)
    (jb body : AnfExp) : List AnfVar :=
  let outer := vs.remove ps
  let entries := jumpFacts ds j vs body
  if entries.isEmpty || !decide ps.Nodup then [] else
  stabilizeScalars ps (fun xs => jumpFacts ds j (outer.add xs) jb)
    (ps.length + 1) (ps.filter (scalarEdges ps entries))

def joinScalars (ds : List AnfFunDecl) (vs : List AnfVar) :=
  joinScalarsWith (fun i => ds[i]?) (.ofList vs)

/-- An owned array can lend a slot up to a non-consuming use if the
    owner is still needed afterwards. Stop at escapes, nested projections,
    control flow and any transfer (including a COW update) of the owner. -/
def canBorrowWith (ds : DeclLookup) (arr x : AnfVar) : LiveInfo → AnfExp → Bool
  | info, .letVal v rhs body _ =>
    v != arr && v != x && rhsUsesWith ds arr rhs == 0 && rhsUsesWith ds x rhs == 0 &&
    (match rhs with
     | .projField y _ | .arrayGet y .. => y != x
     | .reuseCtor tok _ _ => tok != arr && tok != x
     | .directCall f args => (ds f).any fun d => d.params.length == args.length
     | _ => true) &&
    (if info.first.free.contains x then canBorrowWith ds arr x info.first body
     else rhsTouchesVar x rhs && expMentionsVar arr body)
  | _, _ => false

def canBorrowSlot (ds : List AnfFunDecl) (arr x : AnfVar) (e : AnfExp) :=
  canBorrowWith (fun i => ds[i]?) arr x (.build e) e

/-- A projected field can stay on loan while the enclosing record is
    pinned. Only inspect a straight pure read spine. A slot read may
    feed a jump capturing the record. The jump acquires the
    element unless its own continuation separately admits a loan. -/
def projectionLoan (jps : JoinEnv) (parent x : AnfVar) : LiveInfo → AnfExp → Bool
  | info, .letVal v r k _ =>
    v != parent && v != x && !jps.captured.contains x && liveWithJps jps info.first parent &&
    rhsUsesWith (fun _ => none) parent r == 0 &&
    (if info.first.free.contains x then
       let safe := match r with
         | .projField y _ => y != x
         | .atom (.var y) => y != x
         | .arrayLen .. | .prim .. | .atom (.scalar _) => true
         | .runtimeCall (.numeric op) as => op != .fromWord && as.length == op.arity
         | _ => false
       safe && projectionLoan jps parent x info.first k
     else
       match r with
       | .arrayLen y => y == x
       | .runtimeCall (.numeric op) as =>
         op != .fromWord && as.length == op.arity && as.any (atomTouchesVar x)
       | .arrayGet y _ _ =>
         y == x && !jps.captured.contains v &&
           match k with
           | .jmp j (.var z :: extra) =>
             (extra.isEmpty || jps.slotLoans.contains j) &&
             !extra.any (atomTouchesVar x) && !extra.any (atomTouchesVar v) &&
             z == v && ((jps.targets.find? (fun p => p.1 == j)).any fun p => p.2.contains parent)
           | _ => false
       | _ => false)
  | _,_ => false

/-- Matching a slot without reading its fields needs the slot only
    until dispatch. Keep the array alive through that dispatch. -/
def slotTag (jps : JoinEnv) (a x : AnfVar) (info : LiveInfo) : AnfExp → Bool
  | .cases y arms none =>
    a != x && x == y && !jps.captured.contains x && liveWithJps jps info a &&
      arms.all fun (.mk _ _ ps b) =>
        !expMentionsVar x b && ps.all fun p =>
          !jps.captured.contains p && !expMentionsVar p b
  | _ => false

/-- When carrying the read index as well as the slot, only the first
    argument is borrowed. The index transfers by ordinary ownership.
    Every entry must supply either an immediate or an element of a
    still captured array. Only cross straight read operations and
    ordinary branches. No nested labels, effects or rebinding. -/
private def slotSourceAux (carry : Bool) (j : Nat) (pinned : List Nat) : List Nat → AnfExp → Bool
  | _, .jmp k [.scalar _] => !carry && k == j
  | _, .jmp k [.scalar _,.scalar _] => carry && k == j
  | arrays, .ifScalar _ l r => slotSourceAux carry j pinned arrays l && slotSourceAux carry j pinned arrays r
  | arrays, .letVal v r b _ =>
    !pinned.contains v && !arrays.contains v &&
    match r with
    | .arrayGet a ix _ =>
      arrays.contains a && match b with
        | .jmp k [.var y] => !carry && k == j && y == v
        | .jmp k [.var y,i] => carry && k == j && y == v && i == ix && !atomTouchesVar v i
        | _ => false
    | .projField x _ => slotSourceAux carry j pinned (if pinned.contains x then v::arrays else arrays) b
    | .runtimeCall (.numeric op) xs =>
      op != .fromWord && op.arity == xs.length && slotSourceAux carry j pinned arrays b
    | .arrayLen .. | .prim .. | .atom _ => slotSourceAux carry j pinned arrays b
    | _ => false
  | _,_ => false

def slotSource := slotSourceAux false

/-- Borrow across a join only through a non-recursive observation of a
    field. A numeric call keeps its normal retain. A forwarding jump
    takes ownership of the projected value before releasing the owner. -/
def slotJoin (j : Nat) (caps ps : List Nat) (use body : AnfExp) : Bool := Id.run do
  let x::extra := ps | return false
  unless extra.length ≤ 1 && !extra.contains x do return false
  let (view,forward) := match use with
    | .jp k [w] cont view => (view,some (k,w,cont))
    | _ => (use,none)
  let .cases s [.mk _ true [] miss,.mk _ false [y] hit] none := view | return false
  unless s == x && y != x && !expMentionsVar x miss && !expMentionsVar x hit do return false
  let .letVal v (.projField z _) k _ := hit | return false
  unless y == z && y != v && !expMentionsVar y k && !jumpsTo j use do return false
  let owners := caps.filter fun p => p != y && p != v && match forward,k with
    | none, .letVal w (.runtimeCall (.numeric op) xs) tail _ =>
      w != p && w != v && op != .fromWord && xs.length == op.arity &&
      xs.any (atomTouchesVar v) && !xs.any (atomTouchesVar p) &&
      !expMentionsVar v tail && expMentionsVar p tail
    | some (target,w,cont), .jmp label [.var arg] =>
      target != j && label == target && w != p && arg == v &&
      !expMentionsVar x cont && !expMentionsVar y cont && !expMentionsVar v cont &&
      expMentionsVar p cont
    | _,_ => false
  return !owners.isEmpty && slotSourceAux (!extra.isEmpty) j owners owners body

private def JoinEnv.permitsSlotLoan (jps : JoinEnv) : List Nat → Bool
  | [x] => !jps.captured.contains x
  | [x,y] => !jps.captured.contains x && !jps.captured.contains y
  | _ => false

private def borrowRead (jps : JoinEnv) (dst : Nat)
    (rhs : AnfRhs) (body : AnfExp) (ds : DeclLookup) (info : LiveInfo) : Bool :=
  match rhs with
  | .arrayGet a .. => a != dst && !jps.captured.contains dst && canBorrowWith ds a dst info body
  | _ => false

/-- #tooth. Both a dead array and a captured element require a retain. -/
theorem tooth_borrowRead :
    let op := fun v => AnfExp.letVal 3 (.prim .sub (.var 2) (.scalar 1)) (.ret (.var v))
    let getElem := AnfRhs.arrayGet 1 (.scalar 0)
    let check := fun j v => borrowRead j 2 getElem (op v) (fun _ => none) (.build (op v))
    check {} 1 = true ∧
    check {} 3 = false ∧
    check (JoinEnv.push {} 4 [2]) 1 = false := by decide +kernel

mutual
def maxVarExp : AnfExp → Nat
  | .letVal dst _ body _ => max dst (maxVarExp body)
  | .dup v body | .drop v body | .dropReuse v body => max v (maxVarExp body)
  | .reset r s _ fs body => fs.foldl max (max r (max s (maxVarExp body)))
  | .ifScalar _ t f => max (maxVarExp t) (maxVarExp f)
  | .jp _ ps jb b => ps.foldl max (max (maxVarExp jb) (maxVarExp b))
  | .cases sc alts d =>
    max sc (max (maxVarAlts alts) (match d with | some e => maxVarExp e | none => 0))
  | _ => 0

def maxVarAlts : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ fs b :: rest => fs.foldl max (max (maxVarExp b) (maxVarAlts rest))
end

def maxVarDecl (d : AnfFunDecl) : Nat :=
  (d.params.map Prod.fst).foldl max (maxVarExp d.body)

def tailHolds (owned borrowed scalars : List AnfVar) : List AnfVar :=
  owned.filter fun v => borrowed.contains v && !scalars.contains v

private def substAtom (old new : AnfVar) : AnfAtom → AnfAtom
  | .var v => .var (if v == old then new else v)
  | .scalar n => .scalar n

private def substRhs (old new : AnfVar) : AnfRhs → AnfRhs
  | .atom a => .atom (substAtom old new a)
  | .prim op a b => .prim op (substAtom old new a) (substAtom old new b)
  | .returnFields t fs => .returnFields t (fs.map (substAtom old new))
  | .papData i f n fs => .papData i f n (fs.map (substAtom old new))
  | .dispatch ts c as => .dispatch ts (substAtom old new c) (as.map (substAtom old new))
  | .readResult x i raw => .readResult (if x == old then new else x) i raw
  | .ctorBox tag fs => .ctorBox tag (fs.map (substAtom old new))
  | .reuseCtor tok tag fs =>
    .reuseCtor (if tok == old then new else tok) tag (fs.map (substAtom old new))
  | .projField obj idx => .projField (if obj == old then new else obj) idx
  | .directCall f as => .directCall f (as.map (substAtom old new))
  | .mkPap f ar cap => .mkPap f ar (cap.map (substAtom old new))
  | .applyN fn as => .applyN (substAtom old new fn) (as.map (substAtom old new))
  | .mkArray es => .mkArray (es.map (substAtom old new))
  | .arrayReserve c => .arrayReserve (substAtom old new c)
  | .arrayReplicate n v => .arrayReplicate (substAtom old new n) (substAtom old new v)
  | .arraySwapCow arr i j =>
    .arraySwapCow (if arr == old then new else arr) (substAtom old new i) (substAtom old new j)
  | .arrayLen arr => .arrayLen (if arr == old then new else arr)
  | .arrayGet arr idx fb => .arrayGet (if arr == old then new else arr) (substAtom old new idx) fb
  | .arraySetCow arr i v =>
    .arraySetCow (if arr == old then new else arr) (substAtom old new i) (substAtom old new v)
  | .arrayPushCow arr v =>
    .arrayPushCow (if arr == old then new else arr) (substAtom old new v)
  | .runtimeCall op as => .runtimeCall op (as.map (substAtom old new))

mutual
/-- Bottom-up Perceus precise reference-counting & `reset`/`reuse` elaboration (structurally bounded
    by `fuel` for zero-`WellFounded.fix` kernel WHNF reduction):
    - (5a) Demotes `.tailCall` to `directCall + drops + ret` whenever an owned non-scalar caller
      variable is passed to a `.borrowed` callee parameter (while preserving must-tail `.tailCall`
      on known-scalar loop counters);
    - (5b) Retains outer owned variables free in `jpBody` (and enclosing join points) across `.jmp`
      and intervening `letVal`/`cases` expressions;
    - (5c) In non-`reset` boxed `.cases` arms where `scrut` is owned, `dup`s live `fvars` at the
      head of the arm before `armBody` can consume `scrut`. -/
def elabLive (eraseScalarRc : Bool) : Nat → DeclLookup → JoinEnv → VarBits →
    List AnfVar → Nat → LiveInfo → AnfExp → AnfExp × Nat
  | 0, _, _, _, _, freshId, _, e => (e, freshId)
  | fuel + 1, decls, jps, knownScalars, ownedVars, freshId, info, e =>
    -- The reference evaluator consumes a linear binding even for a
    -- scalar. The native ABI needs no such bookkeeping.
    let needsRc := fun x => !(eraseScalarRc && knownScalars.contains x)
    let ownedVars := if eraseScalarRc then ownedVars.filter needsRc else ownedVars
    match e with
    | .ret a =>
      let consumed := match a with | .var x => if ownedVars.contains x then [x] else [] | .scalar _ => []
      let needDup  := match a with | .var x => if needsRc x && !ownedVars.contains x then [x] else [] | .scalar _ => []
      let toDrop   := ownedVars.filter (fun v => !consumed.contains v)
      let e0 := prependDrops toDrop (.ret a)
      let e1 := needDup.foldr AnfExp.dup e0
      (e1, freshId)
    | .tailCall fIdx args =>
      let (consumedVars, borrowedVars) : List AnfVar × List AnfVar := match (decls fIdx) with
        | none => (args.filterMap atomVarOpt, [])
        | some d =>
          (d.params.zip args).foldr (fun ((_, bm), a) (own, bor) =>
            match bm, a with
            | .owned,    .var x => (x :: own, bor)
            | .borrowed, .var x => (own, x :: bor)
            | _,         _      => (own, bor)) ([], [])
      -- A caller-backed borrow is absent from ownedVars. Keep a local
      -- owner across the call even on a recursive edge, including when
      -- the same variable is also transferred in another argument.
      let hold := dedupVars (ownedVars.filter borrowedVars.contains)
      let toDrop := ownedVars.filter fun v => !consumedVars.contains v && !borrowedVars.contains v
      let extra := if hold.isEmpty then
          ownedVars.filter fun v => consumedVars.contains v && borrowedVars.contains v
        else hold
      let needed := (consumedVars ++ extra).filter needsRc
      let core := if hold.isEmpty then AnfExp.tailCall fIdx args else
        .letVal freshId (.directCall fIdx args) (prependDrops hold (.ret (.var freshId)))
          (((decls fIdx).map (·.signature.result)).getD (.scannedPtr 0))
      let out := (dedupVars needed).foldl (fun acc x =>
        let k := countVarOcc x needed
        prependDups x (k - if ownedVars.contains x then 1 else 0) acc) (prependDrops toDrop core)
      (out, if hold.isEmpty then freshId else freshId + 1)
    | .jmp jpId args =>
      let jpCap := ((jps.targets.find? (fun j => j.1 == jpId)).map Prod.snd).getD []
      let moved := if eraseScalarRc && jps.slotLoans.contains jpId then args.tail.filterMap atomVarOpt else args.filterMap atomVarOpt
      let needed := (moved ++ jpCap).filter needsRc
      let toDrop := ownedVars.filter (fun v => !needed.contains v)
      let e0 := prependDrops toDrop (.jmp jpId args)
      let e1 := (dedupVars needed).foldl (fun acc x =>
        let k := countVarOcc x needed
        let haveOwned := if ownedVars.contains x then 1 else 0
        prependDups x (k - haveOwned) acc) e0
      (e1, freshId)
    | .letVal dst rhs body rep =>
      let parent := match rhs with
        | .projField obj _ | .arrayGet obj .. => some obj
        | _ => none
      let retain := parent.any (fun obj => ownedVars.contains obj && liveWithJps jps info.first dst) &&
        !borrowRead jps dst rhs body decls info.first &&
        !(eraseScalarRc && match rhs with
          | .projField obj _ => obj != dst && projectionLoan jps obj dst info.first body
          | .arrayGet arr .. => slotTag jps arr dst info.first body
          | _ => false)
      let (kept,deadAfterBody) := ownedVars.partition (fun v => liveWithJps jps info.first v && v != dst)
      -- A worker call binds a snapshot. Only its individual field reads
      -- acquire ownership. There is no aggregate shell to drop.
      let snapshot := match rhs with
        | .directCall f _ => (decls f).any (·.signature.returns.isSome)
        | _ => false
      let bodyOwnedBase := if snapshot || (parent.isSome && !retain) then kept else dst :: kept
      let bodyScalars := knownScalars.bind dst (rcFreeRhs decls knownScalars rhs)
      let (body', fresh1) := elabLive eraseScalarRc fuel decls jps bodyScalars bodyOwnedBase freshId info.first body
      let (rhsOwnedVars, rhsBorrowedVars) : List AnfVar × List AnfVar :=
        match rhs with
        | .atom (.var x) => ([x], [])
        | .runtimeCall .objectTag fs => ([],fs.filterMap atomVarOpt)
        | .runtimeCall (.flat _ op) fs =>
          -- Borrowed operands are resolved before the array transfer.
          -- rhsTouchesVar keeps them alive through this instruction.
          ((op.ownedArgs fs).filterMap atomVarOpt, [])
        | .runtimeCall (.bytes op) fs =>
          let n := if op.consumes then 1 else 0
          ((fs.take n).filterMap atomVarOpt, (fs.drop n).filterMap atomVarOpt)
        | .returnFields _ fs | .papData _ _ _ fs
        | .ctorBox _ fs | .reuseCtor _ _ fs | .mkPap _ _ fs | .mkArray fs | .runtimeCall _ fs =>
          (fs.filterMap atomVarOpt, [])
        | .directCall fIdx as =>
          match (decls fIdx) with
          | none => (as.filterMap atomVarOpt, [])
          | some d =>
            (d.params.zip as).foldr (fun ((_, bm), a) (own, bor) =>
              match bm, a with
              | .owned,    .var x => (x :: own, bor)
              | .borrowed, .var x => (own, x :: bor)
              | _,         _      => (own, bor)) ([], [])
        | .dispatch _ fn as | .applyN fn as =>
          ((fn :: as).filterMap atomVarOpt, [])
        | .arraySwapCow arr .. => ([arr], [])
        | .arrayReplicate _ v => ([v].filterMap atomVarOpt, [])
        | .arraySetCow arr _ v | .arrayPushCow arr v =>
          (arr :: ([v].filterMap atomVarOpt), [])
        | _ => ([], [])
      let dropAfterRhs := deadAfterBody.filter (fun v =>
        rhsBorrowedVars.contains v || (!rhsOwnedVars.contains v && rhsTouchesVar v rhs))
      let dropBeforeRhs := deadAfterBody.filter (fun v =>
        !rhsOwnedVars.contains v && !rhsBorrowedVars.contains v && !rhsTouchesVar v rhs)
      if dropAfterRhs.contains dst then
        -- Shadowing a live owned variable read by `rhs`: move old `dst` to a
        -- fresh temporary first so the post-RHS drop releases the old owner
        -- rather than the freshly bound `dst` (preventing both UAF and leaks).
        let tmp := fresh1
        let rhs' := substRhs dst tmp rhs
        let dropAfterRhs' := dropAfterRhs.map fun v => if v == dst then tmp else v
        let rhsOwnedVars' := rhsOwnedVars.map fun v => if v == dst then tmp else v
        let innerBody := prependDrops dropAfterRhs' body'
        let coreLet := AnfExp.letVal dst rhs' (if retain then .dup dst innerBody else innerBody) rep
        let allDupCands := dedupVars (rhsOwnedVars'.filter fun x => x == tmp || needsRc x)
        let withDups := allDupCands.foldl (fun acc x =>
          let kRhs := countVarOcc x rhsOwnedVars'
          let kKeep := if x != tmp && kept.contains x then 1 else 0
          let kAfter := if dropAfterRhs'.contains x then 1 else 0
          let totalNeeded := kRhs + kKeep + kAfter
          let haveOwned := if x == tmp || ownedVars.contains x then 1 else 0
          prependDups x (totalNeeded - haveOwned) acc) coreLet
        (prependDrops dropBeforeRhs (.letVal tmp (.atom (.var dst)) withDups), fresh1 + 1)
      else
        let innerBody := prependDrops dropAfterRhs body'
        let coreLet := AnfExp.letVal dst rhs (if retain then .dup dst innerBody else innerBody) rep
        let allDupCands := dedupVars (rhsOwnedVars.filter needsRc)
        let withDups := allDupCands.foldl (fun acc x =>
          let kRhs := countVarOcc x rhsOwnedVars
          let kKeep := if kept.contains x then 1 else 0
          let kAfter := if dropAfterRhs.contains x then 1 else 0
          let totalNeeded := kRhs + kKeep + kAfter
          let haveOwned := if ownedVars.contains x then 1 else 0
          prependDups x (totalNeeded - haveOwned) acc) coreLet
        (prependDrops dropBeforeRhs withDups, fresh1)
    | .ifScalar cond tB fB =>
      let (tB', fresh1) := elabLive eraseScalarRc fuel decls jps knownScalars ownedVars freshId info.first tB
      let (fB', fresh2) := elabLive eraseScalarRc fuel decls jps knownScalars ownedVars fresh1 info.second fB
      (.ifScalar cond tB' fB', fresh2)
    | .cases scrut alts def? =>
      let scrutOwned := ownedVars.contains scrut
      let otherOwned := ownedVars.filter (fun v => v != scrut)
      let (alts', fresh1) := elabArmsLive eraseScalarRc fuel decls jps knownScalars scrut scrutOwned otherOwned freshId info.first alts
      let (def', fresh2) := match def? with
        | none => (none, fresh1)
        | some d =>
          let (d', fd) := elabLive eraseScalarRc fuel decls jps knownScalars ownedVars fresh1 info.second d
          (some d', fd)
      (.cases scrut alts' def', fresh2)
    | .jp jpId params jpBody body =>
      let jpCap := ownedVars.filter fun v =>
        !params.contains v && liveWithJps jps info.first v
      let jps' := jps.push jpId jpCap
      let lend := eraseScalarRc && jps.permitsSlotLoan params && slotJoin jpId jpCap params jpBody body
      let jps' := if lend then {jps' with slotLoans := jpId :: jps'.slotLoans} else jps'
      let jpOwned := if lend then params.tail ++ jpCap else params ++ jpCap
      let jpScalars := (knownScalars.remove params).add (joinScalarsWith decls knownScalars jpId params jpBody body)
      -- The jump site transfers the captures into jpOwned. Once inside
      -- the join, keep them reserved for this target only if it can be
      -- re-entered. Otherwise the last use can consume an array or reset
      -- a record without a spurious retain. Outer targets stay live.
      let back := if jpCap.isEmpty || jumpsTo jpId jpBody then jps' else jps
      let (jpBody', fresh1) := elabLive eraseScalarRc fuel decls back jpScalars jpOwned freshId info.first jpBody
      let (body', fresh2) := elabLive eraseScalarRc fuel decls jps' knownScalars ownedVars fresh1 info.second body
      (.jp jpId params jpBody' body', fresh2)
    | .dup v body =>
      let (body', f1) := elabLive eraseScalarRc fuel decls jps knownScalars (v :: ownedVars) freshId info.first body
      (if needsRc v then .dup v body' else body', f1)
    | .drop v body =>
      let (body', f1) := elabLive eraseScalarRc fuel decls jps knownScalars (ownedVars.filter (· != v)) freshId info.first body
      (if needsRc v then .drop v body' else body', f1)
    | .dropReuse r body =>
      let (body', f1) := elabLive eraseScalarRc fuel decls jps knownScalars ownedVars freshId info.first body
      (.dropReuse r body', f1)
    | .reset rDst scrut nf fDsts body =>
      let nextOwned := fDsts ++ ownedVars.filter (· != scrut)
      let nextScalars := (knownScalars.erase rDst).remove fDsts
      let (body', f1) := elabLive eraseScalarRc fuel decls jps nextScalars nextOwned freshId info.first body
      (.reset rDst scrut nf fDsts body', f1)

def elabArmsLive (eraseScalarRc : Bool) : Nat → DeclLookup → JoinEnv → VarBits →
    AnfVar → Bool → List AnfVar → Nat → LiveInfo → List AnfAlt → List AnfAlt × Nat
  | 0, _, _, _, _, _, _, freshId, _, alts => (alts, freshId)
  | _, _, _, _, _, _, _, freshId, _, [] => ([], freshId)
  | fuel + 1, decls, jps, knownScalars, scrut, scrutOwned, otherOwned, freshId, info,
      .mk tag isSc fvars armBody :: rest =>
    let armScalars := knownScalars.remove fvars
    if scrutOwned && !isSc && !fvars.isEmpty && !liveWithJps jps info.first scrut then
      -- A reset pushes the fields as new owners. Release any hidden
      -- outer owners while their names still refer to the old bindings.
      -- Captures remain pinned by the join that owns them.
      let (hidden,outer) := otherOwned.partition fvars.contains
      let release := hidden.filter fun v => !jps.captured.contains v
      let reuseVar := freshId
      let (rewritten, hit) := tryInsertReuse reuseVar fvars.length armBody
      if hit then
        let armOwned := fvars ++ outer
        let (elabBody, f1) := elabLive eraseScalarRc fuel decls jps armScalars armOwned (freshId + 1) (LiveInfo.build rewritten) rewritten
        let resetArm := AnfAlt.mk tag false fvars
          (prependDrops release (.reset reuseVar scrut fvars.length fvars elabBody))
        let (rest', f2) := elabArmsLive eraseScalarRc fuel decls jps knownScalars scrut scrutOwned otherOwned f1 info.rest rest
        (resetArm :: rest', f2)
      else
        -- Keep dead edges explicit for the linear evaluator, adjacent
        -- to dropReuse so lowering can cancel their shared-path retains.
        let (live,dead) := fvars.partition (liveWithJps jps info.first)
        let armOwned := live ++ outer
        let (body, f1) := elabLive eraseScalarRc fuel decls jps armScalars armOwned (freshId + 1) info.first armBody
        let elabBody := prependDrops dead body
        let resetDropArm := AnfAlt.mk tag false fvars
          (prependDrops release (.reset reuseVar scrut fvars.length fvars (.dropReuse reuseVar elabBody)))
        let (rest', f2) := elabArmsLive eraseScalarRc fuel decls jps knownScalars scrut scrutOwned otherOwned f1 info.rest rest
        (resetDropArm :: rest', f2)
    else
      let retainedFVars := if scrutOwned && !isSc then fvars.filter info.first.free.contains else []
      let baseOwned := if scrutOwned then scrut :: otherOwned else otherOwned
      let fullOwned := retainedFVars ++ baseOwned.filter (fun v => !retainedFVars.contains v)
      let (elabBody0, f1) := elabLive eraseScalarRc fuel decls jps armScalars fullOwned freshId info.first armBody
      let elabBody := retainedFVars.foldr AnfExp.dup elabBody0
      let (rest', f2) := elabArmsLive eraseScalarRc fuel decls jps knownScalars scrut scrutOwned otherOwned f1 info.rest rest
      (.mk tag isSc fvars elabBody :: rest', f2)
end

def perceusElabExp (fuel : Nat) (decls : List AnfFunDecl) (ownedVars : List AnfVar)
    (freshId : Nat) (e : AnfExp) (eraseScalarRc := false) : AnfExp × Nat :=
  elabLive eraseScalarRc fuel (fun i => decls[i]?) {} {} ownedVars freshId (.build e) e

def perceusElabAlts (fuel : Nat) (decls : List AnfFunDecl) (scrut : AnfVar) (scrutOwned : Bool)
    (otherOwned : List AnfVar) (freshId : Nat) (alts : List AnfAlt) : List AnfAlt × Nat :=
  elabArmsLive false fuel (fun i => decls[i]?) {} {} scrut scrutOwned otherOwned freshId (.buildArms alts) alts

/-- In pure ANF a read of the original array can precede an update.
    Cross only independent straight-line bindings. Check both directions
    of dependence, including shadowing of the index and destination. -/
private def pullArrayRead (a : AnfVar) : AnfExp →
    Option (AnfVar × AnfRhs × SlotRep × AnfExp)
  | .letVal v rhs k rep => do
    match rhs with
    | .arrayLen p | .arrayGet p .. =>
      guard (p == a)
      return (v,rhs,rep,k)
    | .arraySetCow .. | .arraySwapCow .. | .mkArray .. | .atom ..
    | .prim .. | .runtimeCall (.numeric _) _ =>
      let (x,r,t,rest) ← pullArrayRead a k
      guard (x != v && !rhsTouchesVar v r && !rhsTouchesVar x rhs)
      return (x,r,t,.letVal v rhs rest rep)
    | _ => none
  | _ => none

/-- Pull the last projection of a parent alongside its first one.
    A single boxed arm has no competing continuation. Do not cross a
    binder that hides the parent or captures the moved destination. -/
private def pullSibling (p : AnfVar) : AnfExp → Option (AnfVar × Nat × SlotRep × AnfExp)
  | .letVal v rhs b rep => do
    guard (v != p)
    if let .projField q i := rhs then
      if p == q then
        guard (!expMentionsVar p b)
        return (v,i,rep,b)
    guard (!rhsTouchesVar p rhs)
    let (x,i,t,k) ← pullSibling p b
    guard (x != v && !rhsTouchesVar x rhs)
    return (x,i,t,.letVal v rhs k rep)
  | .cases y [.mk tag false vs b] none => do
    guard (y != p && !vs.contains p)
    let (x,i,t,k) ← pullSibling p b
    guard (x != y && !vs.contains x)
    return (x,i,t,.cases y [.mk tag false vs k] none)
  | _ => none

/-- A second match of the same immutable field already knows its tag
    and payload. Eliminate both the read and the match only if the second
    box has no other uses and the saved payload is still in scope. -/
private def removeSecondMatch (box saved : Nat) (tag : UInt16) : AnfExp → Option AnfExp
  | .letVal x r b rep => do
    guard (x != box && x != saved && !rhsTouchesVar box r)
    return .letVal x r (← removeSecondMatch box saved tag b) rep
  | .cases x [.mk t false [y] b] none => do
    guard (x == box && tag == t && y != box && !expMentionsVar box b)
    return .letVal y (.atom (.var saved)) b
  | _ => none

private def forwardPayload (p i saved : Nat) (tag : UInt16) : AnfExp → AnfExp
  | e@(.letVal x r b rep) =>
    if x == saved || x == p then e else
    let next := fun _ : Unit => AnfExp.letVal x r (forwardPayload p i saved tag b) rep
    match r with
    | .projField q j =>
      if p == q && i == j then
        match removeSecondMatch x saved tag b with
        | some k => k
        | none => next ()
      else next ()
    | _ => next ()
  | .ifScalar c t f => .ifScalar c (forwardPayload p i saved tag t) (forwardPayload p i saved tag f)
  | .jp j ps u b =>
    .jp j ps (if ps.contains p || ps.contains saved then u else forwardPayload p i saved tag u)
      (forwardPayload p i saved tag b)
  | e => e

/-- A different branch can still need the whole record. Defer consuming
    its child until the branch that actually replaces it. Sink a join
    past an independent let prefix and the second match, preserving the
    second payload's physical binder. No moved binder may capture a free
    input of the join. -/
private def sinkToMatch (p i child j : Nat) (ps : List Nat) (u : AnfExp)
    (box : Option Nat) : AnfExp → Option AnfExp
  | .letVal x r b rep => do
    guard (x != p && x != child && !expMentionsVar x u)
    if let some q := box then
      guard (x != q && !rhsTouchesVar q r)
    else if let .projField q slot := r then
      if q == p && slot == i then return ← sinkToMatch p i child j ps u (some x) b
    guard (!rhsTouchesVar p r)
    return .letVal x r (← sinkToMatch p i child j ps u box b) rep
  | .cases y [.mk tag false [v] b] none => do
    guard (box == some y && !expMentionsVar v u && !expMentionsVar y b &&
      !expMentionsVar p b && !expMentionsVar child b)
    return .cases child [.mk tag false [v] (.jp j ps u b)] none
  | _ => none

private def delayMatch (p i child : Nat) : AnfExp → AnfExp
  | e@(.letVal x r b rep) =>
    if x == child || x == p then e else .letVal x r (delayMatch p i child b) rep
  | .ifScalar c t f => .ifScalar c (delayMatch p i child t) (delayMatch p i child f)
  | e@(.jp j ps u@(.letVal _ (.ctorBox _ [_]) ..) b) =>
    if expMentionsVar child u || expMentionsVar p u || !reuseInJoin j u b then e
    else (sinkToMatch p i child j ps u none b).getD e
  | e => e

private def firstMatch (p i x : Nat) : AnfExp → Option AnfExp
  | .letVal v r b rep => do
    guard (v != p && v != x)
    return .letVal v r (← firstMatch p i x b) rep
  | .cases y [.mk t false [v] b] none => do
    guard (x == y && v != p && expMentionsVar p b)
    let out := forwardPayload p i v t b
    if v != x && expMentionsVar p out then
      return .cases y [.mk t false [v] (forwardPayload p i v t (delayMatch p i x b))] none
    return .cases y [.mk t false [v] out] none
  | _ => none

mutual
/-- A unary sum passed to a join and immediately matched can use the
    existing continuation for the scalar arm. Require every incoming
    edge to expose its constructor. Reject any capture of the exit label. -/
private def passPayload (j k : Nat) (empty full : UInt16) (val : UInt64) :
    AnfExp → Option AnfExp
  | e@(.jmp target args) => do
    guard (target != k)
    if target != j then return e
    let [.scalar n] := args | none
    guard (n == empty.toUInt64)
    return .jmp k [.scalar val]
  | .letVal x r b rep => do
    if let .ctorBox t [a] := r then
      if let .jmp target [.var y] := b then
        if target == j && x == y && t == full then return .jmp j [a]
    return .letVal x r (← passPayload j k empty full val b) rep
  | .ifScalar c t f => do
    return .ifScalar c (← passPayload j k empty full val t) (← passPayload j k empty full val f)
  | .cases s arms none => do
    return .cases s (← passPayloadArms j k empty full val arms) none
  | e@(.ret _) | e@(.tailCall ..) => some e
  | _ => none
private def passPayloadArms (j k : Nat) (empty full : UInt16) (val : UInt64) :
    List AnfAlt → Option (List AnfAlt)
  | [] => some []
  | .mk t sc vs b :: rest => do
    return .mk t sc vs (← passPayload j k empty full val b) ::
      (← passPayloadArms j k empty full val rest)
end

private def unboxJoin (j : Nat) (ps : List Nat) (u b : AnfExp) : Option AnfExp := do
  let [v] := ps | none
  let .jp k qs exit (.cases s [.mk empty true [] (.jmp target [.scalar c]),
    .mk full false [x] use] none) := u | none
  guard (j != k && target == k && v == s && x != v && !expMentionsVar v exit &&
    !expMentionsVar v use && !jumpsTo j use && !jumpsTo j exit)
  return .jp k qs exit (.jp j [x] use (← passPayload j k empty full c b))

/-- Find a straight-line update of a slot followed by its replacement.
    The only use of the original array must be the restoring set. The
    intervening update can also use a saved sibling. Forward repeated
    reads only while both its binder and its index are unchanged. The
    two indices may be equal at run time, so retain the sibling normally. -/
private def restoreSlot (ds : DeclLookup) (a : AnfVar) (i : AnfAtom)
    (row hole : AnfVar) (peer : Option (AnfVar × AnfAtom)) (updated : Bool) :
    AnfExp → Option AnfExp
  | .letVal v rhs b rep => do
    if let .arraySetCow p j value := rhs then
      if p == a then
        guard (updated && i == j && !atomTouchesVar a value &&
          (v == a || !expMentionsVar a b))
        return .letVal v (.arraySetCow hole j value) b rep
    let rhs := match peer, rhs with
      | some (x,j), .arrayGet p k none =>
        if p == a && j == k && rep == .scannedPtr 0 then .atom (.var x) else rhs
      | _, _ => rhs
    guard (v != row && v != a && !atomTouchesVar v i && !rhsTouchesVar a rhs)
    let peer := peer.filter fun (x,j) => v != x && !atomTouchesVar v j
    let uses := match rhs with
      | .arrayPushCow r .. | .arraySetCow r .. | .arraySwapCow r .. => r == row
      | .directCall f args => callArgsUsing ds row f args > 0
      | _ => false
    return .letVal v rhs (← restoreSlot ds a i row hole peer (updated || uses) b) rep
  | _ => none

/-- A use of an immutable record's original size must not pin the
    record over an update of its contained array. Reuse the size, not
    the extracted array. Stop when either name is rebound. -/
private def reuseSize (p slot saved : AnfVar) : Nat → AnfExp → AnfExp
  | 0,e => e
  | n+1,e =>
    let go := reuseSize p slot saved n
    match e with
    | .letVal v r b t =>
      if v == p || v == saved then e else
      match r,b with
      | .projField q i, .letVal x (.arrayLen y) k u =>
        if q == p && i == slot && y == v && x != saved && x != p && x != v &&
            t == .scannedPtr 0 && !u.wide && !expMentionsVar v k then
          .letVal x (.atom (.var saved)) (go k) u
        else .letVal v r (go b) t
      | .ctorBox ..,_ | .projField ..,_ | .atom ..,_ | .prim ..,_ | .arrayLen ..,_
      | .arraySetCow ..,_ | .arraySwapCow ..,_ | .arrayPushCow ..,_
      | .runtimeCall .arrayPop _,_ | .runtimeCall (.numeric _) _,_ =>
        .letVal v r (go b) t
      | _,_ => e
    | .ifScalar c l r => .ifScalar c (go l) (go r)
    | _ => e

/-- A consumption followed immediately by independent packet dispatch
    need not retain the original value for every arm. Keep the call in
    every arm after its own (borrowed) tag and ordered lane transfers. -/
private def sinkPacketCall (snapshot x : Nat) (args : List AnfAtom)
    (bind : AnfExp → AnfExp) : Nat → AnfExp → Option AnfExp
  | 0,_ => none
  | n+1, .letVal y r@(.readResult z (some _) _) k t => do
    guard (z == snapshot && x != y && y != snapshot && !args.any (atomTouchesVar y))
    return .letVal y r (← sinkPacketCall snapshot x args bind n k) t
  | _, e => some (bind e)

private def dispatchAfter? (ds : DeclLookup) (fresh x f : Nat) (args : List AnfAtom)
    (rep : SlotRep) : AnfExp → Option AnfExp
  | .letVal t (.readResult z none false) (.cases u arms none) tagRep => do
    guard (u == t && x != t && x != z && z != t && arms.length == 2)
    guard (!args.any (atomTouchesVar t) && !args.any (atomTouchesVar z))
    let d ← ds f
    guard (d.signature.returns.isNone && !d.signature.wideResult && !rep.wide && d.params.length == args.length)
    let possible := (d.params.zip args).any fun
      | ((_, .owned),.var a) => a != x &&
          arms.any (fun (.mk _ _ _ b) => expMentionsVar a b && !expMentionsVar x b) &&
          arms.any (fun (.mk _ _ _ b) => !expMentionsVar a b && expMentionsVar x b)
      | _ => false
    guard possible
    let bs ← arms.mapM fun (.mk tag scalar ps b) => do
      guard (scalar && ps.isEmpty)
      -- Preserve globally distinct binder names across sibling arms.
      let dst := if expMentionsVar x b then x else fresh
      return AnfAlt.mk tag scalar ps (← sinkPacketCall z x args
        (fun tail => .letVal dst (.directCall f args) tail rep) (ReturnABI.width+1) b)
    return .letVal t (.readResult z none false) (.cases u bs none) tagRep
  | _ => none

-- The earlier field must be identical and both binders still in scope.
theorem tooth_reuseSize :
    let ask := fun i next => AnfExp.letVal 5 (.projField 0 i) (.letVal 6 (.arrayLen 5) next)
    let ret := AnfExp.ret (.var 6)
    let hit := ask 1 ret
    reuseSize 0 1 2 8 hit = .letVal 6 (.atom (.var 2)) ret ∧
    reuseSize 0 0 2 8 hit = hit ∧
    reuseSize 0 1 2 8 (ask 1 (.ret (.var 5))) = ask 1 (.ret (.var 5)) ∧
    reuseSize 0 1 2 8 (.letVal 2 (.atom (.scalar 0)) hit) = .letVal 2 (.atom (.scalar 0)) hit ∧
    reuseSize 0 1 2 8 (.letVal 0 (.atom (.scalar 0)) hit) = .letVal 0 (.atom (.scalar 0)) hit :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- Every branch retains the call. The dead result has a fresh binder.
theorem tooth_dispatchAfter :
    let ds : DeclLookup := fun _ => some {
      name := "change", params := [(0,.owned)], body := .ret (.var 0)}
    let x := AnfExp.ret (.var 4)
    let y := AnfExp.ret (.var 0)
    let branches := fun src l r => AnfExp.letVal 5 (.readResult src none false)
      (.cases 5 [.mk 0 true [] l,.mk 1 true [] r] none) .tagged63
    let transfer := fun dst body => AnfExp.letVal dst (.directCall 1 [.var 0]) body
    let read := fun v body => AnfExp.letVal v (.readResult 3 (some 0) false) body
    let act := dispatchAfter? ds 8 4 1 [.var 0] (.scannedPtr 0)
    act (branches 3 y (read 6 x)) =
      some (branches 3 (transfer 8 y) (read 6 (transfer 4 x))) ∧
    act (branches 3 x x) = none ∧
    act (branches 3 y (read 4 x)) = none ∧
    act (branches 3 y (read 0 x)) = none ∧
    act (branches 4 y x) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

namespace SlotIndex
/-- A structural address recorded relative to a single record. -/
inductive Term where
  | field (i : Nat)
  | len (i : Nat)
  | pred (a : Term)
  | plus (a b : Term)
  | mask (a b : Term)
  deriving BEq, Inhabited

abbrev Terms := List (Nat × Term)

private def add (positive : Nat) (a b : Term) :=
  match b with
  | .pred (.field i) => if i == positive then Term.pred (.plus a (.field i)) else .plus a b
  | _ => .plus a b

theorem add_pred (a b : Nat) (h : b - 1 < b) : a + (b - 1) = a + b - 1 := by omega

/-- Evaluate an address expression against the original record fields.
    Arrays contribute their lengths through the corresponding field. -/
def value (fields sizes : Nat → Nat) : Term → Nat
  | .field i => fields i
  | .len i => sizes i
  | .pred a => value fields sizes a - 1
  | .plus a b => value fields sizes a + value fields sizes b
  | .mask a b => value fields sizes a &&& value fields sizes b

theorem add_value (fields sizes : Nat → Nat) (positive : Nat)
    (h : fields positive - 1 < fields positive) (a b : Term) :
    value fields sizes (add positive a b) = value fields sizes a + value fields sizes b := by
  unfold add
  split
  · rename_i i
    split
    · next same =>
      have e : i = positive := eq_of_beq same
      subst i
      exact (add_pred _ _ h).symm
    · rfl
  · rfl


private def term (p positive : Nat) (e : Terms) : AnfRhs → Option Term
  | .projField q i => if p == q then some (.field i) else none
  | .arrayLen a => do
    let .field i ← e.lookup a | none
    return .len i
  | .runtimeCall (.numeric .sub) [.var a,.scalar 1] => (e.lookup a).map Term.pred
  | .runtimeCall (.numeric .add) [.var a,.var b] => do
    return add positive (← e.lookup a) (← e.lookup b)
  | .runtimeCall (.numeric .band) [.var a,.var b] => do
    return .mask (← e.lookup a) (← e.lookup b)
  | _ => none

structure Query where
  array : Term
  index : Term

-- Bound expression growth locally. A refusal leaves both reads intact.
private def producer (p positive j : Nat) : Nat → Terms → AnfExp → Option (Query × AnfExp)
  | 0,_,_ => none
  | _+1,env,.letVal x r@(.arrayGet a (.var i) none) (.jmp k [.var y]) rep => do
    guard (x == y && k == j && x != i && x != p && !rep.wide)
    let some (.field array) := env.lookup a | none
    let q := Query.mk (.field array) (← env.lookup i)
    return (q,.letVal x r (.jmp k [.var y,.var i]) rep)
  | fuel+1,env,.letVal x r b rep => do
    guard (p != x && (env.lookup x).isNone && !rep.wide)
    let v ← term p positive env r
    let (q,out) ← producer p positive j fuel ((x,v)::env) b
    return (q,.letVal x r out rep)
  | _,_,_ => none

/-- Only drop operations that actually compute the repeated index.
    An unrelated binding, effect, or escaping intermediate declines the edit. -/
private def consume (p positive ticket : Nat) (tag : UInt16) (q : Query) :
    Nat → Terms → AnfExp → Option (List Nat × AnfExp)
  | 0,_,_ => none
  | _+1,env,.letVal x (.arrayGet a (.var i) none)
      (.cases u [.mk _ true [] _,.mk t false [y] hit] none) _ => do
    guard (u == x && tag == t && a != x && i != x && i != y &&
      env.lookup a == some q.array && env.lookup i == some q.index)
    guard (!expMentionsVar x hit && !expMentionsVar y hit)
    let .letVal dst (.arraySetCow b (.var k) v) rest rep := hit | none
    guard (a == b && i == k)
    return ([i],.letVal dst (.arraySetCow a (.var ticket) v) rest rep)
  | fuel+1,env,.letVal x r b rep => do
    guard (x != p && (env.lookup x).isNone && !rep.wide)
    let v ← term p positive env r
    let (need,out) ← consume p positive ticket tag q fuel ((x,v)::env) b
    guard (need.contains x && !expMentionsVar x out)
    let more ← match r with
      | .arrayLen a => some [a]
      | .runtimeCall (.numeric _) xs => some (xs.filterMap atomVarOpt)
      | _ => none
    return (more ++ need,out)
  | _,_,_ => none

private def seek (p positive ticket : Nat) (tag : UInt16) (q : Query) :
    Nat → Terms → AnfExp → Option AnfExp
  | 0,_,_ => none
  | fuel+1,env,.cases s [.mk t false ps b] none => do
    guard (s == p && env.isEmpty && !ps.contains p && decide ps.Nodup)
    let fields := ps.zipIdx.map fun (v,i) => (v,Term.field i)
    return .cases s [.mk t false ps (← seek p positive ticket tag q fuel fields b)] none
  | fuel+1,env,.ifScalar a l r =>
    (do return .ifScalar a (← seek p positive ticket tag q fuel env l) r) <|>
    (do return .ifScalar a l (← seek p positive ticket tag q fuel env r))
  | fuel+1,env,e@(.letVal x rhs b rep) => do
    guard (p != x && (env.lookup x).isNone)
    match rhs with
    | .prim .. | .runtimeCall (.numeric .lt) _ | .runtimeCall (.numeric .eq) _ | .projField .. =>
      return .letVal x rhs (← seek p positive ticket tag q fuel env b) rep
    | _ => (consume p positive ticket tag q 12 env e).map Prod.snd
  | _,_,_ => none

/-- The successful arm of a guarded predecessor lookup can forward
    the witnessed index to an update of the very same array. The
    failing edge supplies a dummy argument and retains its continuation. -/
def forward (layout : FieldLayout) (p field old fresh : Nat) : AnfExp → Option AnfExp
  | .letVal prev sub@(.runtimeCall (.numeric .sub) [.var n,.scalar 1])
      (.jp j [x] (.cases s [miss,.mk t false [y] hit] none)
      (.letVal len size@(.projField q i)
      (.letVal cond cmp@(.runtimeCall (.numeric .lt) [.var a,.var b])
      (.ifScalar (.var c) yes (.jmp label [.scalar no])) rc) rl)) rp => do
    guard (old == n && p == q && field == i && prev == a && len == b &&
      cond == c && s == x && label == j && !rp.wide && !rl.wide &&
      decide [p,old,prev,len,cond,x,y].Nodup && !jumpsTo j hit)
    let .mk empty true [] fail := miss | none
    guard (empty.toUInt64 == no && layout.wide.isEmpty && layout.rawReads.isEmpty &&
      layout.rawCounts.isEmpty && !layout.hasFloat)
    guard (!jumpsTo j fail)
    let (obs,sent) ← producer p field j 12 [(prev,.pred (.field field))] yes
    guard (fresh > max (maxVarExp hit) (maxVarExp fail) && fresh != x && fresh != y &&
      fresh != p && !expMentionsVar fresh hit && !expMentionsVar fresh fail)
    let got ← seek p field fresh t obs 16 [] hit
    let enter := AnfExp.letVal len size (.letVal cond cmp
      (.ifScalar (.var c) sent (.jmp label [.scalar no,.scalar 0])) rc) rl
    return .letVal prev sub (.jp j [x,fresh] (.cases s [miss,.mk t false [y] got] none) enter) rp
  | _ => none
end SlotIndex

mutual
/-- Schedule before liveness. In particular the temporary set consumes
    the original array, so a prior borrow of this slot cannot survive the
    transfer uncounted. A captured outer array keeps its own reference. -/
private def scheduleReads (ds : DeclLookup) (layout : FieldLayout) : AnfExp → StateM Nat AnfExp
  | .letVal v rhs k rep => do
    let body ← scheduleReads ds layout k
    let normal := AnfExp.letVal v rhs body rep
    match rhs with
    | .directCall f args =>
      let fresh ← get
      if let some scheduled := dispatchAfter? ds fresh v f args rep body then
        set (fresh + 1)
        return scheduled
      return normal
    | .atom (.scalar 0) =>
      -- Preserve the input's ownership on a zero offset. In particular,
      -- adding zero to a boxed natural needs no temporary arithmetic owner.
      if let .letVal x (.runtimeCall (.numeric op) [a,b]) rest t := body then
        if (op == .add || op == .sub) && b == .var v then
          return .letVal v rhs (.letVal x (.atom a) rest t) rep
        if op == .add && a == .var v then
          return .letVal v rhs (.letVal x (.atom b) rest t) rep
      return normal
    | .projField p i =>
      let ticket ← get
      if rep == .scannedPtr 0 then
        if let some plan := SlotIndex.forward layout p i v ticket body then
          set (ticket + 1)
          return .letVal v rhs plan rep
      if p != v then
        if let .letVal x (.arrayLen a) b t := body then
          if a == v && x != p && x != v && rep == .scannedPtr 0 && !t.wide then
            return .letVal v rhs (.letVal x (.arrayLen a) (reuseSize p i x 64 b) t) rep
        if let some (x,j,t,rest) := pullSibling p body then
          if x != v && i != j then
            return .letVal v rhs (.letVal x (.projField p j) rest t) rep
        if let some rest := firstMatch p i v body then return .letVal v rhs rest rep
      return normal
    | .arrayGet a i _ =>
      -- For a defaulting read, both sets at an invalid index are
      -- no-ops on the array. The original read still supplies its default.
      if a != v && !atomTouchesVar v i && !atomTouchesVar a i then
        let hole ← get
        let clear := fun k => AnfExp.letVal hole (.arraySetCow a i (.scalar 0)) k
        if let some rest := restoreSlot ds a i v hole none false body then
          set (hole + 1)
          return .letVal v rhs (clear rest) rep
        if let .letVal x (.arrayGet p j none) b (.scannedPtr 0) := body then
          if p == a && x != v && x != a && !atomTouchesVar x i && !atomTouchesVar x j then
            if let some rest := restoreSlot ds a i v hole (some (x,j)) false b then
              set (hole + 1)
              return .letVal v rhs (.letVal x (.arrayGet p j) (clear rest)) rep
      return normal
    | .arraySetCow a .. | .arraySwapCow a .. | .arrayPushCow a .. =>
      if let some (x,r,t,rest) := pullArrayRead a body then
        if x != v && !rhsTouchesVar v r && !rhsTouchesVar x rhs then
          return .letVal x r (.letVal v rhs rest rep) t
      return normal
    | _ => return normal
  | .ifScalar c t f => do return .ifScalar c (← scheduleReads ds layout t) (← scheduleReads ds layout f)
  | .jp j ps u b => do
    let u ← scheduleReads ds layout u
    let b ← scheduleReads ds layout b
    -- A recursive back edge cannot enter its own join. Leaving an
    -- unentered cycle in SSA makes the join parameters dominate themselves.
    unless jumpsTo j b do return b
    return (unboxJoin j ps u b).getD (.jp j ps u b)
  | .cases s as d => do
    let arms ← scheduleReadArms ds layout as
    let deflt ← match d with
      | some b => do pure (some (← scheduleReads ds layout b))
      | none => pure none
    return .cases s arms deflt
  | e => pure e
private def scheduleReadArms (ds : DeclLookup) (layout : FieldLayout) : List AnfAlt → StateM Nat (List AnfAlt)
  | [] => pure []
  | .mk tag sc vs b :: rest => do
    return .mk tag sc vs (← scheduleReads ds layout b) :: (← scheduleReadArms ds layout rest)
end

mutual
/-- Sufficient fuel for the elaborator. Both entering a match and
advancing to the next alternative consume fuel. An arm needs one spare
step because a reuse rewrite can insert a dropReuse on a missing path. -/
def elabDepth : AnfExp → Nat
  | .letVal _ _ b _ | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b =>
    elabDepth b + 1
  | .jp _ _ a b | .ifScalar _ a b => max (elabDepth a) (elabDepth b) + 1
  | .cases _ as d =>
    max (armsDepth as) (match d with | some b => elabDepth b | none => 0) + 1
  | _ => 1

def armsDepth : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ _ b :: as => max (elabDepth b + 1) (armsDepth as) + 1
end

/-- Compile with precise RC. Treat the caller's fuel as a lower bound so
the zero-fuel identity clause can never leave a pure suffix unelaborated. -/
def compileDeclWith (decls : DeclLookup) (d : AnfFunDecl) (fuel : Nat := 256)
    (eraseScalarRc := false) : AnfFunDecl :=
  let initOwned := d.params.filterMap fun (v, bm) =>
    match bm with | .owned => some v | .borrowed => none
  let startFresh := max d.nextFreshId (maxVarDecl d + 1)
  let layout := d.layout
  let facts := VarBits.ofList (layout.scalarParams ++ layout.wide)
  let free := VarBits.ofList ((d.params.map Prod.fst).filter facts.contains)
  let (body,startFresh) := if eraseScalarRc then (scheduleReads decls layout d.body).run startFresh
    else (d.body,startFresh)
  let budget := max fuel (elabDepth body)
  let (body', fresh') := elabLive eraseScalarRc budget decls {} free initOwned startFresh (.build body) body
  { d with body := body', nextFreshId := fresh' }

def perceusCompileDecl (ds : List AnfFunDecl) (d : AnfFunDecl) (fuel : Nat := 256)
    (eraseScalarRc := false) :=
  compileDeclWith (fun i => ds[i]?) d fuel eraseScalarRc

def compileDeclsIndexed (ds : List AnfFunDecl) (budget : AnfFunDecl → Nat) (erase : Bool) :=
  let lookup := indexDecls ds.toArray
  ds.map fun d => compileDeclWith lookup d (budget d) erase

theorem compileDeclsIndexed_eq (ds : List AnfFunDecl) (budget : AnfFunDecl → Nat) (erase : Bool) :
    compileDeclsIndexed ds budget erase =
      ds.map (fun d => perceusCompileDecl ds d (budget d) erase) := by
  unfold compileDeclsIndexed
  rw [indexDecls_eq]
  rfl

/-- Compile an entire `AnfModule` with Perceus precise RC. -/
def perceusCompileModule (m : AnfModule) (eraseScalarRc := false) : AnfModule :=
  { m with funcs := compileDeclsIndexed m.funcs (fun _ => 256) eraseScalarRc }

/-! ## 5b. Physical field layout -/

/-- Physical slot → source field. Unknown types stay in the scanned prefix. -/
def permuteCtorFields (raw : List Bool) : List Nat :=
  let ids := List.range raw.length
  let scalar := fun i : Nat => raw[i]?.getD false
  ids.filter (fun i => !scalar i) ++ ids.filter scalar

def physicalField (raw : List Bool) (src : Nat) : Nat :=
  (permuteCtorFields raw).idxOf src

def orderFields {α : Type} [Inhabited α] (raw : List Bool) (xs : List α) : List α :=
  (permuteCtorFields raw).map fun i => xs[i]!

/-! ## 6. Lowering `ANF-Perceus` to `SinterSSA` (`lowerAnfToSinterModule`) -/

/-- Runtime procedure indices in a lowered `SinterModule` (matching `Sinter.Runtime.Allocator.runtimeFuncs`):
    `0 = mach_alloc_obj`, `1 = mach_dup_local`, `2 = mach_drop_lazy`, `3 = mach_reset_obj`,
    `4 = mach_reuse_or_alloc`, `5 = mach_free_shell`, `6 = mach_drain_drops`.
    User ANF procedures start at index `runtimeBaseFuncs` (`runtimeFuncs.size` when linked,
    or `0` in standalone scalar/unboxed lowering). -/
def runtimeAllocIdx      : UInt16 := 0
def runtimeDupIdx        : UInt16 := 1
def runtimeDropIdx       : UInt16 := 2
def runtimeResetIdx      : UInt16 := 3
def runtimeReuseAllocIdx : UInt16 := 4
def runtimeFreeShellIdx  : UInt16 := 5
def runtimeDrainDropsIdx : UInt16 := 6
def runtimePromoteIdx    : UInt16 := ArrayLayout.get + 1
def runtimeSweepIdx      : UInt16 := ArrayLayout.get + 2
def runtimePerformIdx    : UInt16 := ArrayLayout.get + 3
def runtimeTransferIdx   : UInt16 := ArrayLayout.get + 4
def runtimeSatbLogIdx    : UInt16 := 20
def runtimeBarrierIdx    : UInt16 := 21
def runtimeIncinTickIdx  : UInt16 := 31
def runtimeProcessIdx    : UInt16 := ByteOp.prepare + 1

/-- Tagged scalar metadata word stored at `[clos + 8]` of a `closureObjTag` PAP heap object:
    bit 0 = 1 (unboxed scalar tag so `mach_drain_drops` skips `+8`!),
    bits [16:1] = `fIdx`, bits [32:17] = `arity`, bits [48:33] = `ncap`. -/
@[inline] def packPapMeta (fIdx arity ncap : UInt64) : UInt64 :=
  (1 : UInt64) ||| (fIdx <<< 1) ||| (arity <<< 17) ||| (ncap <<< 33)

/-- Loop-carried destination. A null cell denotes the fast entry, before
    the first allocation. The root is retained until the final hole is filled. -/
structure TmcLoop where
  selfIdx : Nat
  header : UInt16
  root : VReg
  cell : VReg
  byteOff : VReg

/-- A certified-by-construction terminal continuation with one recursive
    occurrence in a scanned field. The placeholder is an inert tagged word. -/
structure TmcSite where
  dst : AnfVar
  shell : AnfRhs
  hole : Nat
  dups : List AnfVar := []

/-- Recognize the entire linear continuation, in evaluation order. Only
    the innermost frame needs a placeholder. Later frames directly store
    the previous cell. No older intermediate can also be used farther out. -/
def tmcSite? (layout : FieldLayout) (r : AnfVar) (body : AnfExp) (inner := true) :
    Option (TmcSite × List TmcSite) :=
  match body with
  | .dup x rest => do
    guard (x != r)
    let (s, more) ← tmcSite? layout r rest inner
    return ({ s with dups := x :: s.dups }, more)
  | .letVal y rhs rest _ => do
    guard (y != r && !expMentionsVar r rest)
    let (fs, mk) ← match rhs with
      | .ctorBox t xs => some (xs, AnfRhs.ctorBox t)
      | .reuseCtor tok t xs => if tok == r then none else some (xs, AnfRhs.reuseCtor tok t)
      | _ => none
    let i := fs.findIdx (atomTouchesVar r)
    guard (i < fs.length - layout.rawCount y && atomsConsumeList r fs == 1)
    let shell := if inner then mk (fs.set i (.scalar 0)) else rhs
    let site : TmcSite := { dst := y, shell, hole := i }
    if let .ret (.var z) := rest then
      guard (y == z)
      return (site, [])
    let (next, more) ← tmcSite? layout y rest false
    return (site, next :: more)
  | _ => none

/-- Only internal edges change register class. All public, direct-call
    and heap ABIs continue to exchange the same 64-bit words. -/
private structure FloatUses where
  inputs : List AnfVar := []
  literals : List UInt64 := []

mutual
private def floatUses : AnfExp → FloatUses → FloatUses
  | .letVal _ (.prim (.fp op) a b) body _, s =>
    let next := if op == .fromUInt then
        match a with
        | .scalar n => if s.literals.length < 4 && !s.literals.contains n then
            { s with literals := n :: s.literals } else s
        | _ => s
      else { s with inputs := (if op.unary then [a] else [a,b]).filterMap atomVarOpt ++ s.inputs }
    floatUses body next
  | .letVal x (.atom (.var y)) b _, s =>
    let uses := floatUses b s
    if uses.inputs.contains x then {uses with inputs := y :: uses.inputs} else uses
  | .letVal _ _ b _, s | .dup _ b, s | .drop _ b, s | .dropReuse _ b, s
  | .reset _ _ _ _ b, s => floatUses b s
  | .jp _ _ a b, s | .ifScalar _ a b, s => floatUses b (floatUses a s)
  | .cases _ bs d, s => floatAltUses bs (match d with | some b => floatUses b s | none => s)
  | _, s => s
private def floatAltUses : List AnfAlt → FloatUses → FloatUses
  | [], s => s
  | .mk _ _ _ b :: bs, s => floatAltUses bs (floatUses b s)
end

/-- Normal heaps reserve 64 control rows of 256 bytes. The next 8 KiB
    contain immutable objects. Each domain then has a 128-byte scratch
    row (one occupancy mask and three five-word boxes) before segment 1. -/
def staticOffset (i : Nat) := 16384 + 72 * i
def frameBase : UInt32 := 24576
def frameStride : UInt32 := 40

theorem frame_bounds (d i : Nat) (hd : d < 64) (hi : i < 3) :
    let p := 8 + frameStride.toNat * i
    p / 32 = i ∧ p + 40 ≤ 128 ∧ frameBase.toNat + 128 * d + 128 ≤ 32768 := by
  change (8 + 40 * i) / 32 = i ∧ 8 + 40 * i + 40 ≤ 128 ∧ 24576 + 128 * d + 128 ≤ 32768
  omega

theorem staticOffset_bounds (i : Nat) (hi : i < 113) :
    16384 ≤ staticOffset i ∧ staticOffset i % 8 = 0 ∧
    staticOffset i + 72 = staticOffset (i+1) ∧ staticOffset (i+1) ≤ 24576 := by
  unfold staticOffset
  omega

abbrev ClosedTable := List (List UInt64 × UInt64)

def closedCapacity : Nat := 113

structure ClosedPool where
  enabled : Bool := true
  table : ClosedTable := []
  /-- A register may point to the recorded row or to the compact-heap
      fallback. Check its actual value before interning a parent. -/
  children : List (VReg × UInt64) := []

/-- Append-only storage for lowering. Keep the size in the state so that
    starting a new block never has to traverse the preceding slots. -/
structure LowerBuf (α : Type) where
  rev : List α := []
  size : Nat := 0
  length_eq : rev.length = size

namespace LowerBuf
variable {α : Type}

def ofArray (a : Array α) : LowerBuf α :=
  ⟨a.toList.reverse, a.size, by simp⟩

def push (b : LowerBuf α) (x : α) : LowerBuf α :=
  ⟨x :: b.rev, b.size + 1, by simp [b.length_eq]⟩

def finish (b : LowerBuf α) : Array α := ⟨b.rev.reverse⟩

theorem finish_push (b : LowerBuf α) (x : α) :
    (b.push x).finish = b.finish.push x := by
  apply Array.ext'
  simp [finish, push]

theorem finish_size (b : LowerBuf α) : b.finish.size = b.size := by
  change b.rev.reverse.length = b.size
  rw [List.length_reverse, b.length_eq]

end LowerBuf

/-- A scope saves only the trail length. Keep the register array unique
even for nested alternatives. Unbound variables use the reserved noReg. -/
structure Bindings where
  regs : VarCells VReg := {}
  scalars : VarBits := {}
  trail : Array (AnfVar × VReg × Bool) := #[]

namespace Bindings

def lookup (b : Bindings) (x : AnfVar) : Option VReg :=
  let r := b.regs.get x noReg
  if r == noReg then none else some r

def bind (b : Bindings) (x : AnfVar) (r : VReg) (scalar : Bool) : Bindings :=
  let prev := (x, b.regs.get x noReg, b.scalars.contains x)
  ⟨b.regs.put x r noReg, b.scalars.bind x scalar, b.trail.push prev⟩

def undo : Nat → Bindings → Bindings
  | 0, b => b
  | n+1, b =>
    match b.trail.back? with
    | none => b
    | some (x,r,sc) => undo n ⟨b.regs.put x r noReg, b.scalars.bind x sc, b.trail.pop⟩

def restore (b : Bindings) (mark : Nat) := undo (b.trail.size - mark) b

def noteScalar (b : Bindings) (v : AnfVar) :=
  if b.scalars.contains v then b else b.bind v (b.regs.get v noReg) true
end Bindings

structure LayoutIndex where
  source : FieldLayout := {}
  wide : VarBits := {}
  rawReads : VarBits := {}
  reps : VarCells SlotRep := {}
  hasFloat : Bool := false

def FieldLayout.index (l : FieldLayout) : LayoutIndex :=
  let reps := l.slots.reverse.foldl (init := ({} : VarCells SlotRep)) fun a (x,r,_) =>
    a.put x r (.scannedPtr 0)
  ⟨l,.ofList l.wide,.ofList l.rawReads,reps,l.hasFloat⟩

def LayoutIndex.rep (l : LayoutIndex) (x : AnfVar) := l.reps.get x (.scannedPtr 0)
def LayoutIndex.rawCount (l : LayoutIndex) (x : AnfVar) := (l.rep x).rawCount

def LayoutIndex.scalarParams (l : LayoutIndex) := l.source.scalarParams
def LayoutIndex.wideResult (l : LayoutIndex) := l.source.wideResult
def LayoutIndex.returns (l : LayoutIndex) := l.source.returns

/-- Observation IDs survive block layout, pruning and register allocation.
Keep this side table out of the executable slot encoding. -/
inductive LoopOrigin where
  | joinPoint (id : Nat)
  | selfTail
  | tmc
  | flatFill

abbrev LoopOrigins := List (UInt32 × LoopOrigin)

/-- SSA basic-block & linear-token lowering state for `ANF-Perceus → SinterSSA`. -/
structure LowerSt where
  regs       : Array ValTy := #[]
  blocks     : Array SinterBlock := #[]
  ops        : LowerBuf SinterSlot := ⟨[], 0, rfl⟩
  /-- Tag branch-table entries so we can relocate them during the single final traversal. -/
  argWords   : LowerBuf (VReg × Bool) := ⟨[], 0, rfl⟩
  curBlk     : UInt16 := 0
  curStart   : Nat := 0
  curParO    : UInt16 := 0
  curParC    : UInt8 := 0
  curTokP    : VReg := 0
  liveTok    : VReg := 0
  bindings   : Bindings := {}
  jpBlkMap   : List (Nat × UInt16 × List (Bool × Bool)) := []
  nextObsId  : UInt32 := 100
  loopOrigins : LoopOrigins := []
  baseFuncs  : Nat := 0
  profileHeap : Bool := false
  /-- Dominating literal registers seeded once by the optional scalar pass. -/
  scalarPool : Option (List (UInt64 × VReg)) := none
  /-- Synthesized `__sinter_apply_1(clos, arg)` dispatcher index when the module uses `.applyN`. -/
  applyFnIdx : Option UInt16 := none
  applyTwo : Option UInt16 := none
  applyThree : Option UInt16 := none
  /-- Fresh token register identifies the reset, even across shadowing and nested cases. -/
  resetFields : List (VReg × List (AnfVar × VReg) × VReg) := []
  layout     : LayoutIndex := {}
  wideArgs   : Array (List Bool) := #[]
  tmc        : Option TmcLoop := none
  decls      : Array AnfFunDecl := #[]
  tailLoop   : Option (Nat × UInt16) := none
  floatArgs  : List Nat := []
  floatConstants : List (UInt64 × VReg) := []
  closed : ClosedPool := {}
  dropFn : Option UInt16 := none
  /-- Function-entry cached `localRow = (domain & 63) << 8` when `limit ≥ 65536`, else `0`. -/
  localRowReg : Option VReg := none
  /-- SSA register identity survives shadowing. Only these edges need releases. -/
  frameBoxes : List (VReg × List UInt32) := []
  /-- Defining registers of local, unowned leaves. -/
  traced : List (AnfVar × VReg) := []
  results : List (VReg × List VReg) := []
  failure? : Option String := none
  /-- Result register to (owner, untagged length). SSA identities are
      unique across sibling scopes even when ANF names are shadowed. -/
  arrayLengths : List (VReg × VReg × VReg) := []

def LowerSt.slots (s : LowerSt) := s.ops.finish
def LowerSt.regTypes (s : LowerSt) := s.regs

def LowerSt.pushWords (s : LowerSt) (rs : List VReg) (table := false) : LowerSt :=
  {s with argWords := rs.foldl (fun b r => b.push (r, table)) s.argWords}

def LowerSt.args (s : LowerSt) (relocate : UInt16 → UInt16) : Array VReg :=
  ⟨s.argWords.rev.reverse.map fun (v, table) => if table then relocate v else v⟩

/-- Iota-strict state monad (`0` `StateT` $2^N$ beta-duplication in kernel WHNF!). -/
structure LowerM (α : Type) where
  run : LowerSt → α × LowerSt

instance : Monad LowerM where
  pure a := ⟨fun s => (a, s)⟩
  bind m f := ⟨fun s =>
    match m.run s with
    | (a, ⟨rt, bl, sl, ar, cb, cs, po, pc, tp, lt, vm, jm, no, origins, bf, profileHeap, pool, ap, a2, a3, rf, ly, wa, tc, ds, loop, fp, fc, cp, dropFn, lr, boxes, traced, results, err, lengths⟩) =>
      (f a).run ⟨rt, bl, sl, ar, cb, cs, po, pc, tp, lt, vm, jm, no, origins, bf, profileHeap, pool, ap, a2, a3, rf, ly, wa, tc, ds, loop, fp, fc, cp, dropFn, lr, boxes, traced, results, err, lengths⟩⟩

instance : MonadStateOf LowerSt LowerM where
  get := ⟨fun s => (s, s)⟩
  set s' := ⟨fun _ => ((), s')⟩
  modifyGet f := ⟨fun s =>
    match f s with
    | (a, ⟨rt, bl, sl, ar, cb, cs, po, pc, tp, lt, vm, jm, no, origins, bf, profileHeap, pool, ap, a2, a3, rf, ly, wa, tc, ds, loop, fp, fc, cp, dropFn, lr, boxes, traced, results, err, lengths⟩) =>
      (a, ⟨rt, bl, sl, ar, cb, cs, po, pc, tp, lt, vm, jm, no, origins, bf, profileHeap, pool, ap, a2, a3, rf, ly, wa, tc, ds, loop, fp, fc, cp, dropFn, lr, boxes, traced, results, err, lengths⟩)⟩

namespace LowerM

def freshVReg (ty : ValTy := .i64) : LowerM VReg := do
  let s ← get
  let r := s.regs.size.toUInt16
  set { s with regs := s.regs.push ty }
  return r

def bindAnfVar (v : AnfVar) (r : VReg) (scalar : Bool := false) : LowerM Unit :=
  modify fun s =>
    -- Scalar.fuse also binds tagged results directly, outside lowerRhs.
    let tagged := match s.ops.rev.head? with
      | some (.const64 .i64 dst w) => dst == r && isTaggedScalar w
      | some (.aluImm .or64 dst _ 1) => dst == r
      | _ => false
    let fact := s.baseFuncs >= 7 && (scalar || tagged || s.layout.wide.contains v || s.layout.rawReads.contains v)
    {s with bindings := s.bindings.bind v r fact}

private structure Scope where
  mark : Nat
  joins : List (Nat × UInt16 × List (Bool × Bool))

private def saveScope : LowerM Scope :=
  ⟨fun s => (⟨s.bindings.trail.size,s.jpBlkMap⟩, s)⟩

private def restoreScope (scope : Scope) : LowerM Unit :=
  modify fun s => {s with bindings := s.bindings.restore scope.mark, jpBlkMap := scope.joins}

def pushArgRegs (rs : List VReg) : LowerM (UInt16 × UInt8) := do
  let s ← get
  let n := rs.length
  -- Keep the projected wire fields and record rejection separately.
  -- A wrapped offset could otherwise name an earlier, valid argument row.
  let err := if n > 255 then some "SSA argument count exceeds UInt8"
    else if s.argWords.size > 65535 then some "SSA argument offset exceeds UInt16"
    else s.failure?
  set {s.pushWords rs with failure? := err}
  return (s.argWords.size.toUInt16, n.toUInt8)

def emitSlot (sl : SinterSlot) : LowerM Unit :=
  modify fun s => { s with ops := s.ops.push sl }

def emitConst (imm : UInt64) : LowerM VReg := do
  let r ← freshVReg .i64
  emitSlot (.const64 .i64 r imm)
  return r

def emitObs : LowerM Unit := do
  let s ← get
  let id := s.nextObsId
  set { s with nextObsId := id + 1 }
  emitSlot (.observePt id s.liveTok)

private def loopObs (origin : LoopOrigin) : LowerM Unit := do
  modify fun s => {s with loopOrigins := (s.nextObsId,origin) :: s.loopOrigins}
  emitObs

/-- Reserve `n` basic-block IDs up front so forward/join-point/branch targets have exact indices. -/
def allocBlockHeader (paramVars : List AnfVar) (floats : List AnfVar := []) : LowerM (UInt16 × List VReg × VReg × UInt16 × UInt8) := do
  let pRegs ← paramVars.mapM fun v => freshVReg (if floats.contains v then .f64 else .i64)
  let tokP ← freshVReg .tok
  let (pOff, pCnt) ← pushArgRegs pRegs
  let s ← get
  let blkId := s.blocks.size.toUInt16
  let placeholder : SinterBlock := { startOp := 0, endOp := 0, paramsOff := pOff, paramsCnt := pCnt, tokParam := tokP }
  set { s with blocks := s.blocks.push placeholder }
  return (blkId, pRegs, tokP, pOff, pCnt)

def startAllocatedBlock (blkId : UInt16) (paramVars : List AnfVar) (pRegs : List VReg)
    (tokP : VReg) (pOff : UInt16) (pCnt : UInt8) (known : List AnfVar := []) : LowerM Unit := do
  (paramVars.zip pRegs).forM fun (v, r) => bindAnfVar v r (known.contains v)
  modify fun s => { s with
    curBlk   := blkId
    curStart := s.ops.size
    curParO  := pOff
    curParC  := pCnt
    curTokP  := tokP
    liveTok  := tokP }

def sealAllocatedBlock (term : SinterSlot) : LowerM Unit := do
  emitSlot term
  let s ← get
  let blk : SinterBlock := {
    startOp   := s.curStart.toUInt32
    endOp     := s.ops.size.toUInt32
    paramsOff := s.curParO
    paramsCnt := s.curParC
    tokParam  := s.curTokP }
  set { s with blocks := s.blocks.set! s.curBlk.toNat blk }

def emitTag (raw : VReg) : LowerM VReg := do
  let shl ← freshVReg .i64
  let out ← freshVReg .i64
  emitSlot (.aluImm .shl64 shl raw 1)
  emitSlot (.aluImm .or64 out shl 1)
  return out

/-- Convert only at an ABI boundary. Wide fields and registers carry all
    64 bits between projections, arithmetic and subsequent constructions. -/
def resolveWord (raw : Bool) (a : AnfAtom) : LowerM VReg := do
  match a with
  | .scalar n => emitConst (if raw then n else tagScalar n)
  | .var x =>
    let s ← get
    match s.bindings.lookup x with
    | some r =>
      if s.regs[r.toNat]? == some .f64 then
        let w ← freshVReg
        emitSlot (.fpSimd Sinter.Isa.FloatSimd.FpSimdOp.i64FromBitsF64.code w r noReg noReg 0)
        if raw then return w else return ← emitTag w
      if raw == s.layout.wide.contains x then return r
      if !raw then return ← emitTag r
      let u ← freshVReg
      emitSlot (.aluImm .lshr64 u r 1)
      return u
    | none => emitConst (if raw then 0 else erasedScalarWord)

def resolveAtom := resolveWord false

private def resolveFloat (a : AnfAtom) : LowerM VReg := do
  if let .var x := a then
    let s ← get
    if let some r := s.bindings.lookup x then
      if s.regs[r.toNat]? == some .f64 then return r
  let w ← resolveWord true a
  let r ← freshVReg .f64
  emitSlot (.fpSimd Sinter.Isa.FloatSimd.FpSimdOp.f64FromBitsI64.code r w noReg noReg 0)
  return r

private def emitFloat (op : F64Prim) (a b : AnfAtom) : LowerM VReg := do
  if op == .fromUInt then
    if let .scalar n := a then
      if let some r := (← get).floatConstants.lookup n then return r
  let lhs ← if op == .fromUInt then resolveWord true a else resolveFloat a
  let rhs ← if op.unary then pure noReg else resolveFloat b
  let r ← freshVReg (if op.isComparison then .i64 else .f64)
  emitSlot (.fpSimd op.opcode.code r lhs rhs noReg 0)
  return r

private def callArgs (f : Nat) (args : List AnfAtom) : LowerM (List VReg) := do
  let mask := (← get).wideArgs[f]?.getD []
  args.zipIdx.mapM fun (a,i) => resolveWord (mask[i]?.getD false) a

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
  | .sub64  => emitSlot (.alu .sub64 raw ua ub)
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
    emitSlot (.select .i64 raw isZ ua rR)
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
  | .fp op =>
    let fromBits := Sinter.Isa.FloatSimd.FpSimdOp.f64FromBitsI64.code
    let toBits := Sinter.Isa.FloatSimd.FpSimdOp.i64FromBitsF64.code
    let a ← if op == .fromUInt then pure ua else do
      let r ← freshVReg .f64
      emitSlot (.fpSimd fromBits r ua noReg noReg 0)
      pure r
    let b ← if op.unary then pure noReg else do
      let r ← freshVReg .f64
      emitSlot (.fpSimd fromBits r ub noReg noReg 0)
      pure r
    let dst ← if op.isComparison then pure raw else freshVReg .f64
    emitSlot (.fpSimd op.opcode.code dst a b noReg 0)
    unless op.isComparison do emitSlot (.fpSimd toBits raw dst noReg noReg 0)
  return raw

def aluImm (op : AluOp) (x : VReg) (n : UInt32) : LowerM VReg := do
  let r ← freshVReg
  emitSlot (.aluImm op r x n)
  return r

private def alu (op : AluOp) (x y : VReg) : LowerM VReg := do
  let r ← freshVReg
  emitSlot (.alu op r x y)
  return r

/-- The witness is checked against the complete word. In particular zero is
    never a power of two, and the shift count never wraps modulo 64. -/
def pow2Shift? (d : UInt64) : Option Nat :=
  let k := d.toNat.log2
  if k < 64 && d.toNat == 2 ^ k then some k else none

/-- The immediate ALU sign-extends from 32 bits. Larger masks must use
    a full-width constant. Both input and output are untagged here. -/
def emitPow2 (op : AnfPrimOp) (x : VReg) (k : Nat) : LowerM VReg := do
  if op == .div then return ← aluImm .lshr64 x k.toUInt32
  let mask := (2 ^ k - 1 : Nat).toUInt64
  if k ≤ 31 then return ← aluImm .and64 x mask.toUInt32
  alu .and64 x (← emitConst mask)

/-- Arithmetic on odd scalar words. The low tag is part of the sum and
    cancels in a difference. Comparisons still return a tagged Boolean. -/
def emitTaggedPrim (op : AnfPrimOp) (ra rb : VReg) : LowerM VReg := do
  match op with
  | .add => alu .add64 (← aluImm .sub64 ra 1) rb
  | .bitAnd => alu .and64 ra rb
  | .bitOr => alu .or64 ra rb
  | .bitXor => aluImm .or64 (← alu .xor64 ra rb) 1
  | .sub =>
    let le ← freshVReg
    emitSlot (.cmp .ule false le ra rb)
    let one ← emitConst 1
    let diff ← aluImm .or64 (← alu .sub64 ra rb) 1
    let out ← freshVReg
    emitSlot (.select .i64 out le one diff)
    return out
  | .eq | .lt | .le => emitTag (← emitRawPrim op ra rb)
  | _ =>
    let ua ← aluImm .lshr64 ra 1
    let ub ← aluImm .lshr64 rb 1
    emitTag (← emitRawPrim op ua ub)

/-- Internal CFG edges carry a linear token and anonymous i64 results.
    No ANF variable is introduced for a temporary join. -/
private structure Edge where
  id : UInt16
  regs : List VReg
  tok : VReg
  off : UInt16
  cnt : UInt8

private def reserveValues (count : Nat) : LowerM Edge := do
  let (id, rs, tok, off, cnt) ← allocBlockHeader (List.range count)
  return ⟨id, rs, tok, off, cnt⟩

private def reserve (value : Bool := false) : LowerM Edge :=
  reserveValues (if value then 1 else 0)

private def enter (b : Edge) : LowerM Unit :=
  startAllocatedBlock b.id [] b.regs b.tok b.off b.cnt

private def jump (b : Edge) (args : List VReg := []) : LowerM Unit := do
  let (off, cnt) ← pushArgRegs args
  sealAllocatedBlock (.br b.id off cnt (← get).liveTok)

private def branch (cond : VReg) (yes no : Edge) : LowerM Unit := do
  sealAllocatedBlock (.brCond cond yes.id 0 0 no.id 0 0 (← get).liveTok)

private def cmp (cc : CmpCond) (x y : VReg) (is32 := false) : LowerM VReg := do
  let r ← freshVReg
  emitSlot (.cmp cc is32 r x y)
  return r

/-- A 65-bit reciprocal, split into an implicit high bit and a low
    word. Check the error bound before using it. -/
def validReciprocal (d : Nat) (m : UInt64) (k : Nat) : Bool :=
  let scale := 2^64 * (2 * 2^k)
  let product := d * (2^64 + m.toNat)
  decide (0 < d ∧ k < 64 ∧ scale ≤ product ∧ product < scale + 2 * 2^k)

def reciprocal (d : Nat) (k : Nat) : UInt64 :=
  UInt64.ofNat ((2^64 * (2 * 2^k) + d - 1) / d)

/-- Binary long division of the fractional part of the reciprocal.
    The invariant is r < d. Comparing r with d - r avoids overflowing
    at 2*r, even when the divisor has its sign bit set. -/
def reciprocalBits (d : UInt64) : Nat → UInt64 → UInt64 → UInt64
  | 0, r, q => if r == 0 then q else q + 1
  | n+1, r, q =>
    let gap := d - r
    if gap ≤ r then reciprocalBits d n (r - gap) (q + q + 1)
    else reciprocalBits d n (r + r) (q + q)

/-- Compute the same upward-rounded multiplier without constructing a
    128-bit Nat. The leading bit is implicit. The fraction is strictly
    below one for non-powers in [2^k, 2^(k+1)). -/
def wordReciprocal (d : UInt64) (k : Nat) : Option UInt64 := do
  guard (k < 64)
  let high := (1 : UInt64) <<< k.toUInt64
  guard (high < d && d - high < high)
  let r := high - (d - high)
  return reciprocalBits d 64 r 0

/-- Exact unsigned quotient or remainder by a literal. The overflow-free
    average folds in the implicit bit of the reciprocal. -/
def emitConstDiv (rem : Bool) (x : VReg) (d : UInt64) : LowerM VReg := do
  if d == 0 then return ← if rem then pure x else emitConst 0
  if let some k := pow2Shift? d then
    return ← emitPow2 (if rem then .mod else .div) x k
  let k := if 0x8000000000000000 ≤ d then 63 else d.toNat.log2
  let some m := wordReciprocal d k |
    return ← alu (if rem then .urem64 else .udiv64) x (← emitConst d)
  let mult ← emitConst m
  let lo ← freshVReg
  let hi ← freshVReg
  emitSlot (.wide .umulWide64 lo hi x mult noReg)
  let half ← aluImm .lshr64 (← alu .sub64 x hi) 1
  let q ← aluImm .lshr64 (← alu .add64 hi half) k.toUInt32
  if !rem then return q
  return ← alu .sub64 x (← alu .mul64 q (← emitConst d))

/-- Includes a let-bound constant and its aliases. SSA register definitions
    are unique even when the ANF name has been shadowed. -/
private def literal? (s : LowerSt) (a : AnfAtom) : Option UInt64 := do
  match a with
  | .scalar n => return if s.layout.wide.isEmpty then untagScalar (tagScalar n) else n
  | .var v =>
    let r ← s.bindings.lookup v
    let .const64 .i64 _ n ← s.ops.rev.find? (fun
      | .const64 .i64 dst _ => dst == r
      | _ => false) | none
    return if s.layout.wide.contains v then n else untagScalar n

/-- Arena 0 control words follow Sinter.Runtime.Allocator. -/
private def incrementCounter (zero : VReg) (off : UInt32) : LowerM Unit := do
  let old ← emitHeapLoad zero off
  emitHeapStore zero (← aluImm .add64 old 1) off

private def recordEvent (event : Runtime.Flight.Event) : LowerM Unit := do
  if (← get).profileHeap then incrementCounter (← emitConst 0) event.offset

/-- Let odd scalars bypass even the range check. Small even sentinels
    also skip all header access and runtime calls. -/
private def enterBox (v : VReg) (done : Edge) : LowerM Unit := do
  let even ← reserve
  let box ← reserve
  branch (← aluImm .and64 v 1) done even
  enter even
  branch (← cmp .ult v (← emitConst 128)) done box
  enter box

/-- Keep the immediate test in the caller. Only the even path enters
the shared retain helper, including the checks for sentinels, traced
cells, promotion, and overflow. -/
def outlinedRetain (callee : UInt16) (v : VReg) : LowerM Unit := do
  let done ← reserve
  let slow ← reserve
  branch (← aluImm .and64 v 1) done slow
  enter slow
  let _ ← emitCallSlot callee [v]
  jump done
  enter done

/-- Only expand shared RC checks near the start of an SSA row. Large
    rows already outline repetitive cleanup, so bound the additional
    code and keep the original calls once this budget is consumed. -/
private def inlineCount (s : LowerSt) : Bool :=
  s.regs.size < 1024 && !s.layout.hasFloat

/-- A middle-range count can be changed without entering the runtime.
    The guard (rc - 1) < stickyRc - 2 uses the low 32 bits. Counts 0
    and stickyRc - 1 take the cold path, preserving tracing and promotion.
    Drops with rc ≤ 1 still go to the original release helper. -/
private def localCount (retain : Bool) (callee : UInt16) (v : VReg) : LowerM Unit := do
  let done ← reserve
  enterBox v done
  let hdr ← emitHeapLoad v 0
  let hot ← reserve
  let slow ← reserve
  let below ← aluImm .sub64 hdr 1
  if retain then
    branch (← cmp .ult below (← emitConst (stickyRc - 2)) true) hot slow
  else
    branch (← cmp .ugt hdr (← emitConst 1) true) hot slow
  enter hot
  let next ← if retain then aluImm .add64 hdr 1 else pure below
  emitHeapStore v next 0
  jump done
  enter slow
  let _ ← emitCallSlot callee [v]
  jump done
  enter done

private def emitDup (v : VReg) : LowerM Unit := do
  -- The counted retain, including the overflow check, already exists
  -- in the runtime. Share it in functions with repeated RC sequences.
  if (← get).dropFn.isSome && !(← get).layout.hasFloat then
    let retain := if (← get).baseFuncs > runtimeStickyDupIdx.toNat then runtimeStickyDupIdx else runtimeDupIdx
    if inlineCount (← get) then localCount true retain v else outlinedRetain retain v
    return
  let done ← reserve
  enterBox v done
  let hdr ← emitHeapLoad v 0
  let zero ← emitConst 0
  let counted ← reserve
  let overflow ← reserve
  let inc ← reserve
  -- Match dupValFunc on the low 32 bits. Promoted headers are read-only.
  branch (← cmp .eq hdr zero true) done counted
  enter counted
  let next ← aluImm .add64 hdr 1
  branch (← cmp .eq next zero true) overflow inc
  enter overflow
  -- A carry into the tag traps before any write.
  sealAllocatedBlock (.trap 11)
  enter inc
  emitHeapStore v next 0
  if (← get).baseFuncs > runtimeStickyDupIdx.toNat then
    let promote ← reserve
    branch (← cmp .uge next (← emitConst stickyRc) true) promote done
    enter promote
    let _ ← emitCallSlot runtimePromoteIdx [v]
  jump done
  enter done

private def emitDrop (v : VReg) : LowerM Unit := do
  if let some f := (← get).dropFn then
    if inlineCount (← get) then localCount false f v
    else discard <| emitCallSlot f [v]
    return
  let done ← reserve
  enterBox v done
  let hdr ← emitHeapLoad v 0
  let one ← emitConst 1
  let dec ← reserve
  let testOne ← reserve
  let enqueue ← reserve
  -- 32-bit comparisons inspect just the RC, ignoring tag and size.
  branch (← cmp .ugt hdr one true) dec testOne
  enter dec
  emitHeapStore v (← aluImm .sub64 hdr 1) 0
  jump done
  enter testOne
  branch (← cmp .eq hdr one true) enqueue done
  enter enqueue
  let _ ← emitCallSlot runtimeDropIdx [v]
  -- The unique parent is now exactly the top work item. Drain that
  -- one item for short scanned tuples. The children remain lazy, so
  -- this cannot recurse through an arbitrarily deep structure.
  let scan ← aluImm .and64 (← aluImm .lshr64 hdr 48) 255
  let shallow ← reserve
  branch (← cmp .ult (← aluImm .sub64 scan 1) (← emitConst 3)) shallow done
  enter shallow
  let _ ← emitCallSlot runtimeDrainDropsIdx [one]
  jump done
  enter done

private def readField (sr : VReg) (v : AnfVar) (i : Nat) : LowerM VReg := do
  let r ← emitHeapLoad sr (8 * (i + 1)).toUInt32
  let l := (← get).layout
  if l.rawReads.contains v && !l.wide.contains v then emitTag r else pure r

/-- Keep the original physical index when skipping a wildcard. Test the
    elaborated continuation, including RC operations and captured join uses.
    Only loaded scanned fields need duplicates on the shared reset edge.
    Record each slot's exact loaded register inline (using `noReg` for unloaded
    wildcards or re-tagged raw reads) so duplicate binders or outer shadows
    can never spoof an unchanged field during diff-store `reuseCtor`. -/
private def loadFieldsWithOrig (sr : VReg) (vars : List AnfVar) (body : AnfExp) :
    LowerM (List VReg × List (AnfVar × VReg)) := do
  let l := (← get).layout
  let raw := l.rawReads
  let leaf := (← get).traced.any fun (_,r) => r == sr
  let mut scanned := []
  let mut orig := []
  for (v,i) in vars.zipIdx do
    if expMentionsVar v body then
      let fr ← readField sr v i
      bindAnfVar v fr leaf
      if !raw.contains v then scanned := fr :: scanned
      let retagged := raw.contains v && !l.wide.contains v
      orig := (v, if retagged then noReg else fr) :: orig
    else
      orig := (v, noReg) :: orig
  return (scanned.reverse, orig.reverse)

private def loadFields (sr : VReg) (vars : List AnfVar) (body : AnfExp) : LowerM (List VReg) := do
  return (← loadFieldsWithOrig sr vars body).1

private def emitLocalRow (zero : VReg) : LowerM VReg := do
  -- Compact single-domain heaps (`limit < 65536`, e.g. 256B/2KB unit arenas)
  -- only have Row 0 and may omit View 1 (`TmcWitness.mapInput`).
  let multi ← cmp .uge (← emitHeapLoad zero 8) (← emitConst 65536)
  let readDom ← reserve
  let single ← reserve
  let done ← reserve true
  branch multi readDom single
  enter readDom
  let domWord ← freshVReg .i64
  emitSlot (.sliceLoad .w64 true domWord 1 zero (← get).liveTok 0)
  let row ← aluImm .shl64 (← aluImm .and64 domWord 63) 8
  jump done [row]
  enter single
  jump done [zero]
  enter done
  return done.regs[0]!

private def getLocalRow (zero : VReg) : LowerM VReg := do
  match (← get).localRowReg with
  | some r => pure r
  | none =>
    if (← get).baseFuncs ≤ runtimeTransferIdx.toNat then pure zero
    else emitLocalRow zero

private def acquireHeap (ptr : VReg) (off : UInt32) : LowerM VReg := do
  let r ← freshVReg
  let t ← freshVReg .tok
  emitSlot (.atomicLoad64 r t .acquire 0 ptr (← get).liveTok off)
  modify fun s => { s with liveTok := t }
  return r

/-- Return a private, unmarked slot to the owner's active lease. The
    runtime handles remote owners, large slots and all bitmap changes. -/
private def freeLocalShell (p row : VReg) : LowerM Unit := do
  -- Procedures already sharing release code have many cold failure
  -- arms. Share the owner check and bitmap update on those arms too.
  if (← get).dropFn.isSome && (← get).tailLoop.isNone && !(← get).profileHeap then
    let _ ← emitCallSlot runtimeFreeShellIdx [p]
    return
  let localSlot ← reserve
  let check ← reserve
  let epoch ← reserve
  let inspect ← reserve
  let push ← reserve
  let slow ← reserve
  let done ← reserve
  let aligned ← alu .and64 p (← emitConst 0xffffffffffff8000)
  let seg ← freshVReg
  emitSlot (.select .i64 seg aligned aligned (← emitConst 256))
  let owner ← aluImm .shl64 (← emitHeapLoad seg 840) 8
  branch (← cmp .eq owner row) localSlot slow
  enter localSlot
  let lease ← emitHeapLoad seg 816
  let shift ← emitHeapLoad seg 784
  let base ← alu .add64 seg (← emitHeapLoad seg 808)
  let slot ← alu .lshr64 (← alu .sub64 p base) shift
  let cursor ← emitHeapLoad seg 776
  -- Cursor is a multiple of 64. The unsigned subtraction rejects
  -- both preceding words and slots at or beyond cursor + 64.
  let same ← cmp .ult (← alu .sub64 slot cursor) (← emitConst 64)
  let regular ← cmp .ult shift (← emitConst 13)
  branch (← alu .and64 same (← alu .and64 regular (← cmp .ne lease (← emitConst 0)))) check slow
  enter check
  -- Only inspect the owned and mark bits on a hit. Misses go
  -- straight to mach_free_shell, including retired-segment relinks.
  let addr ← alu .add64 seg (← aluImm .lshr64 cursor 3)
  let bit ← alu .shl64 (← emitConst 1) slot
  let owned ← emitHeapLoad addr 256
  branch (← alu .and64 bit owned) epoch slow
  enter epoch
  -- Promotion clears ownership before publication. Only a handshake
  -- enables marking. Its sequence goes odd before the phase changes,
  -- and the marker cannot pass the owner's acknowledgement here.
  let z ← emitConst 0
  let seq ← acquireHeap z 200
  let phase ← acquireHeap z 128
  branch (← alu .or64 seq phase) inspect push
  enter inspect
  branch (← alu .and64 bit (← acquireHeap addr 512)) slow push
  enter push
  if (← get).profileHeap then
    let _ ← emitCallSlot Runtime.Flight.freeIdx [shift,p]
  emitHeapStore seg (← alu .or64 lease bit) 816
  jump done
  enter slow
  let _ ← emitCallSlot runtimeFreeShellIdx [p]
  jump done
  enter done

/-- Release only a dead scanned edge. Mirror the bounded lazy worklist,
    preserving the process finalizer and the SATB barrier for traced edges. -/
private def dropField (v row : VReg) : LowerM Unit := do
  let done ← reserve
  enterBox v done
  let hdr ← emitHeapLoad v 0
  let counted ← reserve
  let traced ← reserve
  let log ← reserve
  let dec ← reserve
  let last ← reserve
  let push ← reserve
  let slow ← reserve
  let z ← emitConst 0
  let one ← emitConst 1
  branch (← cmp .eq hdr z true) traced counted
  enter traced
  branch (← acquireHeap z 128) log done
  enter log
  let _ ← emitCallSlot runtimeSatbLogIdx [v]
  jump done
  enter counted
  branch (← cmp .eq hdr one true) last dec
  enter dec
  emitHeapStore v (← aluImm .sub64 hdr 1) 0
  jump done
  enter last
  let head ← emitHeapLoad row 16
  let size ← freshVReg
  emitSlot (.viewLen size 1 (← get).liveTok)
  let room ← cmp .ult (← aluImm .add64 head (ReturnABI.dropBase / 8)) (← aluImm .lshr64 size 3)
  let inlineOk ← if (← get).baseFuncs > runtimeProcessIdx.toNat then do
      alu .and64 room (← cmp .ne hdr (← emitConst (packSplitObjHdr 1 handleObjTag 1 2)))
    else pure room
  branch inlineOk push slow
  enter push
  emitHeapStore v (← aluImm .sub64 hdr 1) 0
  let t ← freshVReg .tok
  emitSlot (.sliceStore .w64 t 1 (← aluImm .shl64 head 3) v (← get).liveTok ReturnABI.dropBase)
  modify fun s => { s with liveTok := t }
  let depth ← aluImm .add64 head 1
  emitHeapStore row depth 16
  if (← get).profileHeap then
    let _ ← emitCallSlot Runtime.Flight.queueIdx [depth]
  jump done
  enter slow
  let _ ← emitCallSlot runtimeDropIdx [v]
  jump done
  enter done

/-- Peel the explicit field drops introduced at the reset boundary. No
    read of a dead field is emitted on either shared or immortal paths. -/
private def deadFields (vars : List AnfVar) : AnfExp → List AnfVar × AnfExp
  | e@(.drop v b) =>
    if vars.contains v && !expMentionsVar v b then
      let (vs,rest) := deadFields vars b
      (v :: vs,rest)
    else ([],e)
  | e => ([],e)

private def consumeShell (sr : VReg) (vars : List AnfVar) (body : AnfExp) : LowerM AnfExp := do
  let (dead,rest) := deadFields vars body
  let live ← loadFields sr vars rest
  let z ← emitConst 0
  let row ← getLocalRow z
  let hdr ← emitHeapLoad sr 0
  let unique ← reserve
  let shared ← reserve
  let dec ← reserve
  let done ← reserve
  branch (← cmp .eq hdr (← emitConst 1) true) unique shared
  enter unique
  let raw := (← get).layout.rawReads
  for (v,i) in vars.zipIdx do
    if dead.contains v && !raw.contains v then
      dropField (← emitHeapLoad sr (8 * (i+1)).toUInt32) row
  freeLocalShell sr row
  jump done
  enter shared
  -- Retains only occur off the unique path. Keep the decrement here.
  live.forM emitDup
  branch (← cmp .eq hdr z true) done dec
  enter dec
  emitHeapStore sr (← aluImm .sub64 hdr 1) 0
  jump done
  enter done
  return rest

/-- A unique parent gives the extracted fields its own references. Only a
    shared parent needs new references for the fields. -/
private def emitReset (sr : VReg) (fields : List VReg) : LowerM (VReg × VReg) := do
  let hdr ← emitHeapLoad sr 0
  let zero ← emitConst 0
  let localRow ← getLocalRow zero
  let one ← emitConst 1
  let unique ← reserve
  let pending ← reserve
  let drain ← reserve
  let shared ← reserve
  let done ← reserve true
  branch (← cmp .eq hdr one true) unique pending
  enter pending
  let work ← emitHeapLoad localRow 16
  branch (← alu .and64 (← cmp .ugt hdr one true) (← cmp .ne work zero)) drain shared
  enter drain
  let _ ← emitCallSlot runtimeDrainDropsIdx [← emitConst 64]
  branch (← cmp .eq (← emitHeapLoad sr 0) one true) unique shared
  enter unique
  -- The linear token owns the detached shell. As for a consumed
  -- unique closure, freeShell accepts RC=1. Keep the header intact so
  -- a same-layout reuse needs no RC round trip.
  incrementCounter localRow 32
  jump done [sr]
  enter shared
  fields.forM emitDup
  -- Pending lazy work may have changed the count. Never write an
  -- immortal header, and never use the pre-drain count to decrement.
  let current ← emitHeapLoad sr 0
  let dec ← reserve
  let miss ← reserve
  branch (← cmp .eq current zero true) miss dec
  enter dec
  emitHeapStore sr (← aluImm .sub64 current 1) 0
  jump miss
  enter miss
  jump done [zero]
  enter done
  return (done.regs[0]!,hdr)

/-- Invalid counts use the allocator's existing oversized-request trap. -/
private def layoutWord (n raw : Nat) : UInt64 :=
  if raw > n || raw > 255 || n - raw > 255 then 65536
  else (packCounts (n - raw).toUInt8 raw.toUInt8).toUInt64

private def storeFields (ptr : VReg) (fields : List VReg) : LowerM Unit :=
  fields.zipIdx.forM fun (fr,i) => emitHeapStore ptr fr (8 * (i+1)).toUInt32

private def reuseHeader (tag : UInt16) (n raw : Nat) : UInt64 :=
  packSplitObjHdr 1 tag (n - raw).toUInt8 raw.toUInt8

private def unchanged (orig : List (AnfVar × VReg)) (i : Nat) (a : AnfAtom) (r : VReg) : Bool :=
  match a with
  | .var v => r != noReg && orig[i]? == some (v,r)
  | _ => false

/-- A local pop owns one slot in the segment's physical class. Charge
    it exactly once, including on a failed reuse, before installing the
    destination tag and split scan/raw counts. -/
private def installFresh (tag : UInt16) (n raw : Nat) (row seg ptr : VReg) : LowerM Unit := do
  incrementCounter row 24
  if (← get).profileHeap then
    let _ ← emitCallSlot Runtime.Flight.allocIdx
      [← emitHeapLoad seg 784, ← emitConst tag.toUInt64, ← emitConst n.toUInt64]
  emitHeapStore ptr (← emitConst (reuseHeader tag n raw)) 0

/-- Pop from the head of the same size class as mach_alloc_obj. A compact
    heap pools the first three classes at stride 64. Never speculate a
    lease load through a null head. The cursor already contains word*64.
    Only the final bit of the final word can retire this head. -/
private def emitAlloc (tag : UInt16) (n raw : Nat) : LowerM VReg := do
  let slowAlloc := emitCallSlot runtimeAllocIdx
  if n > 8 || raw > n || (← get).baseFuncs ≤ runtimeTransferIdx.toNat then
    return ← slowAlloc [← emitConst tag.toUInt64, ← emitConst (layoutWord n raw)]
  let z ← emitConst 0
  let localRow ← getLocalRow z
  let headOff ← emitConst (48 + 8 * n.log2).toUInt64
  let headOff ← if n < 4 then do
      let small ← cmp .ult (← emitHeapLoad z 8) (← emitConst 65536)
      let pooled ← emitConst 64
      let r ← freshVReg
      emitSlot (.select .i64 r small pooled headOff)
      pure r
    else pure headOff
  let head ← alu .add64 localRow headOff
  let seg ← emitHeapLoad head 0
  let inspect ← reserve
  let pop ← reserve
  let last ← reserve
  let retire ← reserve
  let install ← reserve
  let slow ← reserve
  let done ← reserve true
  branch seg inspect slow
  enter inspect
  let m ← emitHeapLoad seg 816
  branch m pop slow
  enter pop
  let bit ← alu .ctz64 m m
  let rest ← alu .blsr64 m m
  emitHeapStore seg rest 816
  let slot ← alu .or64 (← emitHeapLoad seg 776) bit
  -- All inline classes align to at most 128 bytes. Both segment bases
  -- are already aligned, so the first slot follows the 1024-byte prefix.
  -- Only the first two classes change stride on a compact heap.
  let displacement ← if n < 4 then do
      alu .shl64 slot (← emitHeapLoad seg 784)
    else aluImm .shl64 slot (4 + n.log2).toUInt32
  let ptr ← alu .add64 (← aluImm .add64 seg 1024) displacement
  branch rest install last
  enter last
  branch (← cmp .eq (← emitHeapLoad seg 768) (← emitConst 0xffffffff)) retire install
  enter retire
  emitHeapStore head (← emitHeapLoad seg 824) 0
  jump install
  enter install
  installFresh tag n raw localRow seg ptr
  jump done [ptr]
  enter slow
  let fallback ← slowAlloc [← emitConst tag.toUInt64, ← emitConst (layoutWord n raw)]
  jump done [fallback]
  enter done
  return done.regs[0]!

/-- A null ticket in a shared branch cannot use the old shell. Try a
    local lease with at least two free slots before entering the general
    allocator. The last slot can retire a page, and a compact heap pools
    the smallest classes, so both cases go to the normal slow path. -/
private def emitFreshAfterMiss (tag : UInt16) (n raw : Nat) : LowerM VReg := do
  let slowAlloc := emitCallSlot runtimeAllocIdx
  if n == 0 || n > 3 || raw > n || (← get).baseFuncs ≤ runtimeTransferIdx.toNat then
    return ← slowAlloc [← emitConst tag.toUInt64, ← emitConst (layoutWord n raw)]
  let z ← emitConst 0
  let row ← getLocalRow z
  let large ← reserve
  let inspect ← reserve
  let pop ← reserve
  let slow ← reserve
  let done ← reserve true
  branch (← cmp .ult (← emitHeapLoad z 8) (← emitConst 65536)) slow large
  enter large
  let shift := 4 + n.log2
  let seg ← emitHeapLoad row (16 + 8 * shift).toUInt32
  branch seg inspect slow
  enter inspect
  let m ← emitHeapLoad seg 816
  let rest ← alu .blsr64 m m
  branch rest pop slow
  enter pop
  let bit ← alu .ctz64 m m
  emitHeapStore seg rest 816
  let slot ← alu .or64 (← emitHeapLoad seg 776) bit
  let ptr ← alu .add64 (← aluImm .add64 seg 1024) (← aluImm .shl64 slot shift.toUInt32)
  installFresh tag n raw row seg ptr
  jump done [ptr]
  enter slow
  let fallback ← slowAlloc [← emitConst tag.toUInt64, ← emitConst (layoutWord n raw)]
  jump done [fallback]
  enter done
  return done.regs[0]!

/-- A tracked, non-null reset token already owns a detached slot of
    the credited class. Reinstall both count bytes, even on a shrink.
    Unknown or mismatched tickets from hand-written ANF still go through
    the checked helper and cannot suppress any payload stores. -/
private def emitReuse (token : VReg) (tag : UInt16) (args : List AnfAtom)
    (fields : List VReg) (raw : Nat) : LowerM VReg := do
  let n := fields.length
  if layoutWord n raw > 65535 then
    return ← emitCallSlot runtimeAllocIdx [← emitConst tag.toUInt64, ← emitConst 65536]
  -- Unary wrappers of a direct self-call can use the complete pop,
  -- including the last slot. Other misses only get the short path.
  let st ← get
  let returned := match st.ops.rev.head?, fields with
    | some (.call .i64 dst _ callee ..), [r] =>
      dst == r && st.tailLoop.any (fun (i,_) => callee.toNat == st.baseFuncs + i)
    | _,_ => false
  let (orig,hdr) := (st.resetFields.lookup token).getD ([],noReg)
  if (← get).profileHeap && hdr != noReg then
    -- Both shared and immutable parents return a null token. Count
    -- only consumed tickets, using the header captured before reset.
    let z ← emitConst 0
    let off := Runtime.Flight.Event.reuseImmutable.offset
    let immutable ← cmp .eq hdr z true
    emitHeapStore z (← alu .add64 (← emitHeapLoad z off) immutable) off
  if !sameSlabClass orig.length n then
    let ptr ← emitCallSlot runtimeReuseAllocIdx
      [token, ← emitConst tag.toUInt64, ← emitConst (layoutWord n raw)]
    storeFields ptr fields
    return ptr
  let hit ← reserve
  let slow ← reserve
  let done ← reserve true
  branch token hit slow
  enter hit
  recordEvent .reuseHits
  emitHeapStore token (← emitConst (reuseHeader tag n raw)) 0
  jump done [token]
  enter slow
  recordEvent .reuseMisses
  let ptr ← if returned && raw == 0 then emitAlloc tag n raw else emitFreshAfterMiss tag n raw
  let indexed := (args.zip fields).zipIdx
  indexed.forM fun ((a,r),i) => do
    if unchanged orig i a r then emitHeapStore ptr r (8 * (i+1)).toUInt32
  jump done [ptr]
  enter done
  let dst := done.regs[0]!
  indexed.forM fun ((a,r),i) => do
    unless unchanged orig i a r do emitHeapStore dst r (8 * (i+1)).toUInt32
  return dst

/-- #tooth. Cross-tag and layout changes, shadowing and reordered fields. -/
theorem tooth_reuseHeader :
    let h := packSplitObjHdr 1 7 2 1
    let fs := [(1,9),(2,10)]
    h == reuseHeader 7 3 1 && h != reuseHeader 8 3 1 && h != reuseHeader 7 3 2 &&
      unchanged fs 0 (.var 1) 9 && !unchanged fs 0 (.var 1) 11 &&
      !unchanged fs 1 (.var 1) 9 := by decide +kernel

/-- Only literal scalar words and earlier interned children qualify.
    VRegs identify definitions even when ANF names are shadowed. -/
private def closedWords (xs : List AnfAtom) (regs : List VReg) (scan : Nat)
    (pool : ClosedPool) : Option (List UInt64) :=
  (xs.zip regs).zipIdx.mapM fun ((x,r),i) =>
    match x with
    | .scalar v => some (if i < scan then tagScalar v else v)
    | .var _ => if i < scan then pool.children.lookup r else none

private inductive ClosedKind where
  | ctor
  | magnitude
  | array (size : VReg)
  | bytes (size : VReg) (length : UInt64)

/-- Publish the header last. Do not overwrite an occupied row, including
    a row left by a different image in the same arena. A compact heap
    has no alignment gap and always uses the ordinary allocator. -/
private def emitClosed? (tag : UInt16) (raw : Nat) (xs : List AnfAtom)
    (regs : List VReg) (kind : ClosedKind := .ctor) : LowerM (Option VReg) := do
  if xs.isEmpty || xs.length > 8 || raw > xs.length ||
      (← get).baseFuncs ≤ runtimeTransferIdx.toNat then return none
  let pool := (← get).closed
  if !pool.enabled then return none
  let scan := xs.length - raw
  let some words := closedWords xs regs scan pool | return none
  -- Array headers have no fixed scan count. Size and capacity are raw
  -- prefix words, never tagged elements or candidate child references.
  let (hdr,payload,fields) ← match kind with
    | .ctor => do
      if tag >= arrayObjTag then return none
      pure (packSplitObjHdr 0 tag scan.toUInt8 raw.toUInt8, words, regs)
    | .magnitude => pure (packObjHdr 0 bigNatObjTag 0, words, regs)
    | .array n => do
      if xs.length > 6 then return none
      let size := xs.length.toUInt64
      pure (packObjHdr 0 arrayObjTag 0, size :: size :: words, n :: n :: regs)
    | .bytes n len => do
      -- A row has room for two length words and six raw words. Keep
      -- the exact byte count in both the comparison key and the header.
      if xs.length > 6 then return none
      pure (packObjHdr 0 byteArrayTag 0, len :: len :: words, n :: n :: regs)
  let key := hdr :: payload
  let address ← match pool.table.lookup key with
    | some p => pure p
    | none => do
      let i := pool.table.length
      if i ≥ closedCapacity then pure 0 else do
        let p := (staticOffset i).toUInt64
        modify fun s => { s with closed := { pool with table := (key,p) :: pool.table } }
        pure p
  if address == 0 then return none
  let check ← reserve
  let init ← reserve
  let occupied ← reserve
  let hit ← reserve
  let slow ← reserve
  let done ← reserve true
  let z ← emitConst 0
  let limit ← emitHeapLoad z 8
  let size ← freshVReg
  emitSlot (.viewLen size 0 (← get).liveTok)
  let normal ← alu .and64 (← cmp .uge limit (← emitConst 65536)) (← cmp .ule limit size)
  let ok ← ((xs.zip regs).zip words).foldlM (init := normal) fun acc ((a,r),w) => do
    match a with
    | .scalar _ => pure acc
    | .var _ => alu .and64 acc (← cmp .eq r (← emitConst w))
  branch ok check slow
  enter check
  let ptr ← emitConst address
  let header ← emitConst hdr
  let old ← emitHeapLoad ptr 0
  branch old occupied init
  enter init
  storeFields ptr fields
  emitHeapStore ptr header 0
  jump hit
  enter occupied
  let same ← fields.zipIdx.foldlM (init := (← cmp .eq old header)) fun acc (r,i) => do
    let field ← emitHeapLoad ptr (8 * (i+1)).toUInt32
    alu .and64 acc (← cmp .eq field r)
  branch same hit slow
  enter hit
  jump done [ptr]
  enter slow
  let fresh ← match kind with
    | .magnitude => emitCallSlot NumLayout.alloc [regs[0]!]
    | .array n => emitCallSlot ArrayLayout.alloc [n]
    | .bytes n _ => emitCallSlot ByteOp.reserve.idx [n]
    | .ctor => do emitCallSlot runtimeAllocIdx [← emitConst tag.toUInt64, ← emitConst (layoutWord xs.length raw)]
  storeFields fresh fields
  jump done [fresh]
  enter done
  let result := done.regs[0]!
  modify fun s => { s with closed := { s.closed with children := (result,address) :: s.closed.children } }
  return some result

private def numericFallback (retains : List AnfVar) (slow : UInt16) (rs : List VReg) : LowerM VReg := do
  for v in retains do
    if !(← get).bindings.scalars.contains v then emitDup (← resolveAtom (.var v))
  emitCallSlot slow rs

/-- Compute the candidate without touching memory. For add the tagged sum
    fits in 64 bits, and bit 63 decides promotion. A product needs both halves.
    The single branch takes the common edge straight to the value join. -/
private def emitNumeric (op : NumOp) (args : List AnfAtom)
    (retains : List AnfVar := []) : LowerM VReg := do
  if args.length != op.arity then return ← emitCallSlot noReg []
  let rs ← args.zipIdx.mapM fun (a,i) =>
    resolveWord (op == .fromWord || (op == .mulModBarrett && i >= 2)) a
  let a := rs[0]!
  let b := rs[1]?.getD a
  let linked := (← get).baseFuncs >= NumLayout.count
  let slow := if linked then NumLayout.index op else noReg
  -- A successful tagged edge cannot observe a retain on either
  -- operand. Preserve order and multiplicity on every runtime edge.
  let fallback : Unit → LowerM VReg := fun _ => numericFallback retains slow rs
  let both ← aluImm .and64 (← if a == b then pure a else alu .and64 a b) 1
  let (val, ok) ← match op with
    | .add => do
      let sum ← emitTaggedPrim .add a b
      pure (sum, ← alu .and64 both (← cmp .sge sum (← emitConst 0)))
    | .sub => do
      let diff ← aluImm .add64 (← alu .sub64 a b) 1
      let out ← freshVReg
      emitSlot (.select .i64 out (← cmp .slt diff (← emitConst 0)) (← emitConst 1) diff)
      pure (out,both)
    | .mul => do
      let lo ← freshVReg
      let hi ← freshVReg
      emitSlot (.wide .umulWide64 lo hi (← aluImm .lshr64 a 1) (← aluImm .lshr64 b 1) noReg)
      let overflow ← alu .or64 hi (← aluImm .lshr64 lo 62)
      pure (← emitTag lo, ← alu .and64 both (← cmp .eq overflow (← emitConst 0)))
    | .addMod => do
      -- Each tagged natural has at most 62 payload bits. The sum fits
      -- in an unsigned word even when it would normally need boxing.
      -- A nonzero small literal modulus makes the result immediate.
      let [_,_,.scalar d] := args | return ← fallback ()
      if d == 0 || args.any (fun x => match x with
          | .scalar n => n ≥ 2^62
          | .var _ => false) then return ← fallback ()
      let sum ← emitTaggedPrim .add a b
      let value ← emitConstDiv true (← aluImm .lshr64 sum 1) d
      pure (← emitTag value,both)
    | .mulModBarrett => do
      -- The low k bits of a product depend only on the low k bits
      -- of the low word. A residue below 2^62 needs no allocation.
      -- Keep the consuming runtime call for either boxed operand.
      let [_,_,.scalar m,.scalar _,.scalar _] := args | return ← fallback ()
      let some k := pow2Shift? m | return ← fallback ()
      if k > 62 then return ← fallback ()
      let lo ← alu .mul64 (← aluImm .lshr64 a 1) (← aluImm .lshr64 b 1)
      pure (← emitTag (← emitPow2 .mod lo k),both)
    | .div | .mod => do
      if let some (AnfAtom.scalar d) := args[1]? then
        if d < 2^62 then
          let q ← emitConstDiv (op == .mod) (← aluImm .lshr64 a 1) d
          pure (← emitTag q,both)
        else
          pure (← emitTaggedPrim (if op == .div then .div else .mod) a b,both)
      else
        pure (← emitTaggedPrim (if op == .div then .div else .mod) a b,both)
    | .eq | .ieq => do pure (← emitTaggedPrim .eq a b,both)
    | .lt => do pure (← emitTaggedPrim .lt a b,both)
    | .le => do pure (← emitTaggedPrim .le a b,both)
    | .band => do pure (← emitTaggedPrim .bitAnd a b,both)
    | .bor => do pure (← emitTaggedPrim .bitOr a b,both)
    | .bxor => do pure (← emitTaggedPrim .bitXor a b,both)
    | .shl => do
      let x ← aluImm .lshr64 a 1
      let n ← aluImm .lshr64 b 1
      let room ← alu .lshr64 (← emitConst 0x3fffffffffffffff) n
      let fits ← alu .and64 (← cmp .ult n (← emitConst 62)) (← cmp .ule x room)
      pure (← emitTag (← alu .shl64 x n), ← alu .and64 both (← alu .or64 fits (← cmp .eq x (← emitConst 0))))
    | .shr => do
      let out ← freshVReg
      emitSlot (.select .i64 out (← cmp .ult b (← emitConst 125)) (← emitTaggedPrim .lshr a b) (← emitConst 1))
      pure (out,both)
    | .fromWord => do pure (← emitTag a, ← cmp .ult a (← emitConst (2^62)))
    | .low => do pure (← aluImm .lshr64 a 1,both)
    | .intOfNat => do pure (a, ← alu .and64 both (← cmp .ult a (← emitConst (2^62))))
    | .negSucc => do
      -- -(2*n+1) is the tag of -(n+1), including the negative endpoint.
      pure (← alu .sub64 (← emitConst 0) a,
        ← alu .and64 both (← cmp .ult a (← emitConst (2^62))))
    | .neg => do
      pure (← alu .sub64 (← emitConst 2) a,
        ← alu .and64 both (← cmp .ne a (← emitConst 0xc000000000000001)))
    | .abs => do
      -- The magnitude of the minimum SmallInt still fits SmallNat.
      let out ← freshVReg
      emitSlot (.select .i64 out (← cmp .slt a (← emitConst 0))
        (← alu .sub64 (← emitConst 2) a) a)
      pure (out,both)
    | .imul => do
      -- Bias the two odd words into [0,2^32). Each decoded operand is
      -- then in [-2^30,2^30), so even their largest product fits.
      let bias ← emitConst (2^31)
      let x ← alu .add64 a bias
      let y ← alu .add64 b bias
      let fits ← cmp .ult (← alu .or64 x y) (← emitConst (2^32))
      let prod ← alu .mul64 (← aluImm .ashr64 a 1) (← aluImm .sub64 b 1)
      pure (← aluImm .add64 prod 1, ← alu .and64 both fits)
    | .iadd | .isub => do
      let w ← if op == .iadd then emitTaggedPrim .add a b else aluImm .add64 (← alu .sub64 a b) 1
      let off ← alu .add64 w (← emitConst (2^62))
      pure (w, ← alu .and64 both (← cmp .sge off (← emitConst 0)))
    | .ilt | .ile => do pure (← emitTag (← cmp (if op == .ilt then .slt else .sle) a b),both)
    | _ => return ← fallback ()
  let cold ← reserve
  let done ← reserve true
  let (off,cnt) ← pushArgRegs [val]
  sealAllocatedBlock (.brCond ok done.id off cnt cold.id 0 0 (← get).liveTok)
  enter cold
  if linked then jump done [← fallback ()] else sealAllocatedBlock (.trap 13)
  enter done
  return done.regs[0]!

private def emitLiteral (n : Nat) : LowerM VReg := do
  if n < 2^62 then return ← emitConst (tagScalar n.toUInt64)
  if (← get).baseFuncs < NumLayout.count then return ← emitCallSlot noReg []
  let ds := Runtime.BigNat.digits n
  let len ← emitConst ds.length.toUInt64
  -- Length, capacity, then at most six limbs fit in one constant row.
  -- Never overwrite a row populated by another module in the same heap.
  if ds.length ≤ 6 then
    let fields := ds.length.toUInt64 :: ds.length.toUInt64 :: ds
    let regs ← ds.mapM emitConst
    if let some p ← emitClosed? bigNatObjTag fields.length (fields.map AnfAtom.scalar)
        (len :: len :: regs) .magnitude then return p
  let p ← emitCallSlot NumLayout.alloc [len]
  ds.zipIdx.forM fun (d,i) => do
    emitHeapStore p (← emitConst d) (ArrayLayout.dataOff + (8*i).toUInt32)
  emitHeapStore p len ArrayLayout.sizeOff
  return p

/-- All runtimeCall arguments are owned. The stored value moves into
    the scanned slot. Release the input cell only after securing its result. -/
private def emitRef (op : RefOp) (args : List VReg) : LowerM VReg := do
  let unit ← emitConst erasedScalarWord
  let zero ← emitConst 0
  if let (.ptrEq, [a,b]) := (op,args) then
    let eq ← emitTag (← cmp .eq a b)
    let _ ← emitCallSlot runtimeDropIdx [a]
    let _ ← emitCallSlot runtimeDropIdx [b]
    return eq
  let (cell,new) ← match op, args with
    | .new, [v] => do pure (← emitAlloc refObjTag 1 0, v)
    | .take, [r] | .get, [r] => pure (r,zero)
    | .set, [r,v] | .put, [r,v] | .swap, [r,v] => pure (r,v)
    | _, _ => return ← emitCallSlot noReg []
  let old ← if op == .new then pure zero else emitHeapLoad cell 8
  if op != .new then
    let valid ← reserve
    let invalid ← reserve
    branch (← cmp (if op == .put then .eq else .ne) old zero) valid invalid
    enter invalid
    sealAllocatedBlock (.trap 12)
    enter valid
  -- Log the old edge before releasing its owner. A last release
  -- would otherwise look like a traced RC-zero object to the marker.
  let barrier := op != .new && (← get).baseFuncs > runtimeBarrierIdx.toNat
  let write (v : VReg) : LowerM Unit := do
    if barrier then
      discard <| emitCallSlot runtimeBarrierIdx [← aluImm .add64 cell 8,v]
    else emitHeapStore cell v 8
  for step in op.steps.reverse do
    match step with
    | .retain => emitDup old
    | .release => discard <| emitCallSlot runtimeDropIdx [old]
    | .store => write new
    | .clear => write zero
  if op == .new then return cell
  let _ ← emitCallSlot runtimeDropIdx [cell]
  if (op == .set || op == .swap || op == .put) && (← get).baseFuncs > runtimeStickyDupIdx.toNat then
    let done ← reserve
    enterBox new done
    let _ ← emitCallSlot runtimeIncinTickIdx [← aluImm .add64 cell refTickTag.toUInt32]
    jump done
    enter done
  return if op == .set || op == .put then unit else old

private def emitProcess (op : ProcessOp) (args : List VReg) : LowerM VReg := do
  if (← get).baseFuncs ≤ runtimeProcessIdx.toNat || args.length > 2 then
    return ← emitCallSlot noReg []
  -- The pure lowering must reject every process operation before
  -- inspecting the selector, including when that selector is symbolic.
  if let .traceIfShared := op then
    let [label,val] := args | return ← emitCallSlot noReg []
    let done ← reserve
    let shared ← reserve
    enterBox val done
    branch (← cmp .eq (← emitHeapLoad val 0) (← emitConst 1) true) done shared
    enter shared
    let _ ← emitCallSlot runtimeProcessIdx
      [← emitConst ProcessOp.write.selector,← emitConst (tagScalar 2),label]
    jump done
    enter done
    emitDrop label
    return val
  let z ← emitConst erasedScalarWord
  let v ← emitCallSlot runtimeProcessIdx
    [← emitConst op.selector, args.headD z, args[1]?.getD z]
  for a in args do
    let _ ← emitCallSlot runtimeDropIdx [a]
  if !op.fallible then return v
  let ok ← cmp .ne v (← emitConst 0)
  let tag ← alu .sub64 z ok
  let box ← emitCallSlot runtimeAllocIdx [tag, z]
  let payload ← freshVReg
  emitSlot (.select .i64 payload ok v z)
  emitHeapStore box payload 8
  return box

/-- A large Nat is a pointer. It exceeds every arena capacity, so force
    the ordinary out-of-range edge instead of shifting its address. -/
private def resolveIndex (a : AnfAtom) : LowerM VReg := do
  let raw ← resolveWord true a
  if let .var v := a then
    let s ← get
    if !s.layout.wide.contains v && !s.bindings.scalars.contains v then
      let i ← freshVReg
      let odd ← aluImm .and64 (← resolveAtom a) 1
      emitSlot (.select .i64 i odd raw (← emitConst 0xffffffffffffffff))
      return i
  return raw

private def requireBound (ok : VReg) (code : UInt32 := 11) : LowerM Unit := do
  let valid ← reserve
  let fail ← reserve
  branch ok valid fail
  enter fail
  sealAllocatedBlock (.trap code)
  enter valid

/-- For packed bytes, both the slow and fast edges use byte counts. -/
private def writeByte (op : ByteOp) (a i v : VReg) : LowerM VReg := do
  let push := op != .set
  let fast ← reserve
  let slow ← reserve
  let done ← reserve true
  let limit ← emitHeapLoad a (if push then ArrayLayout.capOff else ArrayLayout.sizeOff)
  let fits ← cmp .ult i limit
  let unique ← cmp .eq (← emitHeapLoad a 0) (← emitConst 1) true
  let writable ← alu .and64 fits unique
  -- A single ASCII byte is already its complete UTF-8 encoding.
  let fastOK ← if op == .pushChar then
      alu .and64 writable (← cmp .ult v (← emitConst 128))
    else pure writable
  branch fastOK fast slow
  enter fast
  let addr ← alu .add64 a i
  let out ← freshVReg .tok
  emitSlot (.sliceStore .w8 out 0 addr v (← get).liveTok ArrayLayout.dataOff)
  modify fun s => {s with liveTok := out}
  if push then emitHeapStore a (← aluImm .add64 i 1) ArrayLayout.sizeOff
  jump done [a]
  enter slow
  let result ← emitCallSlot op.idx (if push then [a,v] else [a,i,v])
  jump done [result]
  enter done
  return done.regs[0]!

/-- Pop owns the source. Prepare preserves snapshots and transfers all
    slots to a unique buffer. Log the removed edge before shortening the
    scan range, then release its reference exactly once. -/
private def emitArrayPop (a : VReg) : LowerM VReg := do
  let nonempty ← reserve
  let empty ← reserve
  let log ← reserve
  let shrink ← reserve
  let done ← reserve true
  let n ← emitHeapLoad a ArrayLayout.sizeOff
  branch n nonempty empty
  enter empty
  jump done [a]
  enter nonempty
  let z ← emitConst 0
  let dst ← emitCallSlot ArrayLayout.prepare [a,z]
  let len ← aluImm .sub64 n 1
  let slot ← alu .add64 dst (← aluImm .shl64 len 3)
  let last ← emitHeapLoad slot ArrayLayout.dataOff
  branch (← acquireHeap z 128) log shrink
  enter log
  let _ ← emitCallSlot runtimeSatbLogIdx [last]
  jump shrink
  enter shrink
  emitHeapStore dst len ArrayLayout.sizeOff
  emitDrop last
  jump done [dst]
  enter done
  return done.regs[0]!

open Sinter.Isa.FloatSimd in
private def emitScalarFp (fp : ScalarFp) (args : List AnfAtom) (raw : Bool) : LowerM VReg := do
  if args.length != fp.arity then return ← emitCallSlot noReg []
  let xs ← args.mapM fun a => do
    if fp == .demote || fp == .fma64 then return ← resolveFloat a
    let w ← resolveWord true a
    let x ← freshVReg .f32
    emitSlot (.fpSimd FpSimdOp.f32FromBitsI32.code x w noReg noReg 0)
    return x
  let double := fp == .promote || fp == .fma64
  let v ← freshVReg (if fp.comparison then .i64 else if double then .f64 else .f32)
  emitSlot (.fpSimd fp.opcode.code v (xs.headD noReg) (xs[1]?.getD noReg) (xs[2]?.getD noReg) 0)
  if fp.comparison then return ← if raw then pure v else emitTag v
  if double then return v
  let w ← freshVReg .i64
  emitSlot (.fpSimd FpSimdOp.i32FromBitsF32.code w v noReg noReg 0)
  if raw then return w else emitTag w

private def emitRuntimeCall (op : RuntimeOp) (args : List AnfAtom) (rawResult := false) : LowerM VReg := do
  match op with
  | .atomicLoadU64 | .atomicStoreU64 | .atomicCasU64 | .atomicFetchAddU64 | .atomicFetchOrU64 | .atomicFenceSeqCst =>
    let words ← args.mapM (resolveWord true)
    let t ← freshVReg .tok
    let k := (← get).liveTok
    let out ← match op, words with
      | .atomicLoadU64, [i] => do
        let d ← freshVReg .i64
        emitSlot (.atomicLoad64 d t .acquire 0 i k 0)
        pure d
      | .atomicStoreU64, [i,x] => do
        emitSlot (.atomicStore64 t .release 0 i x k 0)
        pure x
      | .atomicCasU64, [i,x,y] => do
        let d ← freshVReg .i64
        emitSlot (.atomicCas64 d t .acqRel 0 i x y k 0)
        pure d
      | .atomicFetchAddU64, [i,x] | .atomicFetchOrU64, [i,x] => do
        let d ← freshVReg .i64
        emitSlot (.atomicRmw64 (if op == .atomicFetchAddU64 then .add64 else .or64) d t .acqRel 0 i x k 0)
        pure d
      | .atomicFenceSeqCst, [x] => do
        emitSlot (.atomicFence t .seqCst k)
        pure x
      | _, _ => emitCallSlot noReg []
    modify fun s => { s with liveTok := t }
    return out
  | _ => pure ()
  if let .scalarFp fp := op then return ← emitScalarFp fp args rawResult
  if let .numeric num := op then return ← emitNumeric num args
  if let .natLiteral n := op then return ← emitLiteral n
  if (← get).baseFuncs <= runtimeTransferIdx.toNat then return ← emitCallSlot noReg []
  match op, args with
  | .arrayPop, [a] => emitArrayPop (← resolveAtom a)
  | .ref what, xs => emitRef what (← xs.mapM resolveAtom)
  | .process what, xs => emitProcess what (← xs.mapM resolveAtom)
  | .objectTag, [a] =>
    -- The scalar representation already is the tagged constructor index.
    -- Never issue a heap load on this path.
    let v ← resolveAtom a
    let small ← reserve
    let box ← reserve
    let done ← reserve true
    branch (← aluImm .and64 v 1) small box
    enter small
    jump done [v]
    enter box
    let tag ← aluImm .and64 (← aluImm .lshr64 (← emitHeapLoad v 0) 32) 0xffff
    jump done [← emitTag tag]
    enter done
    return done.regs[0]!
  | .bytes b, xs =>
    let mask := b.abi.2
    if (← get).baseFuncs <= ByteOp.prepare.toNat || xs.length != mask.length then
      return ← emitCallSlot noReg []
    let regs ← (mask.zip xs).mapM fun (raw,a) => if raw then resolveIndex a else resolveAtom a
    if let [a,v] := regs then
      if b == .push || b == .pushChar then
        return ← writeByte b a (← emitHeapLoad a ArrayLayout.sizeOff) v
    if let (.set, [a,i,v]) := (b,regs) then return ← writeByte b a i v
    -- Keep the same unsigned bound and trap code as ByteOp.get. The
    -- scaled heap address only exists on the success edge.
    if let (.get, [a,i]) := (b,regs) then
      let read ← reserve
      let fail ← reserve
      branch (← cmp .ult i (← emitHeapLoad a ArrayLayout.sizeOff)) read fail
      enter fail
      sealAllocatedBlock (.trap 11)
      enter read
      let addr ← alu .add64 a i
      let byte ← freshVReg
      emitSlot (.sliceLoad .w8 true byte 0 addr (← get).liveTok ArrayLayout.dataOff)
      if rawResult then return byte else return ← emitTag byte
    let result ← emitCallSlot b.idx regs
    if b.scalar then emitTag result else pure result
  | .literal bs, [] =>
    if (← get).baseFuncs <= ByteOp.prepare.toNat then return ← emitCallSlot noReg []
    let n ← emitConst bs.length.toUInt64
    -- Nonempty byte literals and their enclosing constructor trees can
    -- share the same immutable rows. Leave empty builders unique.
    let packed := fun (rest : List UInt8) =>
      (rest.take 8).foldr (fun b (w : UInt64) => b.toUInt64 ||| (w <<< 8)) 0
    let offsets := List.range ((bs.length + 7) / 8)
    if !bs.isEmpty && bs.length ≤ 48 && (← get).closed.enabled then
      let words := offsets.map fun i => packed (bs.drop (8*i))
      let regs ← words.mapM emitConst
      if let some p ← emitClosed? byteArrayTag words.length (words.map AnfAtom.scalar)
          regs (.bytes n bs.length.toUInt64) then return p
    -- Header, length and capacity already occupy three words of a
    -- four-word slab. Use its last word for the first bytes of an
    -- empty builder, avoiding a grow and a release on the first push.
    let cap ← if bs.isEmpty then emitConst 8 else pure n
    let p ← emitCallSlot ByteOp.reserve.idx [cap]
    -- Allocations round the backing store to whole words. Only the last
    -- store can touch padding, never another allocation.
    let _ ← offsets.foldlM (init := bs) fun rest i => do
      emitHeapStore p (← emitConst (packed rest)) (ArrayLayout.dataOff + (8*i).toUInt32)
      pure (rest.drop 8)
    emitHeapStore p n ArrayLayout.sizeOff
    return p
  | .promoteShared, [a] => emitCallSlot runtimePromoteIdx [← resolveAtom a]
  | .sendLinear, [src,dst,payload] =>
    emitCallSlot runtimeTransferIdx
      [← emitConst 0, ← resolveWord true src, ← resolveWord true dst, ← resolveAtom payload]
  | .recvLinear, [dst] =>
    let z ← emitConst 0
    emitCallSlot runtimeTransferIdx [← emitConst 1, z, ← resolveWord true dst, z]
  | .perform, [id,fiber,gen,arg] =>
    emitTag (← emitCallSlot runtimePerformIdx (← [id,fiber,gen,arg].mapM (resolveWord true)))
  | _, _ =>
    -- Malformed hand-written ANF cannot turn into a valid call.
    emitCallSlot noReg []

/-- An incomplete runtime must fail module validation, even when the user
    happens to have a function with the same index and arity. -/
private def arrayCall (idx : UInt16) (args : List VReg) : LowerM VReg := do
  emitCallSlot (if (← get).baseFuncs > ArrayLayout.get.toNat then idx else 0xffff) args

private def arraySlot (a i : VReg) : LowerM VReg :=
  do alu .add64 a (← aluImm .shl64 i 3)

/-- Only form an element address on the in-bounds edge. The cold edge
    either produces the resolved default or preserves the runtime trap. -/
private def readArray (a i : VReg) (fallback : Option UInt64) : LowerM VReg := do
  if (← get).baseFuncs ≤ ArrayLayout.get.toNat then
    return ← arrayCall ArrayLayout.get [a,i]
  let read ← reserve
  let invalid ← reserve
  branch (← cmp .ult i (← emitHeapLoad a ArrayLayout.sizeOff)) read invalid
  enter invalid
  let join ← match fallback with
    | none => do sealAllocatedBlock (.trap 11); pure none
    | some v => do
      let done ← reserve true
      jump done [← emitConst (tagScalar v)]
      pure (some done)
  enter read
  let x ← emitHeapLoad (← arraySlot a i) ArrayLayout.dataOff
  if let some done := join then
    jump done [x]
    enter done
    return done.regs[0]!
  return x

/-- Fuse an owned read with the immediately following clear. The partial
    read still traps before any write. A unique buffer transfers its edge,
    including the collector barrier. Shared and immutable buffers keep
    the old element and use the usual copy-on-write implementation. -/
private def takeSlot (a i : VReg) (fallback : Option UInt64) : LowerM (VReg × VReg) := do
  let read ← reserve
  let invalid ← reserve
  let done ← reserveValues 2
  branch (← cmp .ult i (← emitHeapLoad a ArrayLayout.sizeOff)) read invalid
  enter invalid
  match fallback with
  | none => sealAllocatedBlock (.trap 11)
  | some v => jump done [← emitConst (tagScalar v),a]
  enter read
  let slot ← arraySlot a i
  let x ← emitHeapLoad slot ArrayLayout.dataOff
  let empty ← emitConst (tagScalar 0)
  let unique ← reserve
  let log ← reserve
  let clear ← reserve
  let shared ← reserve
  branch (← cmp .eq (← emitHeapLoad a 0) (← emitConst 1) true) unique shared
  enter unique
  branch (← acquireHeap (← emitConst 0) 128) log clear
  enter log
  let _ ← emitCallSlot runtimeSatbLogIdx [x]
  jump clear
  enter clear
  recordEvent .cowInPlace
  emitHeapStore slot empty ArrayLayout.dataOff
  jump done [x,a]
  enter shared
  emitDup x
  jump done [x,← arrayCall ArrayLayout.set [a,i,empty]]
  enter done
  return (done.regs[0]!,done.regs[1]!)

/-- Match the exact scan and raw counts and RC = 1. Refuse reserved
    runtime tags, including handles, references and variable-size arrays. -/
private def exactScanned (hdr : VReg) (n : UInt8) : LowerM VReg := do
  let layout ← cmp .eq (← alu .and64 hdr (← emitConst 0xffff0000ffffffff))
    (← emitConst (packSplitObjHdr 1 0 n 0))
  let tag ← aluImm .and64 (← aluImm .lshr64 hdr 32) 65535
  alu .and64 layout (← cmp .ult tag (← emitConst handleObjTag.toUInt64))

/-- In a loop clearing array slots, a nested product of immediate leaves
    can be retired directly. Check the complete chain before freeing
    either shell. Other layouts, aliases and collection states take the
    original release path. The shell primitive retains all domain and
    lease checks, including profiling on the instrumented path. -/
private def discardSlot (v : VReg) : LowerM Unit := do
  let slow ← reserve
  let done ← reserve
  let child ← reserve
  let leaves ← reserve
  let release ← reserve
  enterBox v done
  let z ← emitConst 0
  let h ← emitHeapLoad v 0
  let epoch ← acquireHeap z 200
  let inactive ← cmp .eq (← alu .or64 epoch (← acquireHeap z 128)) z
  branch (← alu .and64 inactive (← exactScanned h 1)) child slow
  enter child
  let p ← emitHeapLoad v 8
  enterBox p slow
  branch (← exactScanned (← emitHeapLoad p 0) 2) leaves slow
  enter leaves
  let items ← alu .and64 (← emitHeapLoad p 8) (← emitHeapLoad p 16)
  branch (← aluImm .and64 items 1) release slow
  enter release
  let row ← getLocalRow z
  freeLocalShell p row
  freeLocalShell v row
  jump done
  enter slow
  emitDrop v
  jump done
  enter done

/-- The slow path handles aliasing, invalid indices and consumption of a
    rejected value. A valid unique swap transfers the two references. -/
private def updateArray (swap : Bool) (a i x : VReg) (bounded := false) (clear := false) : LowerM VReg := do
  let op := if swap then ArrayLayout.swap else ArrayLayout.set
  let fast ← reserve
  let slow ← reserve
  let done ← reserve true
  let unique := do cmp .eq (← emitHeapLoad a 0) (← emitConst 1) true
  if bounded && !swap then branch (← unique) fast slow
  else
    let n ← emitHeapLoad a ArrayLayout.sizeOff
    let valid ← cmp .ult i n
    let valid ← if swap then do alu .and64 valid (← cmp .ult x n) else pure valid
    branch (← alu .and64 valid (← unique)) fast slow
  enter fast
  recordEvent .cowInPlace
  let pi ← arraySlot a i
  let old ← emitHeapLoad pi ArrayLayout.dataOff
  if swap then
    let pj ← arraySlot a x
    let other ← emitHeapLoad pj ArrayLayout.dataOff
    emitHeapStore pj old ArrayLayout.dataOff
    emitHeapStore pi other ArrayLayout.dataOff
  else
    emitHeapStore pi x ArrayLayout.dataOff
    if clear && (← get).tailLoop.isSome && (← get).baseFuncs > runtimeSatbLogIdx.toNat then
      discardSlot old
    else emitDrop old
  jump done [a]
  enter slow
  jump done [← arrayCall op [a,i,x]]
  enter done
  return done.regs[0]!

/-- The caller supplies an index dominated by a strict length guard.
    Exclusivity still decides between the store and the COW runtime. -/
def setInBounds (a i x : VReg) := updateArray false a i x true

def flatSlot (a i : VReg) (stride : Nat) : LowerM VReg := do
  let offset ← match stride with
    | 1 => aluImm .shl64 i 3
    | 2 => aluImm .shl64 i 4
    | 4 => aluImm .shl64 i 5
    | 8 => aluImm .shl64 i 6
    | _ => alu .mul64 i (← emitConst (8 * stride).toUInt64)
  alu .add64 a offset

private def flatAlloc (stride : Nat) (cap : VReg) : LowerM VReg := do
  -- Bound the product before scaling. The allocator independently checks
  -- the physical word count against the actual arena limit.
  if stride > 1 then
    requireBound (← cmp .ule cap (← emitConst (0x1fffffffffffffff / stride.toUInt64))) 10
  let words ← if stride == 1 then pure cap else alu .mul64 cap (← emitConst stride.toUInt64)
  let a ← arrayCall ArrayLayout.alloc [words]
  emitHeapStore a (← emitConst (rawArrayHeader stride)) 0
  if stride > 1 then emitHeapStore a cap ArrayLayout.capOff
  return a

private def flatDisp (field : Nat) := ArrayLayout.dataOff + (8 * field).toUInt32

private def storeFlat (base : VReg) (vs : List VReg) : LowerM Unit :=
  vs.zipIdx.forM fun (v,j) => emitHeapStore base v (flatDisp j)

private def swapFlatWords (stride : Nat) (p q : VReg) : LowerM Unit := do
  for j in [:stride] do
    let u ← emitHeapLoad p (flatDisp j)
    let v ← emitHeapLoad q (flatDisp j)
    emitHeapStore p v (flatDisp j)
    emitHeapStore q u (flatDisp j)

/-- Shared arrays are prepared before any payload access. A failed set
    or swap keeps its input, matching mach_array_set and mach_array_swap. -/
private def updateFlat (stride : Nat) (op : FlatOp) (a i : VReg) (vs : List VReg) :
    LowerM VReg := do
  let push := op == .push
  let swap := op == .swap
  let done ← reserve true
  let n ← emitHeapLoad a ArrayLayout.sizeOff
  if !push then
    let valid ← cmp .ult i n
    let valid ← if swap then do alu .and64 valid (← cmp .ult vs[0]! n) else pure valid
    let check ← reserve
    let skip ← reserve
    branch valid check skip
    enter skip
    jump done [a]
    enter check
  let slow ← reserve
  let fast ← reserve
  let write ← reserve true
  let unique ← cmp .eq (← emitHeapLoad a 0) (← emitConst 1) true
  let ok ← if push then do
      alu .and64 unique (← cmp .ult n (← emitHeapLoad a ArrayLayout.capOff))
    else pure unique
  branch ok fast slow
  enter fast
  recordEvent .cowInPlace
  jump write [a]
  enter slow
  jump write [← arrayCall ArrayLayout.prepare [a,← emitConst (if push then 1 else 0)]]
  enter write
  let dst := write.regs[0]!
  let p ← flatSlot dst (if push then n else i) stride
  if swap then
    let q ← flatSlot dst vs[0]! stride
    swapFlatWords stride p q
  else
    storeFlat p vs
    if push then emitHeapStore dst (← aluImm .add64 n 1) ArrayLayout.sizeOff
  jump done [dst]
  enter done
  return done.regs[0]!

private def lowerFlat (stride : Nat) (op : FlatOp) (args : List AnfAtom) (wide : Bool) :
    LowerM VReg := do
  if stride == 0 || stride > 8 then return ← emitCallSlot noReg []
  match op, args with
  | .reserve, [n] => flatAlloc stride (← resolveIndex n)
  | .literal, xs =>
    if xs.length % stride != 0 then return ← emitCallSlot noReg []
    let n ← emitConst (xs.length / stride).toUInt64
    let a ← flatAlloc stride n
    storeFlat a (← xs.mapM (resolveWord true))
    emitHeapStore a n ArrayLayout.sizeOff
    return a
  | .replicate, count :: xs =>
    if xs.length != stride then return ← emitCallSlot noReg []
    let n ← resolveIndex count
    let vs ← xs.mapM (resolveWord true)
    let a ← flatAlloc stride n
    let loop ← reserve true
    let fill ← reserve
    let done ← reserve
    jump loop [← emitConst 0]
    enter loop
    loopObs .flatFill
    let i := loop.regs[0]!
    branch (← cmp .ult i n) fill done
    enter fill
    storeFlat (← flatSlot a i stride) vs
    jump loop [← aluImm .add64 i 1]
    enter done
    emitHeapStore a n ArrayLayout.sizeOff
    return a
  | .read field fallback, [arr,idx] =>
    if field >= stride then return ← emitCallSlot noReg []
    let a ← resolveAtom arr
    let i ← resolveIndex idx
    let valid ← cmp .ult i (← emitHeapLoad a ArrayLayout.sizeOff)
    let load := fun _ : Unit => do
      let x ← emitHeapLoad (← flatSlot a i stride) (flatDisp field)
      if wide then pure x else emitTag x
    if let some d := fallback then
      let read ← reserve
      let miss ← reserve
      let done ← reserve true
      branch valid read miss
      enter miss
      jump done [← emitConst (if wide then d else tagScalar d)]
      enter read
      jump done [← load ()]
      enter done
      return done.regs[0]!
    requireBound valid
    load ()
  | .set, a :: i :: xs =>
    if xs.length != stride then return ← emitCallSlot noReg []
    updateFlat stride op (← resolveAtom a) (← resolveIndex i) (← xs.mapM (resolveWord true))
  | .push, a :: xs =>
    if xs.length != stride then return ← emitCallSlot noReg []
    updateFlat stride op (← resolveAtom a) noReg (← xs.mapM (resolveWord true))
  | .swap, [a,i,j] =>
    updateFlat stride op (← resolveAtom a) (← resolveIndex i) [← resolveIndex j]
  | _, _ => emitCallSlot noReg []

/-- All adjacent projections from one immutable row share the same
    checked address. Stop at any other binding, including a rebinding of
    an operand, so a mutation or an alternate path cannot bypass a test. -/
private def rowReads (stride : Nat) (a i : AnfAtom) : AnfExp → List (AnfVar × Nat) × AnfExp
  | e@(.letVal v (.runtimeCall (.flat w (.read col none)) [b,j]) rest _) =>
    if w == stride && col < w && a == b && i == j && a != .var v && i != .var v then
      let (fields,tail) := rowReads stride a i rest
      ((v,col)::fields,tail)
    else ([],e)
  | e => ([],e)

private def lowerRow (stride : Nat) (arr idx : AnfAtom) (fields : List (AnfVar × Nat)) :
    LowerM Unit := do
  let a ← resolveAtom arr
  let i ← resolveIndex idx
  requireBound (← cmp .ult i (← emitHeapLoad a ArrayLayout.sizeOff))
  let base ← flatSlot a i stride
  for (v,col) in fields do
    let x ← emitHeapLoad base (flatDisp col)
    let r ← if (← get).layout.wide.contains v then pure x else emitTag x
    bindAnfVar v r true

private def needsWord (layout : LayoutIndex) : AnfAtom → Bool
  | .var v => layout.wide.contains v
  | .scalar n => n >= 0x8000000000000000

/-- A PAP is a scanned object. Its generic argument and result slots can
    carry small tagged literals or an owned box with a single raw field. -/
private def boxWord (r : VReg) : LowerM VReg := do
  let ptr ← emitAlloc 0 1 1
  emitHeapStore ptr r 8
  return ptr

/-- The array and the replaced cell must both be exclusive. Holding an
    array alias keeps all of its elements live, even at element RC one.
    The payload and index have already been evaluated before either store. -/
private def setRawWord (a i value : VReg) : LowerM VReg := do
  let read ← reserve
  let check ← reserve
  let write ← reserve
  let slow ← reserve
  let done ← reserve true
  let valid ← cmp .ult i (← emitHeapLoad a ArrayLayout.sizeOff)
  let unique ← cmp .eq (← emitHeapLoad a 0) (← emitConst 1) true
  branch (← alu .and64 valid unique) read slow
  enter read
  let old ← emitHeapLoad (← arraySlot a i) ArrayLayout.dataOff
  branch (← aluImm .and64 old 1) slow check
  enter check
  branch (← cmp .eq (← emitHeapLoad old 0) (← emitConst (reuseHeader 0 1 1))) write slow
  enter write
  recordEvent .cowInPlace
  emitHeapStore old value 8
  jump done [a]
  enter slow
  jump done [← arrayCall ArrayLayout.set [a,i,← boxWord value]]
  enter done
  return done.regs[0]!

/-- A loop may keep a small Nat in a raw register. Its closure slot still
expects a tagged Nat. Only a source word or a literal too large for the
tagged representation needs a separate box. -/
def papBoxed (layout : LayoutIndex) : AnfAtom → Bool
  | .var v => (layout.rep v).wide
  | a => needsWord layout a

def papWord (a : AnfAtom) : LowerM VReg := do
  if papBoxed (← get).layout a then boxWord (← resolveWord true a)
  else resolveAtom a

private def takeWord (v : VReg) : LowerM VReg := do
  let scalar ← reserve
  let box ← reserve
  let done ← reserve true
  branch (← aluImm .and64 v 1) scalar box
  enter scalar
  jump done [← aluImm .lshr64 v 1]
  enter box
  let r ← emitHeapLoad v 8
  let _ ← emitCallSlot runtimeDropIdx [v]
  jump done [r]
  enter done
  return done.regs[0]!

/-- Snapshot before even a post-call release of borrowed arguments.
    Only the corresponding arm can claim a saved word. Inactive lanes
    are opaque bits, never interpreted as references. -/
private def saveResults (primary : VReg) (shape : ResultShape) : LowerM Unit := do
  let z ← emitConst 0
  let regs ← (List.range shape.words).mapM fun i => do
    let r ← freshVReg
    emitSlot (.sliceLoad .w64 true r 1 z (← get).liveTok (ReturnABI.offset i))
    return r
  let payload := if shape.tagged then regs else primary :: regs
  modify fun s => { s with results := (primary,payload) :: s.results }

private def publishResults (fields : List AnfAtom) (raw : Nat) : LowerM VReg := do
  let scan := fields.length - raw
  let words ← fields.zipIdx.mapM fun (a,i) => resolveWord (i >= scan) a
  if !words.tail.isEmpty then
    -- Never let a masked write in an undersized host view alias the
    -- domain ID. The allocator checks the remaining stack independently.
    let size ← freshVReg
    emitSlot (.viewLen size 1 (← get).liveTok)
    let ok ← reserve
    let short ← reserve
    branch (← cmp .uge size (← emitConst (8 * words.length).toUInt64)) ok short
    enter short
    sealAllocatedBlock (.trap 12)
    enter ok
    let z ← emitConst 0
    for (r,i) in words.tail.zipIdx do
      let tok ← freshVReg .tok
      emitSlot (.sliceStore .w64 tok 1 z r (← get).liveTok (ReturnABI.offset i))
      modify fun s => { s with liveTok := tok }
  return words.head!

mutual
/-- A local owner must reach a release on every path. A reader may
    project the object or inspect its tag but cannot retain it, alias it,
    transfer it to a join or store it. Treat shadowing conservatively.
    Called on RC ANF, where taking ownership of a borrow needs a dup. -/
private def localUses (x : AnfVar) (owner : Bool) (callOK : Nat → List AnfAtom → Bool) :
    AnfExp → Bool
  | .letVal y rhs b _ =>
    y != x && (!rhsTouchesVar x rhs || (match rhs with
      | .projField .. | .runtimeCall .objectTag _ => true
      | .directCall f args => callOK f args
      | _ => false)) && localUses x owner callOK b
  | .drop v b =>
    if v == x then owner && !expMentionsVar x b else localUses x owner callOK b
  | .dup v b | .dropReuse v b => v != x && localUses x owner callOK b
  | .reset r v _ vs b => x != r && x != v && !vs.contains x && localUses x owner callOK b
  | .ifScalar a t f => !atomTouchesVar x a && localUses x owner callOK t && localUses x owner callOK f
  | .cases _ as d => localArms x owner callOK as && (match d with
      | none => true | some b => localUses x owner callOK b)
  | .jp _ ps j b => !owner && !ps.contains x && localUses x false callOK j && localUses x false callOK b
  | .jmp _ args | .tailCall _ args => !owner && !args.any (atomTouchesVar x)
  | .ret a => !owner && !atomTouchesVar x a

private def localArms (x : AnfVar) (owner : Bool) (callOK : Nat → List AnfAtom → Bool) :
    List AnfAlt → Bool
  | [] => true
  | .mk _ _ vs b :: as =>
    !vs.contains x && localUses x owner callOK b && localArms x owner callOK as
end

/-- Borrow mode by itself permits a callee to duplicate and return its
    argument. Inspect every actual/formal pair and the reader body too.
    Unknown calls and transitive forwarding fail closed. -/
def frameEligible (ds : Array AnfFunDecl) (x : AnfVar) (rhs : AnfRhs) (body : AnfExp) : Bool :=
  let size := match rhs with
    | .ctorBox tag fs => if tag < handleObjTag then fs.length else 0
    | .mkPap _ _ fs => fs.length + 1
    | _ => 0
  size > 0 && size ≤ 4 && localUses x true (fun f args =>
    ds[f]?.any fun d => args.length == d.params.length && (d.params.zip args).all fun ((p,mode),a) =>
      !atomTouchesVar x a || (mode == .borrowed && !d.layout.wide.contains p &&
        localUses p false (fun _ _ => false) d.body)) body

/-! The grade calculation lives at the ANF boundary, below the Core
    passes which use it to prove the credit rules. Only a known scalar
    field can be forgotten without releasing a child. In particular a
    borrowed buffer is still a pointer and must not pass this gate. -/
namespace Trace

open Sinter.Core

private def demand (used : Bool) : FIPGrade := if used then .lin else .zero

mutual
/-- A local reader can inspect the tag and project fields. Reject every
    publication, reset, captured join and call with a live continuation.
    A call can run another mutator allocation with its own root map. -/
private def uses (rc : Bool) (x : AnfVar) : AnfExp → FIPGrade
  | .letVal y r b _ =>
    if x == y then .bot else
    let read := rhsTouchesVar x r
    match r with
    | .projField .. | .runtimeCall .objectTag _ => (demand read).add (uses rc x b)
    | .directCall .. | .dispatch .. | .applyN .. | .runtimeCall (.process _) _ =>
      if read || uses false x b != .zero then .bot else .zero
    | _ => if read then .bot else uses rc x b
  | .dup v b | .drop v b => (demand (rc && x == v)).add (uses rc x b)
  | .reset t v _ ys b =>
    if x == t || x == v || ys.contains x then .bot else uses rc x b
  | .dropReuse t b => if x == t then .bot else uses rc x b
  | .ifScalar c l r =>
    if atomTouchesVar x c then .bot else (uses rc x l).add (uses rc x r)
  | .cases v as d =>
    (demand (v == x)).add ((arms rc x as).add (match d with
      | none => .zero | some b => uses rc x b))
  | e => if expMentionsVar x e then .bot else .zero

private def arms (rc : Bool) (x : AnfVar) : List AnfAlt → FIPGrade
  | [] => .zero
  | .mk _ _ ps b :: rest =>
    if ps.contains x then .bot else (uses rc x b).add (arms rc x rest)
end

/-- RC operations count towards the cost of sharing. After selection
    they disappear, so they contribute nothing to safepoint liveness. -/
def grade (x : AnfVar) (b : AnfExp) : FIPGrade := uses true x b

def eligible (scalars : VarBits) (x : AnfVar) (r : AnfRhs) (b : AnfExp) : Bool :=
  match r with
  | .ctorBox tag fs =>
    tag < handleObjTag && !fs.isEmpty && fs.length ≤ 6 &&
    fs.all (fun | .scalar _ => true | .var v => scalars.contains v) &&
    grade x b == .omega
  | _ => false

/-- Match the defining register as well as the source name. Sibling
    alternatives restore their own bindings and cannot inherit a root. -/
def known (s : LowerSt) (x : AnfVar) : Bool :=
  (s.bindings.lookup x).any fun r => s.traced.contains (x,r)

/-- Only the slow edge is a safepoint. A second live predecessor would
    exceed the one-root ABI, so keep the new allocation counted there. -/
private def roots (s : LowerSt) (b : AnfExp) : List VReg :=
  s.traced.filterMap fun (x,r) =>
    if s.bindings.lookup x == some r && uses false x b != .zero then some r else none

def plan (s : LowerSt) (x : AnfVar) (r : AnfRhs) (b : AnfExp) : Option VReg := do
  guard (s.baseFuncs > runtimeIncinTickIdx.toNat && !s.profileHeap && s.tmc.isNone &&
    s.closed.enabled && eligible s.bindings.scalars x r b)
  match roots s b with
  | [] => return noReg
  | [p] => return p
  | _ => none

end Trace

/-- The lease consists of contiguous, unowned 64-byte slots. Even a
    virgin allocation publishes only the final header, with zero RC.
    The slow edge hands the collector the sole possible live root. -/
private def traceBox (dst : AnfVar) (tag : UInt16) (raw : Nat) (regs : List VReg)
    (root : VReg) : LowerM VReg := do
  let z ← emitConst 0
  let row ← getLocalRow z
  let head ← emitHeapLoad row 240
  let limit ← emitHeapLoad row 248
  let bump ← reserve
  let refill ← reserve
  let done ← reserve true
  branch (← cmp .ult head limit) bump refill
  enter bump
  emitHeapStore row (← aluImm .add64 head 64) 240
  jump done [head]
  enter refill
  jump done [← emitCallSlot runtimeIncinTickIdx [if root == noReg then z else root]]
  enter done
  let p := done.regs[0]!
  incrementCounter row 24
  storeFields p regs
  emitHeapStore p (← emitConst (packSplitObjHdr 0 tag (regs.length - raw).toUInt8 raw.toUInt8)) 0
  modify fun s => {s with traced := (dst,p) :: s.traced}
  return p

private def frameRow (row : VReg) : LowerM VReg := do
  aluImm .add64 (← aluImm .lshr64 row 1) frameBase

/-- Reserve a scratch slot until the lexical owner's last use. A mask
    allows non-LIFO last uses and nested calls. Short views and exhausted
    frames use the normal counted allocator. Only the owner writes the
    mask, and the collector reads it at the parked-domain snapshot. -/
private def frameBox (tag : UInt16) (raw : Nat) (xs : List AnfAtom) (regs : List VReg) :
    LowerM VReg := do
  let n := regs.length
  let scan := n - raw
  let check ← reserve
  let install ← reserve
  let slow ← reserve
  let done ← reserve true
  let z ← emitConst 0
  let limit ← emitHeapLoad z 8
  let size ← freshVReg
  emitSlot (.viewLen size 0 (← get).liveTok)
  let normal ← alu .and64 (← cmp .uge limit (← emitConst 65536)) (← cmp .ule limit size)
  branch normal check slow
  enter check
  let base ← frameRow (← getLocalRow z)
  let used ← emitHeapLoad base 0
  let free ← aluImm .and64 (← aluImm .xor64 used 7) 7
  branch free install slow
  enter install
  let i ← alu .ctz64 free free
  let ptr ← alu .add64 (← aluImm .add64 base 8) (← alu .mul64 i (← emitConst frameStride.toUInt64))
  emitHeapStore ptr (← emitConst (packSplitObjHdr 0 tag scan.toUInt8 raw.toUInt8)) 0
  emitHeapStore base (← alu .or64 used (← alu .shl64 (← emitConst 1) i)) 0
  jump done [ptr]
  enter slow
  jump done [← emitCallSlot runtimeAllocIdx [← emitConst tag.toUInt64, ← emitConst (layoutWord n raw)]]
  enter done
  let p := done.regs[0]!
  storeFields p regs
  let st ← get
  let edges := (xs.take scan).zipIdx.filterMap fun (a,j) =>
    -- papWord also boxes wide *literals*, which own an ordinary edge.
    let boxed := tag == closureObjTag && papBoxed st.layout a
    let counted := match a with
      | .var v => !st.bindings.scalars.contains v
      | _ => false
    if counted || boxed then some (8 * (j+1)).toUInt32 else none
  modify fun s => { s with frameBoxes := (p,edges) :: s.frameBoxes }
  return p

private def releaseFrame (p : VReg) (edges : List UInt32) : LowerM Unit := do
  let here ← reserve
  let slow ← reserve
  let done ← reserve
  let z ← emitConst 0
  branch (← cmp .eq (← emitHeapLoad p 0) z true) here slow
  enter here
  let row ← getLocalRow z
  for off in edges do dropField (← emitHeapLoad p off) row
  let base ← frameRow row
  -- Relative slot starts 8, 48 and 88 have distinct bits 5..6.
  let i ← aluImm .lshr64 (← alu .sub64 p base) 5
  let bit ← alu .shl64 (← emitConst 1) i
  emitHeapStore base (← alu .xor64 (← emitHeapLoad base 0) bit) 0
  jump done
  enter slow
  emitDrop p
  jump done
  enter done

private def invalidResult (msg : String) : LowerM VReg := do
  modify fun st => {st with failure? := some msg}
  return noReg

def lowerRhs (hasRuntime : Bool) (rhs : AnfRhs) (dst : AnfVar := 0)
    (privateShell : Bool := false) (storage : Option SlotRep := none)
    (traceRoot : Option VReg := none) : LowerM VReg := do
  let layout := (← get).layout
  let rep := storage.getD (layout.rep dst)
  let wide := rep.wide
  match rhs with
  | .runtimeCall (.flat stride op) args => lowerFlat stride op args wide
  | .runtimeCall op args => emitRuntimeCall op args wide
  | .atom a => resolveWord wide a
  | .prim op a b =>
    if let .fp fp := op then
      if hasRuntime && (wide || fp.isComparison) then
        let r ← emitFloat fp a b
        if fp.isComparison && !wide then return ← emitTag r
        return r
    -- UInt64.ofNat is a wide add-zero. Keep the high bit when
    -- materializing literals, including those later used as divisors.
    if op == .bitOr && b == .scalar 0 then return ← resolveWord wide a
    if wide && op == .add && b == .scalar 0 then return ← resolveWord true a
    if op == .div || op == .mod then
      if let some d := literal? (← get) b then
        let x ← if let some n := literal? (← get) a then emitConst n else resolveWord true a
        let raw ← emitConstDiv (op == .mod) x d
        if wide then return raw else return ← emitTag raw
    -- Narrow induction variables in mixed loops stay tagged. Adding
    -- 2*n preserves the low tag and the same modulo-2^63 payload.
    if !wide && op == .add && !needsWord layout a && !layout.wide.isEmpty then
      if let .scalar n := b then
        if n < 0x40000000 then return ← aluImm .add64 (← resolveAtom a) (2*n).toUInt32
      if !needsWord layout b then return ← emitTaggedPrim op (← resolveAtom a) (← resolveAtom b)
    if !layout.wide.isEmpty then
      let raw ← emitRawPrim op (← resolveWord true a) (← resolveWord true b)
      if wide then return raw else return ← emitTag raw
    emitTaggedPrim op (← resolveAtom a) (← resolveAtom b)
  | .ctorBox tag fields | .reuseCtor _ tag fields =>
    let raw := layout.rawCount dst
    let scan := fields.length - raw
    let fRegs ← fields.zipIdx.mapM fun (a,i) => resolveWord (i >= scan) a
    if !hasRuntime then return ← emitConst (tagScalar tag.toUInt64)
    if let .reuseCtor reuseVar .. := rhs then
      return ← emitReuse (← resolveAtom (.var reuseVar)) tag fields fRegs raw
    if let some root := traceRoot then
      return ← traceBox dst tag raw fRegs root
    if rep == .localScratchPtr && raw ≤ fields.length then return ← frameBox tag raw fields fRegs
    if !privateShell then
      if let some ptr ← emitClosed? tag raw fields fRegs then return ptr
    let ptr ← emitAlloc tag fields.length raw
    storeFields ptr fRegs
    return ptr
  | .projField obj idx =>
    let objR ← resolveAtom (.var obj)
    readField objR dst idx
  | .returnFields t xs =>
    let some shape := layout.returns | return ← invalidResult "invalid multi-result signature or read"
    let some arm := shape.arms.find? (·.tag == t) | return ← invalidResult "invalid multi-result signature or read"
    if arm.size != xs.length || xs.isEmpty || shape.words > ReturnABI.width then return ← invalidResult "invalid multi-result signature or read"
    publishResults (if shape.tagged then .scalar t.toUInt64 :: xs else xs) arm.raw
  | .readResult obj i raw =>
    let st ← get
    let some p := st.bindings.lookup obj | return ← invalidResult "invalid multi-result signature or read"
    let some idx := i | return p
    let some vs := st.results.lookup p | return ← invalidResult "invalid multi-result signature or read"
    let some r := vs[idx]? | return ← invalidResult "invalid multi-result signature or read"
    if raw && !wide then return ← emitTag r
    return r
  | .papData .. | .dispatch .. => return ← invalidResult "unexpanded closure dispatch"
  | .directCall fIdx args =>
    let aRegs ← callArgs fIdx args
    let base := (← get).baseFuncs
    let primary ← emitCallSlot (base + fIdx).toUInt16 aRegs
    if let some shape := (← get).decls[fIdx]?.bind (·.signature.returns) then
      saveResults primary shape
    return primary
  | .mkPap fIdx arity captured =>
    if hasRuntime then
      let cRegs ← captured.mapM papWord
      let metaWord := packPapMeta fIdx.toUInt64 arity.toUInt64 cRegs.length.toUInt64
      if rep == .localScratchPtr then
        return ← frameBox closureObjTag 0 (.scalar 0 :: captured) ((← emitConst metaWord) :: cRegs)
      let ptrR ← emitAlloc closureObjTag (cRegs.length + 1) 0
      let metaR ← emitConst metaWord
      emitHeapStore ptrR metaR 8
      (List.range cRegs.length).forM fun i =>
        emitHeapStore ptrR cRegs[i]! ((8 * (i + 2)).toUInt32)
      return ptrR
    else
      emitConst erasedScalarWord
  | .applyN clos args =>
    recordEvent .applyN
    let aRegs ← args.mapM (if hasRuntime then papWord else resolveAtom)
    let closR ← resolveAtom clos
    let st ← get
    let multi := match aRegs.length with
      | 2 => st.applyTwo
      | 3 => st.applyThree
      | _ => none
    let result ← match multi, st.applyFnIdx with
      | some f, _ => emitCallSlot f (closR :: aRegs)
      | none, some applyIdx =>
        aRegs.foldlM (fun curClos argR => emitCallSlot applyIdx [curClos, argR]) closR
      | _, _ => pure closR
    if hasRuntime && wide then takeWord result else pure result
  | .mkArray elems =>
    let n ← emitConst elems.length.toUInt64
    let regs ← elems.mapM resolveAtom
    if let some ptr ← emitClosed? arrayObjTag 0 elems regs (.array n) then return ptr
    let ptr ← arrayCall ArrayLayout.alloc [n]
    regs.zipIdx.forM fun (r,i) =>
      emitHeapStore ptr r (ArrayLayout.dataOff + (8*i).toUInt32)
    emitHeapStore ptr n ArrayLayout.sizeOff
    return ptr
  | .arrayReserve cap => arrayCall ArrayLayout.alloc [← resolveIndex cap]
  | .arrayReplicate count val =>
    arrayCall ArrayLayout.replicate [← resolveIndex count, ← resolveAtom val]
  | .arrayLen arr =>
    let owner ← resolveAtom (.var arr)
    let n ← emitHeapLoad owner ArrayLayout.sizeOff
    let r ← if wide then pure n else emitTag n
    modify fun s => {s with arrayLengths := (r,owner,n) :: s.arrayLengths}
    return r
  | .arrayGet arr idx fallback =>
    readArray (← resolveAtom (.var arr)) (← resolveIndex idx) fallback
  | .arraySetCow arr idx val =>
    updateArray false (← resolveAtom (.var arr)) (← resolveIndex idx) (← resolveAtom val) false (val matches .scalar _)
  | .arrayPushCow arr val =>
    arrayCall ArrayLayout.push [← resolveAtom (.var arr), ← resolveAtom val]
  | .arraySwapCow arr i j =>
    updateArray true (← resolveAtom (.var arr)) (← resolveIndex i) (← resolveIndex j)

/-- A local lowering pass may emit a pure scalar prefix and supply an already
decoded condition when its remaining expression starts with an ifScalar. -/
abbrev PrefixLowering := AnfExp → LowerM (AnfExp × Option VReg)
def noFusion : PrefixLowering := fun e => pure (e, none)

/-- The reset performs the field loads. An intervening drop of a
shadowed name must still resolve to its outer register. -/
private def afterShadowDrops (vars : List AnfVar) : AnfExp → AnfExp
  | .drop x b => if vars.contains x then afterShadowDrops vars b else .drop x b
  | b => b

private def bindArmFields (hasRuntime : Bool) (sr : VReg) (isSc : Bool)
    (vars : List AnfVar) (body : AnfExp) : LowerM Unit := do
  if isSc then return
  if hasRuntime then
    if let .reset _ scrut n dsts _ := afterShadowDrops vars body then
      let src := (← get).bindings.lookup scrut
      if dsts == vars && n == vars.length && src == some sr then return
  let _ ← loadFields sr vars body

/-- An immediate comparison in a mixed-width function must see all
    64 input bits. Only drop the tagged binding when neither arm uses it. -/
def comparePrefix (rawInputs : Bool) : PrefixLowering := fun e => do
  if let .letVal x (.prim op a b) (.ifScalar (.var c) t f) _ := e then
    if let .fp fp := op then
      if rawInputs && x == c && fp.isComparison && !expMentionsVar x t && !expMentionsVar x f then
        return (.ifScalar (.var c) t f, some (← emitFloat fp a b))
    if x == c && (op == .eq || op == .lt || op == .le) &&
        !expMentionsVar x t && !expMentionsVar x f then
      let layout := (← get).layout
      let word := rawInputs && (needsWord layout a || needsWord layout b)
      let raw ← emitRawPrim op (← resolveWord word a) (← resolveWord word b)
      return (.ifScalar (.var c) t f, some raw)
  return (e,none)

private def altTag : AnfAlt → UInt16
  | .mk tag _ _ _ => tag

/- Use structural recursion for small switches so the kernel can also
reduce the generated dispatch tree. Large tables retain the tail-recursive
library implementation. Both paths implement the same stable sort. -/
private def tagLe (a b : AnfAlt) : Bool := altTag a ≤ altTag b

private def mergeArms : Nat → List AnfAlt → List AnfAlt → List AnfAlt
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
    if tagLe x y then x :: mergeArms n xs (y::ys)
    else y :: mergeArms n (x::xs) ys

private theorem mergeArms_eq (n : Nat) (xs ys : List AnfAlt)
    (h : xs.length + ys.length ≤ n) : mergeArms n xs ys = xs.merge ys tagLe := by
  induction n generalizing xs ys with
  | zero =>
    simp at h
    simp [h,mergeArms]
  | succ n ih =>
    cases xs <;> cases ys <;> try solve | simp [mergeArms]
    simp only [List.length_cons] at h
    rw [mergeArms,List.merge]
    split <;> rw [ih] <;> simp only [List.length_cons] <;> omega

private def sortArms : Nat → List AnfAlt → List AnfAlt
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, x::y::ys =>
    let lr := List.MergeSort.Internal.splitInTwo ⟨x::y::ys, rfl⟩
    mergeArms (n+1) (sortArms n lr.1) (sortArms n lr.2)

private theorem sortArms_eq (n : Nat) (xs : List AnfAlt) (h : xs.length ≤ n) :
    sortArms n xs = xs.mergeSort tagLe := by
  induction n generalizing xs with
  | zero =>
    simp at h
    simp [h,sortArms]
  | succ n ih =>
    match xs with
    | [] | [_] => simp [sortArms]
    | x::y::ys =>
      let lr := List.MergeSort.Internal.splitInTwo ⟨x::y::ys, rfl⟩
      have hl := lr.1.property
      have hr := lr.2.property
      simp only [List.length_cons] at h hl hr
      rw [sortArms,List.mergeSort]
      change mergeArms (n+1) (sortArms n lr.1) (sortArms n lr.2) = _
      rw [ih _ (by omega),ih _ (by omega),mergeArms_eq]
      simp only [List.length_mergeSort]
      omega

private def orderArms (xs : List AnfAlt) : List AnfAlt :=
  if xs.length ≤ 16 then sortArms xs.length xs
  else List.MergeSort.Internal.mergeSortTR₂ xs tagLe

private theorem orderArms_eq (xs : List AnfAlt) :
    orderArms xs = List.MergeSort.Internal.mergeSortTR₂ xs tagLe := by
  unfold orderArms
  rw [← List.MergeSort.Internal.mergeSort_eq_mergeSortTR₂,sortArms_eq _ _ (Nat.le_refl _)]
  simp

-- The kernel uses the structural first-occurrence specification. Native
-- lowering keeps the same reversed accumulator plus its tag index.
private def dedupAltsByTag (alts : List AnfAlt) :=
  alts.eraseDupsBy (fun a b => altTag a == altTag b)

private def indexAlts : List AnfAlt → Std.HashSet UInt16 → List AnfAlt → List AnfAlt
  | [], _, acc => acc.reverse
  | a :: rest, seen, acc =>
    if seen.contains (altTag a) then indexAlts rest seen acc
    else indexAlts rest (seen.insert (altTag a)) (a :: acc)

private def dedupAltsFast (alts : List AnfAlt) := indexAlts alts ∅ []

private theorem dedupAltsByTag_eq : dedupAltsByTag = dedupAltsFast := by
  have go (alts acc : List AnfAlt) (seen : Std.HashSet UInt16)
      (ok : ∀ t, seen.contains t = acc.any (fun a => t == altTag a)) :
      List.eraseDupsBy.loop (fun a b => altTag a == altTag b) alts acc =
        indexAlts alts seen acc := by
    induction alts generalizing acc seen with
    | nil => rfl
    | cons a alts ih =>
      rw [List.eraseDupsBy.loop, indexAlts, ← ok]
      cases seen.contains (altTag a)
      · apply ih
        intro t
        simp only [Std.HashSet.contains_insert, ok, List.any_cons]
        rw [show (altTag a == t) = (t == altTag a) by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]]
      · exact ih acc seen ok
  funext alts
  exact go alts [] ∅ (by simp)

private def uniqueKeys (seen : Std.HashSet Nat) : List Nat → Bool
  | [] => true
  | k :: ks => !seen.contains k && uniqueKeys (seen.insert k) ks

private theorem uniqueKeys_iff (seen : Std.HashSet Nat) (ks : List Nat) :
    uniqueKeys seen ks = true ↔ ks.Nodup ∧ ∀ k ∈ ks, k ∉ seen := by
  induction ks generalizing seen with
  | nil => simp [uniqueKeys]
  | cons k ks ih =>
    simp [uniqueKeys, ih, List.nodup_cons]
    grind

private def distinctKeys (ks : List Nat) := decide ks.Nodup
private def distinctKeysFast (ks : List Nat) := uniqueKeys ∅ ks

private theorem distinctKeys_eq : distinctKeys = distinctKeysFast := by
  funext ks
  rw [Bool.eq_iff_iff, distinctKeys, distinctKeysFast, uniqueKeys_iff]
  simp

-- List.foldr compiles to a backwards array traversal. Thus even on
-- unvalidated inputs the first arm wins, exactly as in List.lookup.
private def fillTable (lo width : Nat) (arms : List (Nat × UInt16)) (d : UInt16) :=
  arms.foldr (fun (k, v) t =>
    if lo ≤ k then t.setIfInBounds (k - lo) v else t) (Array.replicate width d)

private theorem fillTable_at (lo width : Nat) (arms : List (Nat × UInt16)) (d : UInt16)
    (i : Nat) :
    let t := fillTable lo width arms d
    t.size = width ∧ t[i]? = if i < width then some ((arms.lookup (lo + i)).getD d) else none := by
  induction arms with
  | nil => simp [fillTable, Array.getElem?_replicate]
  | cons a arms ih =>
    obtain ⟨k,v⟩ := a
    change (let t := if lo ≤ k then (fillTable lo width arms d).setIfInBounds (k-lo) v
                     else fillTable lo width arms d
            t.size = width ∧ t[i]? = _)
    dsimp only at ih ⊢
    rw [List.lookup_cons]
    by_cases hit : lo + i = k
    · subst k
      simp [Array.getElem?_setIfInBounds, ih.1]
    · simp only [beq_eq_false_iff_ne.mpr hit]
      split
      · simp [Array.getElem?_setIfInBounds_ne (show k-lo ≠ i by omega), ih.1, ih.2]
      · exact ih

/-- Table positions are offsets from the minimum key. Holes select the default. -/
def tableWords (lo width : Nat) (arms : List (Nat × UInt16)) (d : UInt16) : List UInt16 :=
  (List.range width).map fun i => (arms.lookup (lo + i)).getD d

private def tableWordsExec (lo width : Nat) (arms : List (Nat × UInt16)) (d : UInt16) :=
  (fillTable lo width arms d).toList

private theorem tableWords_eq : tableWords = tableWordsExec := by
  funext lo width arms d
  apply List.ext_getElem?
  intro i
  conv => rhs; rw [tableWordsExec, Array.getElem?_toList, (fillTable_at lo width arms d i).2]
  by_cases h : i < width
  · rw [List.getElem?_eq_getElem (by simpa [tableWords] using h)]
    simp [tableWords, h]
  · rw [List.getElem?_eq_none (by simpa [tableWords] using Nat.le_of_not_gt h)]
    simp [h]

theorem tableWords_select (lo width : Nat) (arms : List (Nat × UInt16)) (d : UInt16)
    (i : UInt64) :
    tableTarget (tableWords lo width arms d) d i =
      if i.toNat < width then (arms.lookup (lo + i.toNat)).getD d else d := by
  rw [tableTarget, tableWords_eq, tableWordsExec, Array.getElem?_toList, (fillTable_at lo width arms d i.toNat).2]
  split <;> rfl

-- Avoid allocating an index for short case lists. The equalities above
-- also let kernel proofs reduce the small list versions directly.
private def distinct (ks : List Nat) : Bool :=
  if ks.length ≤ 16 then distinctKeys ks else distinctKeysFast ks

private def dedup (alts : List AnfAlt) : List AnfAlt :=
  if alts.length ≤ 16 then dedupAltsByTag alts else dedupAltsFast alts

/-- Construct a table only with a concrete miss edge and unambiguous keys. -/
def makeTable? (lo width : Nat) (arms : List (Nat × UInt16)) (miss : Option UInt16) :
    Option (List UInt16) := do
  let d ← miss
  guard (width < 65536 && distinct (arms.map Prod.fst) &&
    arms.all fun a => lo ≤ a.1 && a.1 < lo + width)
  return if width ≤ 16 then tableWords lo width arms d else tableWordsExec lo width arms d

/-- #tooth. A hole differs from an absent default. Duplicate keys are ambiguous. -/
theorem tooth_table_construction :
    makeTable? 2 4 [(5,7),(2,4)] (some 8) = some [4,8,8,7] ∧
    makeTable? 2 4 [(5,7),(2,4)] none = none ∧
    makeTable? 2 4 [(5,7),(5,4)] (some 8) = none ∧
    makeTable? 2 4 [(1,7)] (some 8) = none ∧
    makeTable? 2 4 [(6,7)] (some 8) = none ∧
    makeTable? 0 65536 [] (some 8) = none := by decide +kernel

/-- Mixed representations use disjoint even (boxed) and odd (immediate) keys.
    This keeps the default correct even on a tag of the opposite representation. -/
private def denseKeys (alts : List AnfAlt) (hasDefault : Bool) : Option (Bool × Bool × Nat × Nat × List Nat) := do
  guard (alts.length ≥ 4)
  -- On an exhaustive two-by-two split the mandatory representation
  -- test already selects a pair. Each side needs just one direct
  -- comparison. Keep the table when an explicit miss edge is required.
  if !hasDefault && alts.length == 4 then
    guard (alts.countP (fun | .mk _ scalar _ _ => scalar) != 2)
  let sc := alts.any fun | .mk _ s _ _ => s
  let bx := alts.any fun | .mk _ s _ _ => !s
  let keys := alts.map fun
    | .mk t s _ _ => if sc && bx then 2 * t.toNat + (if s then 1 else 0) else t.toNat
  let lo := keys.foldl min 131072
  let width := keys.foldl max 0 + 1 - lo
  guard (width ≤ 2 * keys.length && width < 65536 && distinct keys)
  return (sc,bx,lo,width,keys)

private def boxedKey (sr : VReg) : LowerM VReg := do
  let hdr ← emitHeapLoad sr 0
  aluImm .and64 (← aluImm .lshr64 hdr 32) 0xFFFF

private def dispatchKey (sr : VReg) (sc bx explicit : Bool) (miss : Edge) : LowerM VReg := do
  if sc && bx then
    let boxed ← reserve
    let scalar ← reserve
    let join ← reserve true
    branch (← aluImm .and64 sr 1) scalar boxed
    enter scalar
    jump join [sr]
    enter boxed
    jump join [← aluImm .shl64 (← boxedKey sr) 1]
    enter join
    return join.regs[0]!
  if explicit then
    let hit ← reserve
    let bit ← aluImm .and64 sr 1
    if sc then branch bit hit miss else branch bit miss hit
    enter hit
  if sc then aluImm .lshr64 sr 1 else boxedKey sr

/-- Enter the local destination-passing worker. Use a block edge so the
    three hidden parameters occupy no incoming native ABI argument slots. -/
private def startTmc (selfIdx : Nat) (vars : List AnfVar) (args : List VReg) : LowerM Unit := do
  let (header, rs, tok, off, cnt) ← allocBlockHeader (0 :: 0 :: 0 :: vars)
  let nil ← emitConst 0
  let (a,n) ← pushArgRegs (nil :: nil :: nil :: args)
  sealAllocatedBlock (.br header a n (← get).liveTok)
  startAllocatedBlock header vars (rs.drop 3) tok off cnt (← get).layout.scalarParams
  modify fun s => { s with tmc := some ⟨selfIdx, header, rs[0]!, rs[1]!, rs[2]!⟩ }
  loopObs .tmc

/-- Link the next value and keep the original root. No allocation or store
    is needed for the empty output. Refuse writes to aliased destinations. -/
private def fillTmc (loop : TmcLoop) (child : VReg) : LowerM VReg := do
  let first ← reserve
  let inspect ← reserve
  let write ← reserve
  let refused ← reserve
  let done ← reserve true
  branch loop.cell inspect first
  enter first
  jump done [child]
  enter inspect
  let hdr ← emitHeapLoad loop.cell 0
  branch (← cmp .eq hdr (← emitConst 1) true) write refused
  enter refused
  sealAllocatedBlock (.trap 92)
  enter write
  emitHeapStore (← alu .add64 loop.cell loop.byteOff) child 0
  jump done [loop.root]
  enter done
  return done.regs[0]!

private def continueTmc (loop : TmcLoop) (root cell off : VReg) (args : List VReg) : LowerM Unit := do
  let (a,n) ← pushArgRegs (root :: cell :: off :: args)
  sealAllocatedBlock (.br loop.header a n (← get).liveTok)

/-- A reuse token denotes a detached shell, or zero on the shared path.
    Both arms of lowerRhs create a new private object with rc = 1. -/
private def emitTmcFrame (site : TmcSite) : LowerM VReg := do
  site.dups.forM fun x => do
    if !(← get).bindings.scalars.contains x then emitDup (← resolveAtom (.var x))
  let cell ← lowerRhs true site.shell site.dst (privateShell := true)
  bindAnfVar site.dst cell
  return cell

private def emitTmcSite (loop : TmcLoop) (sites : TmcSite × List TmcSite)
    (args : List AnfAtom) : LowerM Unit := do
  let actuals ← callArgs loop.selfIdx args
  let cell ← emitTmcFrame sites.1
  let outer ← sites.2.foldlM (init := cell) fun _ s => emitTmcFrame s
  let root ← fillTmc loop outer
  continueTmc loop root cell (← emitConst (8 * (sites.1.hole + 1)).toUInt64) actuals

/-- Transfer the first field, optionally together with the second,
    on the parent's last release. Check the physical split layout before
    reading any unprojected slot. An omitted second field must be scalar.
    A shared, traced or differently laid out cell uses ordinary RC. -/
private def takeFields (p x : VReg) (y : Option VReg) : LowerM Unit := do
  let hdr ← emitHeapLoad p 0
  let layout ← aluImm .lshr64 hdr 48
  let one ← emitConst 1
  let unique ← cmp .eq hdr one true
  let pair ← cmp .eq layout (← emitConst 2)
  let fast ← reserve
  let slow ← reserve
  let done ← reserve
  if y.isSome then
    branch (← alu .and64 pair unique) fast slow
  else
    let inspect ← reserve
    let second ← reserve
    branch unique inspect slow
    enter inspect
    branch (← cmp .eq layout one) fast second
    enter second
    let read ← reserve
    branch pair read slow
    enter read
    branch (← aluImm .and64 (← emitHeapLoad p 16) 1) fast slow
  enter fast
  if (← get).baseFuncs > runtimeSatbLogIdx.toNat then
    freeLocalShell p (← getLocalRow (← emitConst 0))
  else
    let _ ← emitCallSlot runtimeFreeShellIdx [p]
  jump done
  enter slow
  emitDup x
  if let some r := y then emitDup r
  emitDrop p
  jump done
  enter done

private structure WrappedSwap where
  stride : Nat
  tag : UInt16
  padding : Option UInt64
  left : AnfAtom
  right : AnfAtom

/-- Match the entire continuation, including the return. The surrounding
    rule already checked the projection, its retain and the parent's last
    drop. An omitted sibling must be an immediate of the same value. -/
private def wrappedSwap? (p x : AnfVar) : AnfExp → Option WrappedSwap
  | .letVal y (.runtimeCall (.flat stride .swap) [.var use,i,j])
      (.letVal z (.ctorBox tag args) (.ret (.var r)) (.scannedPtr 0)) (.scannedPtr 0) => do
    guard (x == use && z == r && tag < rawArrayObjTag && 0 < stride && stride ≤ 8)
    guard (![i,j].any (fun b => atomTouchesVar x b || atomTouchesVar p b))
    let .var first :: tail := args | none
    guard (first == y)
    match tail with
    | [] => some ⟨stride,tag,none,i,j⟩
    | [.scalar v] => some ⟨stride,tag,some v,i,j⟩
    | _ => none
  | _ => none

/-- A borrowed index is never consumed by the flat operation. A pending
    drop of an owned index, a reassigned array, or an arbitrary sibling
    would make direct return unsound. -/
theorem tooth_wrappedSwap :
    let after := fun use i args ret =>
      AnfExp.letVal 3 (.runtimeCall (.flat 1 .swap) [.var use, i, .scalar 1])
        (.letVal 4 (.ctorBox 0 args) ret)
    let row := [AnfAtom.var 3,.scalar 0]
    let done := AnfExp.ret (.var 4)
    (wrappedSwap? 0 1 (after 1 (.var 2) row done)).isSome ∧
    (wrappedSwap? 0 1 (after 1 (.var 0) row done)).isNone ∧
    (wrappedSwap? 0 1 (after 2 (.var 2) row done)).isNone ∧
    (wrappedSwap? 0 1 (after 1 (.var 2) [.var 3,.var 2] done)).isNone ∧
    (wrappedSwap? 0 1 (after 1 (.var 2) row (.drop 2 done))).isNone := by
  decide +kernel

/-- A single-buffer record can be returned in place when both it and its
    raw array are unique. Compare entire headers, including tag, scan and
    raw widths. The specialized path changes no RC, header or pointer edge.
    A failed guard enters the original retain, drop, swap and rebox path. -/
private def tryWrappedSwap (s : WrappedSwap) (ptr a : VReg) : LowerM Unit := do
  let shape ← reserve
  let slow ← reserve
  let count := if s.padding.isSome then 2 else 1
  branch (← cmp .eq (← emitHeapLoad ptr 0) (← emitConst (reuseHeader s.tag count 0))) shape slow
  enter shape
  if let some v := s.padding then
    let payload ← reserve
    branch (← cmp .eq (← emitHeapLoad ptr 16) (← emitConst (tagScalar v))) payload slow
    enter payload
  -- The projection already loaded the field. As for enterBox on a
  -- retain, only a heap pointer may be used for a header read here.
  enterBox a slow
  let exclusive ← reserve
  branch (← cmp .eq (← emitHeapLoad a 0) (← emitConst (rawArrayHeader s.stride))) exclusive slow
  enter exclusive
  let u ← resolveIndex s.left
  let v ← resolveIndex s.right
  let size ← emitHeapLoad a ArrayLayout.sizeOff
  let write ← reserve
  let done ← reserve
  branch (← alu .and64 (← cmp .ult u size) (← cmp .ult v size)) write done
  enter write
  let left ← flatSlot a u s.stride
  let right ← flatSlot a v s.stride
  swapFlatWords s.stride left right
  jump done
  enter done
  sealAllocatedBlock (.ret .i64 ptr (← get).liveTok)
  enter slow

private def pairRead? : AnfExp → Option (Nat × Nat × Nat × AnfExp)
  | .letVal x (.projField p 0) (.dup x' (.letVal y (.projField q 1) (.dup y' (.drop z b)) _)) _ =>
    if x == x' && y == y' && p == q && p == z && p != x && p != y && x != y
    then some (p,x,y,b) else none
  | _ => none

/-- #tooth. Reject releasing a different parent or retaining a different field. -/
theorem tooth_pairRead :
    let ret := AnfExp.ret (.var 2)
    let body := fun v w => AnfExp.letVal 1 (.projField 0 0) (.dup v
      (.letVal 2 (.projField 0 1) (.dup 2 (.drop w ret))))
    pairRead? (body 1 0) = some (0,1,2,ret) ∧
    pairRead? (body 2 0) = none ∧ pairRead? (body 1 1) = none := by
  exact ⟨rfl,rfl,rfl⟩

private def tailTransfer (loop : Option (Nat × UInt16)) (base f : Nat)
    (a : UInt16) (n : UInt8) (t : VReg) : SinterSlot :=
  match loop with
  | some (self,header) => if self == f then .br header a n t else .tailCall (base + f).toUInt16 a n t
  | none => .tailCall (base + f).toUInt16 a n t

/-- #tooth. A different procedure still needs its ABI transfer. -/
theorem tooth_loopBack :
    tailTransfer (some (3,1)) 14 3 3 2 4 = .br 1 3 2 4 ∧
    tailTransfer (some (3,1)) 14 4 3 2 4 = .tailCall 18 3 2 4 ∧
    tailTransfer none 14 3 3 2 4 = .tailCall 17 3 2 4 :=
  ⟨rfl,rfl,rfl⟩

/-- Only sink consecutive retains of actual numeric arguments. Raw
    fromWord does not require an odd input, so it is always excluded. -/
def guardedNumeric? (e : AnfExp) :
    Option (List AnfVar × AnfVar × NumOp × List AnfAtom × AnfExp) := do
  let .dup v b := e | none
  let (vs,rest) := match b with
    | .dup w next => ([v,w], next)
    | _ => ([v],b)
  let .letVal x (.runtimeCall (.numeric op) args) k _ := rest | none
  guard (op != .fromWord && args.length == op.arity &&
    vs.all fun y => args.contains (.var y))
  return (vs,x,op,args,k)

-- The guard for a numeric comparison makes RC on its two operands inert.
-- No other effect may be skipped on the immediate edge.
def choiceArm? (args : List AnfAtom) (j : Nat) : AnfExp → Option AnfAtom
  | .dup v body | .drop v body =>
    if args.contains (.var v) then choiceArm? args j body else none
  | .jmp k [a] => if j == k && args.contains a then some a else none
  | _ => none

def choiceCmp? : NumOp → Option CmpCond
  | .lt => some .ult
  | .le => some .ule
  | _ => none

/-- #tooth. Both the RC effects and the target must be local to this choice. -/
theorem tooth_choiceArm :
    let args := [AnfAtom.var 1,.var 2]
    let take := AnfExp.jmp 5 [.var 1]
    choiceArm? args 5 (.dup 1 (.drop 2 take)) = some (.var 1) ∧
    choiceArm? args 5 (.drop 3 take) = none ∧
    choiceArm? args 5 (.dup 3 take) = none ∧
    choiceArm? args 5 (.dropReuse 2 take) = none ∧
    choiceArm? args 5 (.jmp 5 [.var 3]) = none ∧
    choiceArm? args 6 take = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Branch directly to the existing single-result join when both words
-- are tagged. The cold edge still consumes the comparison arguments and
-- enters the original arms with their exact retain and release sequences.
private def tryNumericChoice (vs : List AnfVar) (x : AnfVar) (op : NumOp)
    (args : List AnfAtom) (k : AnfExp) (lower : AnfExp → LowerM Unit) : LowerM Bool := do
  let some cc := choiceCmp? op | return false
  let [a,b] := args | return false
  let .jp j [p] body (.ifScalar (.var cond) t f) := k | return false
  if x != cond || args.contains (.var x) then return false
  let some left := choiceArm? args j t | return false
  let some right := choiceArm? args j f | return false
  let layout := (← get).layout
  if layout.wide.contains x || layout.wide.contains p || args.any (needsWord layout) ||
      expMentionsVar x body then
    return false
  let ra ← resolveAtom a
  let rb ← resolveAtom b
  let both ← aluImm .and64 (← alu .and64 ra rb) 1
  let pick := fun w => if w == a then ra else rb
  let r ← freshVReg
  emitSlot (.select .i64 r (← cmp cc ra rb) (pick left) (pick right))
  let join ← reserve true
  let cold ← reserve
  let (off,cnt) ← pushArgRegs [r]
  sealAllocatedBlock (.brCond both join.id off cnt cold.id 0 0 (← get).liveTok)
  modify fun s => {s with jpBlkMap := (j,join.id,[(false,false)]) :: s.jpBlkMap}
  let saved ← saveScope
  enter cold
  let c ← numericFallback vs (NumLayout.index op) [ra,rb]
  bindAnfVar x c true
  let branch := AnfExp.ifScalar (.var x) t f
  lower branch
  restoreScope saved
  let st ← get
  let known := joinScalarsWith (indexDecls st.decls) st.bindings.scalars j [p] body branch
  startAllocatedBlock join.id [p] join.regs join.tok join.off join.cnt known
  loopObs (.joinPoint j)
  lower body
  return true

-- The dispatch tree consumes at most one partition per alternative,
-- one leaf, and one call to the chain builder. Count the longest path
-- even when sorting moves the deepest body to the last leaf.
mutual
def expDepth : AnfExp → Nat
  | .letVal _ _ b _ | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b =>
    expDepth b + 1
  | .jp _ _ a b | .ifScalar _ a b => max (expDepth a) (expDepth b) + 1
  | .cases _ as d =>
    max (altDepth as + as.length) (match d with | some b => expDepth b | none => 0) + 2
  | _ => 1
private def altDepth : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ _ b :: as => max (expDepth b) (altDepth as)
end

/-- A handled join seals the current block and emits all its continuations.
    The normal path leaves the lowering state untouched. -/
abbrev JoinLowering := Nat → List AnfVar → AnfExp → AnfExp → LowerM Bool

def ordinaryJoin : JoinLowering := fun _ _ _ _ => pure false

private structure BlockLowering where
  scalar : PrefixLowering := noFusion
  join : JoinLowering := ordinaryJoin

/-- Fork the current lexical scope. The hot arm may choose different
    physical representations for its join parameters. -/
def versions (ok : VReg) (hot cold : LowerM Unit) : LowerM Unit := do
  let yes ← reserve
  let no ← reserve
  branch ok yes no
  let saved ← saveScope
  let layout := (← get).layout
  enter yes
  hot
  restoreScope saved
  modify fun s => {s with layout}
  enter no
  cold

-- PrefixLowering is extensible. A hook that expands the tree beyond
-- its measured bound must fail compilation, even on an untaken arm.
private def rejectLowering (msg : String) : LowerM Unit :=
  modify fun st => {st with failure? := some msg}

mutual
/-- Lower an `AnfExp` terminating the current basic block, turning `jp`/`jmp`, `ifScalar`,
    and `cases` into `SinterSSA` CFG blocks with block parameters, and `tailCall` into `SinterSlot.tailCall`! -/
private def lowerExpAux (fuel : Nat) (hasRuntime : Bool) (e : AnfExp)
    (fuse : BlockLowering) : LowerM Unit := do
  match fuel with
  | 0 => rejectLowering "ANF prefix expansion exceeded the structural lowering bound"
  | fuel' + 1 =>
    let (rest, rawCond) ← fuse.scalar e
    let st ← get
    -- A saturated call in return position needs no continuation frame.
    -- Keep conversions and destinations with outstanding TMC holes intact.
    let rest := match rest with
      | .letVal v (.directCall f xs) (.ret (.var y)) rep =>
        if v == y && st.tmc.isNone && st.layout.returns.isNone &&
            rep.wide == st.layout.wideResult && !st.decls[f]?.any (·.signature.returns.isSome) then
          .tailCall f xs
        else rest
      | _ => rest
    if hasRuntime then
      if let .letVal x (.arrayGet a i fallback) (.dup y
          (.letVal hole (.arraySetCow p j (.scalar 0)) k _)) _ := rest then
        if x == y && a == p && a != x && i == j && !atomTouchesVar x i &&
            st.baseFuncs > ArrayLayout.get.toNat && st.baseFuncs > runtimeSatbLogIdx.toNat then
          let (row,outer) ← takeSlot (← resolveAtom (.var a)) (← resolveIndex i) fallback
          bindAnfVar x row
          bindAnfVar hole outer
          return ← lowerExpAux fuel' hasRuntime k fuse
      if let .letVal cell (.ctorBox 0 [word]) (.letVal dst (.arraySetCow arr i (.var v)) k _) _ := rest then
        if cell == v && cell != arr && !atomTouchesVar cell i && !expMentionsVar cell k &&
            (← get).layout.rawCount cell == 1 && (← get).baseFuncs > ArrayLayout.get.toNat then
          let r ← setRawWord (← resolveAtom (.var arr)) (← resolveWord true i) (← resolveWord true word)
          bindAnfVar dst r
          return ← lowerExpAux fuel' hasRuntime k fuse

      if let .letVal _ (.runtimeCall (.flat w (.read _ none)) [a,i]) _ _ := rest then
        if w > 1 && w <= 8 then
          let (fields,tail) := rowReads w a i rest
          if fields.length > 1 then
            lowerRow w a i fields
            return ← lowerExpAux fuel' hasRuntime tail fuse
      if let some (vs,x,op,args,k) := guardedNumeric? rest then
        if (← get).baseFuncs >= NumLayout.count then
          if ← tryNumericChoice vs x op args k (fun body => lowerExpAux fuel' hasRuntime body fuse) then return
          let r ← emitNumeric op args vs
          bindAnfVar x r op.rcFree
          return ← lowerExpAux fuel' hasRuntime k fuse
      -- A projected array need not be retained just to read one slot.
      -- The parent still owns it throughout the read. Preserve the
      -- element's own retain and all later uses of the parent.
      if let .letVal x (.projField p field) (.dup u
          (.letVal y (.arrayGet a i fb) (.dup v (.drop z b)) _)) _ := rest then
        if x == u && x == a && x == z && y == v && y != x && x != p &&
            !st.layout.rawReads.contains x && !st.layout.wide.contains y then
          let arr ← readField (← resolveAtom (.var p)) x field
          bindAnfVar x arr
          let item ← readArray arr (← resolveIndex i) fb
          bindAnfVar y item
          emitDup item
          return ← lowerExpAux fuel' hasRuntime b fuse
      if let .letVal x (.projField p 0) (.dup u (.drop q b)) _ := rest then
        let framed := Trace.known st p || (st.bindings.lookup p).any fun r => (st.frameBoxes.lookup r).isSome
        if x == u && p == q && p != x && !framed && !st.layout.rawReads.contains x then
          let ptr ← resolveAtom (.var p)
          let l ← readField ptr x 0
          bindAnfVar x l
          if st.tmc.isNone && !st.profileHeap && st.layout.returns.isNone && !st.layout.wideResult then
            if let some swap := wrappedSwap? p x b then tryWrappedSwap swap ptr l
          takeFields ptr l none
          return ← lowerExpAux fuel' hasRuntime b fuse
      if let some (p,x,y,b) := pairRead? rest then
        let layout := (← get).layout
        let st ← get
        let framed := Trace.known st p || (st.bindings.lookup p).any fun r => (st.frameBoxes.lookup r).isSome
        if !framed && !layout.rawReads.contains x && !layout.rawReads.contains y then
          let ptr ← resolveAtom (.var p)
          let l ← readField ptr x 0
          let r ← readField ptr y 1
          bindAnfVar x l
          bindAnfVar y r
          takeFields ptr l (some r)
          return ← lowerExpAux fuel' hasRuntime b fuse
    match rest with
    | .ret a =>
      let r ← resolveWord (← get).layout.wideResult a
      let out ← match (← get).tmc with
        | some loop => fillTmc loop r
        | none => pure r
      sealAllocatedBlock (.ret .i64 out (← get).liveTok)
    | .tailCall fIdx args =>
      let st ← get
      let aRegs ← if st.tailLoop.any (fun (i,_) => i == fIdx) && !st.floatArgs.isEmpty then
          let mask := st.wideArgs[fIdx]?.getD []
          args.zipIdx.mapM fun (a,i) =>
            if st.floatArgs.contains i then resolveFloat a
            else resolveWord (mask[i]?.getD false) a
        else callArgs fIdx args
      if let some loop := (← get).tmc then
        if fIdx == loop.selfIdx then
          return ← continueTmc loop loop.root loop.cell loop.byteOff aRegs
        let child ← emitCallSlot ((← get).baseFuncs + fIdx).toUInt16 aRegs
        let out ← fillTmc loop child
        return ← sealAllocatedBlock (.ret .i64 out (← get).liveTok)
      -- A jump can only reuse stack words supplied by our caller.
      -- A growing edge needs a real call and an immediate return.
      if aRegs.length > 5 && aRegs.length > (← get).blocks[0]!.paramsCnt.toNat then
        let out ← emitCallSlot ((← get).baseFuncs + fIdx).toUInt16 aRegs
        return ← sealAllocatedBlock (.ret .i64 out (← get).liveTok)
      let (aOff, aCnt) ← pushArgRegs aRegs
      let base := (← get).baseFuncs
      let tok := (← get).liveTok
      sealAllocatedBlock (tailTransfer (← get).tailLoop base fIdx aOff aCnt tok)
    | .letVal dst rhs body rep =>
      if let some loop := (← get).tmc then
        if let .directCall f args := rhs then
          if f == loop.selfIdx then
            if let some site := tmcSite? (← get).layout.source dst body then
              return ← emitTmcSite loop site args
      let before ← get
      let localBox := before.baseFuncs > runtimeSatbLogIdx.toNat && frameEligible before.decls dst rhs body
      -- Placement refines the logical pointer only after escape analysis.
      -- Preserve the original raw tail for the scratch and fallback headers.
      let storage := if localBox then SlotRep.localScratchPtr
                     else if rep == .localScratchPtr then .scannedPtr 0 else rep
      let traceRoot := if hasRuntime then Trace.plan before dst rhs body else none
      let r ← lowerRhs hasRuntime rhs dst (storage := if hasRuntime then some storage else none)
        (traceRoot := traceRoot)
      let st ← get
      let field := match rhs with
        | .projField x _ => Trace.known before x
        | _ => false
      bindAnfVar dst r (field || rcFreeRhs (indexDecls st.decls) st.bindings.scalars rhs)
      lowerExpAux fuel' hasRuntime body fuse
    | .dup v body =>
      if hasRuntime && !(← get).bindings.scalars.contains v && !Trace.known (← get) v then
        emitDup (← resolveAtom (.var v))
      lowerExpAux fuel' hasRuntime body fuse
    | .drop v body =>
      if hasRuntime && !(← get).bindings.scalars.contains v && !Trace.known (← get) v then
        let p ← resolveAtom (.var v)
        match (← get).frameBoxes.lookup p with
        | some edges => releaseFrame p edges
        | none => emitDrop p
      lowerExpAux fuel' hasRuntime body fuse
    | .dropReuse r body =>
      if hasRuntime then
        let rr ← resolveAtom (.var r)
        if (← get).baseFuncs > runtimeSatbLogIdx.toNat then
          let free ← reserve
          let done ← reserve
          branch rr free done
          enter free
          freeLocalShell rr (← getLocalRow (← emitConst 0))
          jump done
          enter done
        else
          let _ ← emitCallSlot runtimeFreeShellIdx [rr]
      lowerExpAux fuel' hasRuntime body fuse
    | .reset reuseDst scrut nfields fieldDsts body =>
      let sr ← resolveAtom (.var scrut)
      if let .dropReuse r rest := body then
        if hasRuntime && (← get).baseFuncs > runtimeSatbLogIdx.toNat && r == reuseDst &&
            nfields == fieldDsts.length && decide fieldDsts.Nodup && !expMentionsVar r rest then
          let k ← consumeShell sr fieldDsts rest
          return ← lowerExpAux fuel' hasRuntime k fuse
      let (fields, orig) ← loadFieldsWithOrig sr (fieldDsts.take nfields) body
      let (tokR,hdr) ← if hasRuntime then emitReset sr fields else do pure (← emitConst 0,noReg)
      if hasRuntime && fieldDsts.length == nfields then
        modify fun s => { s with resetFields := (tokR,orig,hdr) :: s.resetFields }
      bindAnfVar reuseDst tokR
      lowerExpAux fuel' hasRuntime body fuse
    | .jp jpId params jpBody body =>
      if ← fuse.join jpId params jpBody body then return
      -- Allocate join-point target `SinterBlock` with block parameters `params`!
      -- As on a self-tail edge, a wide parameter read as a floating
      -- operand can travel in the FP bank, including on the initial jump.
      let wide := (← get).layout.wide
      let floats := if hasRuntime && params.any wide.contains then
          let uses := floatUses jpBody {}
          params.filter fun v => wide.contains v && uses.inputs.contains v
        else []
      let (jpBlk, pRegs, tokP, pOff, pCnt) ← allocBlockHeader params floats
      let target := (jpId, jpBlk, params.map fun v => (wide.contains v, floats.contains v))
      modify fun s => { s with jpBlkMap := target :: s.jpBlkMap }
      let saved ← saveScope
      lowerExpAux fuel' hasRuntime body fuse
      -- Now emit `jpBlk` (with `ObservePt` so backward jumps to `jpBlk` satisfy `checkObserveBounded`!)
      restoreScope saved
      let st ← get
      let known := if hasRuntime then joinScalarsWith (indexDecls st.decls) st.bindings.scalars jpId params jpBody body else []
      startAllocatedBlock jpBlk params pRegs tokP pOff pCnt known
      loopObs (.joinPoint jpId)
      lowerExpAux fuel' hasRuntime jpBody fuse
    | .jmp jpId args =>
      let jps := (← get).jpBlkMap
      match jps.find? (fun p => p.1 == jpId) with
      | some (_, tgtBlk, mask) =>
        let aRegs ← args.zipIdx.mapM fun (a,i) =>
          let (wide,fp) := mask[i]?.getD (false,false)
          if fp then resolveFloat a else resolveWord wide a
        let (aOff, aCnt) ← pushArgRegs aRegs
        let tok := (← get).liveTok
        sealAllocatedBlock (.br tgtBlk aOff aCnt tok)
      | none =>
        sealAllocatedBlock (.trap 98)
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
      sealAllocatedBlock (.brCond uCond tBlk eOff eCnt fBlk eOff eCnt tok)
      let saved ← saveScope
      startAllocatedBlock tBlk [] [] tTok tPOff tPCnt
      lowerExpAux fuel' hasRuntime tB fuse
      restoreScope saved
      startAllocatedBlock fBlk [] [] fTok fPOff fPCnt
      lowerExpAux fuel' hasRuntime fB fuse
    | .cases scrut alts def? =>
      let sr ← resolveAtom (.var scrut)
      lowerAltsChain fuel' hasRuntime sr alts def? fuse

/-- Dispatch across scalar alternatives using tagged comparisons (`0` memory loads!),
    with balanced binary-search splitting when `≥ 4` scalar arms. -/
private def lowerScalarAlts (fuel : Nat) (hasRuntime : Bool) (sr : VReg)
    (saved : Scope)
    (alts : List AnfAlt) (defBlk? : Option Edge) (fuse : BlockLowering)
    (sorted : Bool := false) : LowerM Unit := do
  match fuel with
  | 0 => rejectLowering "ANF prefix expansion exceeded the structural lowering bound"
  | fuel' + 1 =>
    match alts with
    | [] =>
      match defBlk? with
      | some defBlk => jump defBlk
      | none        => sealAllocatedBlock (.trap 96)
    | [AnfAlt.mk tag isSc fvars body] =>
      match defBlk? with
      | none =>
        bindArmFields hasRuntime sr isSc fvars body
        lowerExpAux fuel' hasRuntime body fuse
      | some defBlk =>
        let expR ← emitConst (tagScalar tag.toUInt64)
        let eqR ← cmp .eq sr expR
        let armBlk ← reserve
        branch eqR armBlk defBlk
        restoreScope saved
        enter armBlk
        bindArmFields hasRuntime sr isSc fvars body
        lowerExpAux fuel' hasRuntime body fuse
    | _ =>
      if alts.length >= 4 then
        let ordered := if sorted then alts else orderArms alts
        let (left, right) := ordered.splitAt (ordered.length / 2)
        let pivotTag := altTag right.head!
        let ltR ← cmp .ult sr (← emitConst (tagScalar pivotTag.toUInt64))
        let leftBlk ← reserve
        let rightBlk ← reserve
        branch ltR leftBlk rightBlk
        restoreScope saved
        enter leftBlk
        lowerScalarAlts fuel' hasRuntime sr saved left defBlk? fuse true
        restoreScope saved
        enter rightBlk
        lowerScalarAlts fuel' hasRuntime sr saved right defBlk? fuse true
      else
        match alts with
        | AnfAlt.mk tag isSc fvars body :: rest =>
          let expR ← emitConst (tagScalar tag.toUInt64)
          let eqR ← cmp .eq sr expR
          let armBlk ← reserve
          let nxtBlk ← reserve
          branch eqR armBlk nxtBlk
          restoreScope saved
          enter armBlk
          bindArmFields hasRuntime sr isSc fvars body
          lowerExpAux fuel' hasRuntime body fuse
          restoreScope saved
          enter nxtBlk
          lowerScalarAlts fuel' hasRuntime sr saved rest defBlk? fuse
        | [] => sealAllocatedBlock (.trap 96)

/-- Dispatch across boxed alternatives using the ALREADY-LOADED single header tag `tagR`
    (`0` additional header loads!), using balanced binary search when `≥ 4` boxed arms. -/
private def lowerBoxedByTag (fuel : Nat) (hasRuntime : Bool) (sr tagR : VReg)
    (saved : Scope)
    (alts : List AnfAlt) (defBlk? : Option Edge) (fuse : BlockLowering)
    (sorted : Bool := false) : LowerM Unit := do
  match fuel with
  | 0 => rejectLowering "ANF prefix expansion exceeded the structural lowering bound"
  | fuel' + 1 =>
    match alts with
    | [] =>
      match defBlk? with
      | some defBlk => jump defBlk
      | none        => sealAllocatedBlock (.trap 96)
    | [AnfAlt.mk tag isSc fvars body] =>
      match defBlk? with
      | none =>
        bindArmFields hasRuntime sr isSc fvars body
        lowerExpAux fuel' hasRuntime body fuse
      | some defBlk =>
        let eqR ← cmp .eq tagR (← emitConst tag.toUInt64)
        let armBlk ← reserve
        branch eqR armBlk defBlk
        restoreScope saved
        enter armBlk
        bindArmFields hasRuntime sr isSc fvars body
        lowerExpAux fuel' hasRuntime body fuse
    | _ =>
      if alts.length >= 4 then
        let ordered := if sorted then alts else orderArms alts
        let (left, right) := ordered.splitAt (ordered.length / 2)
        let pivotTag := altTag right.head!
        let ltR ← cmp .ult tagR (← emitConst pivotTag.toUInt64)
        let leftBlk ← reserve
        let rightBlk ← reserve
        branch ltR leftBlk rightBlk
        restoreScope saved
        enter leftBlk
        lowerBoxedByTag fuel' hasRuntime sr tagR saved left defBlk? fuse true
        restoreScope saved
        enter rightBlk
        lowerBoxedByTag fuel' hasRuntime sr tagR saved right defBlk? fuse true
      else
        match alts with
        | AnfAlt.mk tag isSc fvars body :: rest =>
          let eqR ← cmp .eq tagR (← emitConst tag.toUInt64)
          let armBlk ← reserve
          let nxtBlk ← reserve
          branch eqR armBlk nxtBlk
          restoreScope saved
          enter armBlk
          bindArmFields hasRuntime sr isSc fvars body
          lowerExpAux fuel' hasRuntime body fuse
          restoreScope saved
          enter nxtBlk
          lowerBoxedByTag fuel' hasRuntime sr tagR saved rest defBlk? fuse
        | [] => sealAllocatedBlock (.trap 96)

/-- Single-bit-test + single-header-load tag dispatch:
    - Tests `isScalar := (sr &&& 1)` at most ONCE;
    - Dispatches scalar arms with `0` memory loads;
    - Loads `hdrR := [sr + 0]; tagR := (hdrR >>> 32) &&& 0xFFFF` at most ONCE across all boxed arms,
      using a bounds-checked table for dense switches unless a pair of direct tests suffices. -/
private def lowerAltsChain (fuel : Nat) (hasRuntime : Bool) (sr : VReg)
    (alts : List AnfAlt) (def? : Option AnfExp)
    (fuse : BlockLowering) : LowerM Unit := do
  match fuel with
  | 0 => rejectLowering "ANF prefix expansion exceeded the structural lowering bound"
  | fuel' + 1 =>
    match alts with
    | [] =>
      match def? with
      | some d => lowerExpAux fuel' hasRuntime d fuse
      | none   => sealAllocatedBlock (.trap 96)
    | [AnfAlt.mk _ isSc fvars body] =>
      if def?.isNone then
        bindArmFields hasRuntime sr isSc fvars body
        lowerExpAux fuel' hasRuntime body fuse
      else
        let saved ← saveScope
        let defBlk ← reserve
        if isSc then
          lowerScalarAlts fuel' hasRuntime sr saved alts (some defBlk) fuse
        else
          let isScR ← aluImm .and64 sr 1
          let bxBlk ← reserve
          branch isScR defBlk bxBlk
          restoreScope saved
          enter bxBlk
          let hdrR ← emitHeapLoad sr 0
          let tagR ← aluImm .and64 (← aluImm .lshr64 hdrR 32) 0xFFFF
          lowerBoxedByTag fuel' hasRuntime sr tagR saved alts (some defBlk) fuse
        restoreScope saved
        enter defBlk
        match def? with
        | some d => lowerExpAux fuel' hasRuntime d fuse
        | none   => sealAllocatedBlock (.trap 96)
    | _ =>
      if let some (sc,bx,lo,width,keys) := denseKeys alts def?.isSome then
        let saved ← saveScope
        let miss ← reserve
        let key ← dispatchKey sr sc bx def?.isSome miss
        let index ← if lo == 0 then pure key else aluImm .sub64 key lo.toUInt32
        let arms ← alts.mapM fun _ => reserve
        let some targets := makeTable? lo width (keys.zip (arms.map Edge.id)) (some miss.id)
          | return ← sealAllocatedBlock (.trap 96)
        let st ← get
        if st.argWords.size + targets.length > 65535 || st.blocks.size > 65536 then
          return ← rejectLowering "ANF branch table exceeds SSA limits"
        set (st.pushWords targets true)
        sealAllocatedBlock (.brTable index st.argWords.size.toUInt16 width.toUInt16 miss.id st.liveTok)
        (arms.zip alts).forM fun (edge,.mk _ isSc vars body) => do
          restoreScope saved
          enter edge
          bindArmFields hasRuntime sr isSc vars body
          lowerExpAux fuel' hasRuntime body fuse
        restoreScope saved
        enter miss
        match def? with
        | some d => return ← lowerExpAux fuel' hasRuntime d fuse
        | none => return ← sealAllocatedBlock (.trap 96)
      let scAlts := dedup (alts.filter fun | .mk _ isSc _ _ => isSc)
      let bxAlts := dedup (alts.filter fun | .mk _ isSc _ _ => !isSc)
      let saved ← saveScope
      let defBlk? : Option Edge ← match def? with
        | some _ => do let b ← reserve; pure (some b)
        | none   => pure none
      match scAlts, bxAlts with
      | _, [] =>
        match defBlk? with
        | none =>
          lowerScalarAlts fuel' hasRuntime sr saved scAlts none fuse
        | some defBlk =>
          let isScR ← aluImm .and64 sr 1
          let scBlk ← reserve
          branch isScR scBlk defBlk
          restoreScope saved
          enter scBlk
          lowerScalarAlts fuel' hasRuntime sr saved scAlts (some defBlk) fuse
      | [], _ =>
        match defBlk? with
        | none =>
          let hdrR ← emitHeapLoad sr 0
          let tagR ← aluImm .and64 (← aluImm .lshr64 hdrR 32) 0xFFFF
          lowerBoxedByTag fuel' hasRuntime sr tagR saved bxAlts none fuse
        | some defBlk =>
          let isScR ← aluImm .and64 sr 1
          let bxBlk ← reserve
          branch isScR defBlk bxBlk
          restoreScope saved
          enter bxBlk
          let hdrR ← emitHeapLoad sr 0
          let tagR ← aluImm .and64 (← aluImm .lshr64 hdrR 32) 0xFFFF
          lowerBoxedByTag fuel' hasRuntime sr tagR saved bxAlts (some defBlk) fuse
      | _, _ =>
        let isScR ← aluImm .and64 sr 1
        let scBlk ← reserve
        let bxBlk ← reserve
        branch isScR scBlk bxBlk
        restoreScope saved
        enter scBlk
        lowerScalarAlts fuel' hasRuntime sr saved scAlts defBlk? fuse
        restoreScope saved
        enter bxBlk
        if bxAlts.length == 1 && defBlk?.isNone then
          match bxAlts with
          | [AnfAlt.mk _ isSc fvars body] =>
            bindArmFields hasRuntime sr isSc fvars body
            lowerExpAux fuel' hasRuntime body fuse
          | _ => sealAllocatedBlock (.trap 96)
        else
          let hdrR ← emitHeapLoad sr 0
          let tagR ← aluImm .and64 (← aluImm .lshr64 hdrR 32) 0xFFFF
          lowerBoxedByTag fuel' hasRuntime sr tagR saved bxAlts defBlk? fuse
      match def?, defBlk? with
      | some d, some defBlk =>
        restoreScope saved
        enter defBlk
        lowerExpAux fuel' hasRuntime d fuse
      | _, _ => pure ()
end

def lowerExpInBlock (hasRuntime : Bool) (e : AnfExp)
    (fuse : PrefixLowering := noFusion) (join : JoinLowering := ordinaryJoin) : LowerM Unit :=
  lowerExpAux (expDepth e + 1) hasRuntime e ⟨fuse,join⟩

/-! ### Module-Level Dynamic Higher-Order PAP Dispatcher (`__sinter_apply_1`) -/

mutual
def expHasApplyN : AnfExp → Bool
  | .letVal _ (.applyN ..) _ _ => true
  | .letVal _ _ body _ | .dup _ body | .drop _ body | .dropReuse _ body | .reset _ _ _ _ body =>
    expHasApplyN body
  | .ifScalar _ t f | .jp _ _ t f => expHasApplyN t || expHasApplyN f
  | .cases _ alts d =>
    altsHaveApplyN alts || match d with | some e => expHasApplyN e | none => false
  | _ => false

def altsHaveApplyN : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: rest => expHasApplyN b || altsHaveApplyN rest
end

def modHasApplyN (m : AnfModule) : Bool :=
  m.funcs.any fun d => expHasApplyN d.body

/-- Sort sealed basic blocks into ascending `startOp` order and rewrite intra-procedure
    direct and table block targets so `blocks` partitions `0 .. numOps` contiguously
    (matching `Sinter.Cert.layoutFunc`'s `blk.startOp == first` invariant!). -/
private def canonicalizeFuncBlocks (st : LowerSt) :
    Array SinterBlock × Array SinterSlot × Array VReg :=
  let blocks := st.blocks
  let slots := st.slots
  let indexed := blocks.toList.zipIdx.map fun (b,i) => (i,b)
  let rec insertByStart (x : Nat × SinterBlock) : List (Nat × SinterBlock) → List (Nat × SinterBlock)
    | [] => [x]
    | y :: ys => if x.2.startOp.toNat < y.2.startOp.toNat then x :: y :: ys else y :: insertByStart x ys
  -- The right fold placed ties in reverse input order. Preserve this
  -- even for unfinished blocks with identical starting positions.
  -- Keep the list path for small functions used in kernel reduction.
  let small := decide (blocks.size ≤ 256)
  let sorted := if small then indexed.foldr insertByStart []
    else List.MergeSort.Internal.mergeSortTR₂ indexed.reverse
      (fun x y => x.2.startOp.toNat ≤ y.2.startOp.toNat)
  let numbered := sorted.zipIdx
  if numbered.all (fun ((i,_),j) => i == j) then (blocks, slots, st.args id)
  else
    -- Each source index occurs once. Share the same inverse permutation
    -- between direct edges and all relocated jump-table words.
    -- Build concrete data outside the function value. Eta expansion of
    -- an if returning closures would rebuild the permutation per edge.
    let remap := DenseIndex.ofList blocks.size (numbered.map fun ((i,_),j) => (i,j.toUInt16))
    let mapBlk (b : UInt16) : UInt16 := (remap.lookup b.toNat).getD b
    let newBlocks := (sorted.map Prod.snd).toArray
    let newSlots := (slots.toList.map fun sl =>
      match sl with
      | .br tgt aO aC tIn => .br (mapBlk tgt) aO aC tIn
      | .brCond c tb tO tC fb fO fC tIn => .brCond c (mapBlk tb) tO tC (mapBlk fb) fO fC tIn
      | .brTable r o n d t => .brTable r o n (mapBlk d) t
      | other => other).toArray
    (newBlocks, newSlots, st.args mapBlk)

private def loweringError? (s : LowerSt) : Option String :=
  if s.regs.size > 65535 then some "SSA register count exceeds UInt16"
  else if s.blocks.size > 65536 then some "SSA block index exceeds UInt16"
  else if s.ops.size > 0xffffffff then some "SSA instruction count exceeds UInt32"
  else s.failure?

-- The generated apply procedures write argument rows through the same
-- encoder as user code and must refuse the same unrepresentable rows.
private def finishApply (name : String) (arity : Nat) (st : LowerSt) : SinterFunc :=
  if let some msg := loweringError? st then
    SinterFunc.ofSlots (name ++ ": " ++ msg) 0 .i64 #[] #[] #[] #[]
  else
    let (blocks,slots,args) := canonicalizeFuncBlocks st
    SinterFunc.ofSlots name arity.toUInt8 .i64 st.regTypes blocks slots args

private abbrev PapTarget := AnfFunDecl × Nat

/-- The arity check fixes the capture count for a whole group. Release
    the shell exactly once, before branching to a target-specific call. -/
private def takeCaptures (k : Nat) (clos isUnique : VReg)
    (supplied : List VReg) : LowerM (List VReg) := do
  let capRegs ← (List.range (k - supplied.length)).mapM fun i =>
    emitHeapLoad clos (8 * (i + 2)).toUInt32
  let uRel ← reserve
  let sRel ← reserve
  let callBlk ← reserve
  branch isUnique uRel sRel
  enter uRel
  let _ ← emitCallSlot runtimeFreeShellIdx [clos]
  jump callBlk
  enter sRel
  capRegs.forM emitDup
  let _ ← emitCallSlot runtimeDropIdx [clos]
  jump callBlk
  enter callBlk
  return capRegs ++ supplied

private def callTarget (baseFuncs : Nat) (args : List VReg) (decl : AnfFunDecl)
    (fIdx : Nat) : LowerM Unit := do
  -- The dispatcher and its captures use the generic tagged ABI. Adapt the
  -- typed direct call on both sides, including the borrowed cleanup.
  let layout := decl.layout.index
  let pairs := decl.params.zip args
  let allArgs ← pairs.mapM fun ((v,_),r) =>
    if layout.wide.contains v then takeWord r else pure r
  let borrowedToDrop := pairs.filterMap fun ((v,bm),r) =>
    if layout.wide.contains v || layout.scalarParams.contains v then none else
      match bm with | .borrowed => some r | .owned => none
  if allArgs.length ≤ 5 && borrowedToDrop.isEmpty && !layout.wideResult then
    let (aOff, aCnt) ← pushArgRegs allArgs
    sealAllocatedBlock (.tailCall (baseFuncs + fIdx).toUInt16 aOff aCnt (← get).liveTok)
  else
    let res ← emitCallSlot (baseFuncs + fIdx).toUInt16 allArgs
    borrowedToDrop.forM emitDrop
    -- A polymorphic caller can put the result straight into a list or
    -- array. Match the generic storage convention even when the caller
    -- does not know the result type. Typed callers accept both forms.
    let res ← match decl.layout.result with
      | .rawWord bits => if bits ≤ 32 then emitTag res else boxWord res
      | rep => if rep.wide then boxWord res else pure res
    sealAllocatedBlock (.ret .i64 res (← get).liveTok)

/-- Sorted, sparse target numbers. A pivot chooses a subtree, never a
    target. Only the final equality check authorizes a direct transfer. -/
private def dispatchTree {α : Type} (index : VReg) (key : α → Nat)
    (leaf : α → LowerM Unit) : Nat → List α → LowerM Unit
  | 0, _ | _, [] => sealAllocatedBlock (.trap 91)
  | _, [x] => leaf x
  | fuel+1, xs => do
    let mid := xs.length / 2
    let some pivot := xs[mid]? | sealAllocatedBlock (.trap 91)
    let l ← reserve
    let r ← reserve
    branch (← cmp .ult index (← emitConst (key pivot).toUInt64)) l r
    enter l
    dispatchTree index key leaf fuel (xs.take mid)
    enter r
    dispatchTree index key leaf fuel (xs.drop mid)

private def dispatchCalls (base : Nat) (index : VReg) (args : List VReg)
    (targets : List PapTarget) : LowerM Unit := do
  let bad ← reserve
  let hit := fun (decl,i) => do
    let ok ← reserve
    branch (← cmp .eq index (← emitConst (Nat.toUInt64 i))) ok bad
    enter ok
    callTarget base args decl i
  dispatchTree index Prod.snd hit (targets.length+1) targets
  enter bad
  sealAllocatedBlock (.trap 91)

private structure ApplyChunk where
  arity : Nat
  targets : List PapTarget
  proc : Nat
  -- Up to four arguments plus the target number fit the native ABI.
  -- For larger arities keep the closure intact until the leaf.
  supplied : Nat

private def chunksFor (targets : List PapTarget) (first : Nat) (counts : List Nat) :
    List ApplyChunk := Id.run do
  if targets.length <= 32 then return []
  let mut chunks := #[]
  for k in (targets.map fun t => t.1.params.length).eraseDups do
    let group := targets.filter fun t => t.1.params.length == k
    for supplied in (if k < 5 then [0] else counts.filter (· <= k)) do
      for j in [0:(group.length + 31) / 32] do
        let xs := (group.drop (32*j)).take 32
        chunks := chunks.push (ApplyChunk.mk k xs (first + chunks.size) supplied)
  return chunks.toList

private def buildLeaf (base : Nat) (profileHeap : Bool) (chunk : ApplyChunk) : SinterFunc :=
  let arity := 1 + (if chunk.supplied == 0 then chunk.arity else chunk.supplied)
  let act : LowerM Unit := do
    let vs := List.range arity
    let (b,rs,t,o,c) ← allocBlockHeader vs
    startAllocatedBlock b vs rs t o c
    emitObs
    if chunk.supplied == 0 then
      dispatchCalls base rs[0]! rs.tail chunk.targets
    else
      let clos := rs[0]!
      let idx ← aluImm .and64 (← aluImm .lshr64 (← emitHeapLoad clos 8) 1) 0xffff
      let uniq ← cmp .eq (← emitHeapLoad clos 0) (← emitConst 1) true
      let args ← takeCaptures chunk.arity clos uniq rs.tail
      dispatchCalls base idx args chunk.targets
  let (_,st) := act.run { baseFuncs := base, profileHeap }
  finishApply s!"__sinter_apply_leaf_{chunk.proc}" arity st

private def emitApplyDispatch (base : Nat) (clos index arity uniq : VReg)
    (supplied : List VReg) (targets : List PapTarget) (chunks : List ApplyChunk) : LowerM Unit := do
  let arities := (targets.map fun t => t.1.params.length).eraseDups
  for k in arities do
    let ok ← reserve
    let next ← reserve
    branch (← cmp .eq arity (← emitConst k.toUInt64)) ok next
    enter ok
    if chunks.isEmpty then
      let args ← takeCaptures k clos uniq supplied
      dispatchCalls base index args (targets.filter fun t => t.1.params.length == k)
    else
      let leaves := chunks.filter fun c =>
        c.arity == k && (c.supplied == 0 || c.supplied == supplied.length)
      let args ← if k < 5 then do pure (index :: (← takeCaptures k clos uniq supplied))
        else pure (clos :: supplied)
      let route := fun (c : ApplyChunk) => do
        let (a,n) ← pushArgRegs args
        sealAllocatedBlock (.tailCall c.proc.toUInt16 a n (← get).liveTok)
      dispatchTree index (fun c => c.targets.head!.2) route (leaves.length+1) leaves
    enter next
  sealAllocatedBlock (.trap 91)

/-- Synthesize the module-level native PAP single-argument dispatcher `__sinter_apply_1(clos, arg)`:
    - Unpacks `fIdx`, `arity`, `ncap` from tagged `[clos + 8]`;
    - On under-application (`ncap + 1 < arity`), allocates a new `closureObjTag` cell with `ncap + 2`
      fields, copies `captured[0..ncap-1]` (recycling `clos`'s shell with `0` `dup`s when `rc == 1`,
      or `dup`ping captured values and decrementing `clos.rc` when `rc > 1`), appends `arg`, and
      returns the new PAP;
    - On exact saturation (`ncap + 1 == arity`), dispatches via balanced binary search over `fIdx`
      directly to the target procedure (`tailCall` for up to five owned parameters; `call` + post-call
      `drop` for borrowed params). -/
private def buildUnary (baseFuncs : Nat) (cands : List PapTarget)
    (chunks : List ApplyChunk := []) (profileHeap := false) : SinterFunc :=
  let act : LowerM Unit := do
    let (b0, pRegs, tokP, pOff, pCnt) ← allocBlockHeader [0, 1]
    startAllocatedBlock b0 [0, 1] pRegs tokP pOff pCnt
    emitObs
    let clos := pRegs[0]!
    let arg  := pRegs[1]!
    let hdr ← emitHeapLoad clos 0
    let metaW ← emitHeapLoad clos 8
    let fIdxR  ← aluImm .and64 (← aluImm .lshr64 metaW 1) 0xFFFF
    let arityR ← aluImm .and64 (← aluImm .lshr64 metaW 17) 0xFFFF
    let ncapR  ← aluImm .and64 (← aluImm .lshr64 metaW 33) 0xFFFF
    let newNcap ← aluImm .add64 ncapR 1
    let isUnique ← cmp .eq hdr (← emitConst 1) true
    let isUnder  ← cmp .ult newNcap arityR
    let underBlk ← reserve
    let satBlk ← reserve
    branch isUnder underBlk satBlk
    -- Under-application path: allocate `(ncap + 2)`-field closure and copy captured values + `arg`
    enter underBlk
    let newNf ← aluImm .add64 newNcap 1
    let fits ← reserve
    let oversized ← reserve
    branch (← cmp .ule newNf (← emitConst 255)) fits oversized
    enter oversized
    sealAllocatedBlock (.trap 10)
    enter fits
    let newPtr ← emitCallSlot runtimeAllocIdx [← emitConst closureObjTag.toUInt64, newNf]
    let newMeta ← alu .add64 metaW (← emitConst 0x200000000)
    emitHeapStore newPtr newMeta 8
    let copyHdr ← reserve true
    let copyBody ← reserve
    let copyDup ← reserve
    let copyStore ← reserve
    let copyDone ← reserve
    jump copyHdr [← emitConst 0]
    enter copyHdr
    emitObs
    let iR := copyHdr.regs[0]!
    let more ← cmp .ult iR ncapR
    branch more copyBody copyDone
    enter copyBody
    let byteOff ← aluImm .shl64 (← aluImm .add64 iR 2) 3
    let srcAddr ← alu .add64 clos byteOff
    let capVal ← emitHeapLoad srcAddr 0
    branch isUnique copyStore copyDup
    enter copyDup
    emitDup capVal
    jump copyStore
    enter copyStore
    let dstAddr ← alu .add64 newPtr byteOff
    emitHeapStore dstAddr capVal 0
    let iNext ← aluImm .add64 iR 1
    jump copyHdr [iNext]
    enter copyDone
    let argOff ← aluImm .shl64 (← aluImm .add64 newNcap 1) 3
    let argAddr ← alu .add64 newPtr argOff
    emitHeapStore argAddr arg 0
    let freeUniq ← reserve
    let decShared ← reserve
    let retNew ← reserve
    branch isUnique freeUniq decShared
    enter freeUniq
    let _ ← emitCallSlot runtimeFreeShellIdx [clos]
    jump retNew
    enter decShared
    let _ ← emitCallSlot runtimeDropIdx [clos]
    jump retNew
    enter retNew
    sealAllocatedBlock (.ret .i64 newPtr (← get).liveTok)
    -- Exact saturation path: balanced binary-search dispatch over `fIdx`
    enter satBlk
    let valid ← reserve
    let bad ← reserve
    branch (← cmp .eq newNcap arityR) valid bad
    enter bad
    sealAllocatedBlock (.trap 91)
    enter valid
    let supplied := [arg]
    emitApplyDispatch baseFuncs clos fIdxR arityR isUnique supplied cands chunks
  let (_, st) := act.run { baseFuncs, profileHeap }
  finishApply "__sinter_apply_1" 2 st

/-- The exact path transfers captures once. Other applications retain
    the unary semantics, including when the first result is a closure. -/
private def buildMulti (base k : Nat) (unary : UInt16)
    (targets : List PapTarget) (chunks : List ApplyChunk) (profileHeap : Bool) : SinterFunc :=
  let act : LowerM Unit := do
    let params := List.range (k+1)
    let (b,regs,t,o,c) ← allocBlockHeader params
    startAllocatedBlock b params regs t o c
    emitObs
    let clos := regs[0]!
    let args := regs.tail
    let papMeta ← emitHeapLoad clos 8
    let arity ← aluImm .and64 (← aluImm .lshr64 papMeta 17) 0xffff
    let count ← aluImm .and64 (← aluImm .lshr64 papMeta 33) 0xffff
    let exactBlk ← reserve
    let fallback ← reserve
    branch (← cmp .eq (← aluImm .add64 count k.toUInt32) arity) exactBlk fallback
    enter fallback
    let v ← args.foldlM (fun f x => emitCallSlot unary [f,x]) clos
    sealAllocatedBlock (.ret .i64 v (← get).liveTok)
    enter exactBlk
    let index ← aluImm .and64 (← aluImm .lshr64 papMeta 1) 0xffff
    let uniq ← cmp .eq (← emitHeapLoad clos 0) (← emitConst 1) true
    let cands := targets.filter fun (d,_) => k <= d.params.length
    emitApplyDispatch base clos index arity uniq args cands chunks
  let (_,st) := act.run { baseFuncs := base, profileHeap }
  finishApply ("__sinter_apply_" ++ toString k) (k+1) st

private structure PapUses where
  targets : ByteArray := .empty
  two : Bool := false
  three : Bool := false

mutual
private def collectPap (u : PapUses) : AnfExp → PapUses
  | .letVal _ rhs rest _ =>
    let v := match rhs with
      | .mkPap i .. => if i < u.targets.size then { u with targets := u.targets.set! i 1 } else u
      | .applyN _ xs => { u with two := u.two || xs.length == 2, three := u.three || xs.length == 3 }
      | _ => u
    collectPap v rest
  | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => collectPap u b
  | .ifScalar _ t f | .jp _ _ t f => collectPap (collectPap u t) f
  | .cases _ alts d =>
    let v := collectPapAlts u alts
    match d with | some b => collectPap v b | none => v
  | _ => u
private def collectPapAlts (u : PapUses) : List AnfAlt → PapUses
  | [] => u
  | .mk _ _ _ b :: rest => collectPapAlts (collectPap u b) rest
end

-- Filtering the indexed declarations emits each target once, in order.
private def papTargets (ds : List AnfFunDecl) (u : PapUses) :=
  ds.zipIdx.filter fun (d,i) => u.targets[i]! == 1 && !d.params.isEmpty

def buildApply1Func (base : Nat) (ds : List AnfFunDecl) : SinterFunc :=
  buildUnary base (papTargets ds (ds.foldl (fun u d => collectPap u d.body) {targets := ⟨Array.replicate ds.length 0⟩}))

mutual
def hasSelfTail (i : Nat) : AnfExp → Bool
  | .tailCall f _ => f == i
  | .letVal _ _ b _ | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => hasSelfTail i b
  | .jp _ _ a b | .ifScalar _ a b => hasSelfTail i a || hasSelfTail i b
  | .cases _ alts d => hasSelfAlt i alts || (match d with
      | some b => hasSelfTail i b | none => false)
  | _ => false

private def hasSelfAlt (i : Nat) : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: rest => hasSelfTail i b || hasSelfAlt i rest
end

private def startTailLoop (i : Nat) (vs : List AnfVar) (rs : List VReg) (body : AnfExp) : LowerM Unit := do
  let layout := (← get).layout
  let uses := if layout.wide.isEmpty then {} else floatUses body {}
  let floats := vs.filter fun v => layout.wide.contains v && uses.inputs.contains v
  let positions := vs.zipIdx.filterMap fun (v,j) => if floats.contains v then some j else none
  let constants ← uses.literals.mapM fun n => do
    let r ← emitFloat .fromUInt (.scalar n) (.scalar 0)
    return (n,r)
  modify fun s => { s with floatArgs := positions, floatConstants := constants }
  let initial ← (vs.zip rs).mapM fun (v,r) =>
    if floats.contains v then resolveFloat (.var v) else pure r
  let (header,params,tok,off,cnt) ← allocBlockHeader vs floats
  let (a,n) ← pushArgRegs initial
  sealAllocatedBlock (.br header a n (← get).liveTok)
  startAllocatedBlock header vs params tok off cnt (← get).layout.scalarParams
  modify fun s => { s with tailLoop := some (i,header) }
  loopObs .selfTail

/- A linear send consumes a unique packet and pointer equality observes
   sharing. Keep producers fresh across calls in either case. -/
mutual
private def needsFreshObjects : AnfExp → Bool
  | .letVal _ (.runtimeCall op _) b _ =>
    op.observesIdentity || op.observesOwnership || needsFreshObjects b
  | .letVal _ _ b _ | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => needsFreshObjects b
  | .ifScalar _ l r | .jp _ _ l r => needsFreshObjects l || needsFreshObjects r
  | .cases _ as d => armsNeedFreshObjects as || (match d with | some b => needsFreshObjects b | none => false)
  | _ => false

private def armsNeedFreshObjects : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: rest => needsFreshObjects b || armsNeedFreshObjects rest
end

mutual
private def dropSites : AnfExp → Nat
  | .drop _ b => 1 + dropSites b
  | .letVal _ _ b _ | .dup _ b | .dropReuse _ b | .reset _ _ _ _ b => dropSites b
  | .jp _ _ a b | .ifScalar _ a b => dropSites a + dropSites b
  | .cases _ as d => dropsInArms as + (match d with | some b => dropSites b | none => 0)
  | _ => 0
private def dropsInArms : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ _ b :: rest => dropSites b + dropsInArms rest
end

mutual
private def expNeedsLocalRow : AnfExp → Bool
  | .reset .. => true
  | .letVal _ (.ctorBox _ args) body _ =>
    args.length <= 8 || expNeedsLocalRow body
  | .letVal _ (.mkPap _ _ args) body _ =>
    args.length < 8 || expNeedsLocalRow body
  | .letVal _ _ body _ | .dup _ body | .drop _ body | .dropReuse _ body => expNeedsLocalRow body
  | .ifScalar _ t f | .jp _ _ t f => expNeedsLocalRow t || expNeedsLocalRow f
  | .cases _ alts d =>
    altsNeedLocalRow alts || match d with | some b => expNeedsLocalRow b | none => false
  | _ => false

private def altsNeedLocalRow : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: rest => expNeedsLocalRow b || altsNeedLocalRow rest
end

def lowerWithOrigins (enabled : Bool) (table : ClosedTable)
    (runtimeSize : Nat) (d : AnfFunDecl) (_fuel : Nat := 512)
    (fuse : PrefixLowering := noFusion) (applyFnIdx : Option UInt16 := none)
    (tmcSelf : Option Nat := none) (wideArgs : Array (List Bool) := #[])
    (self : Option Nat := none) (decls : Array AnfFunDecl := #[])
    (applyTwo applyThree dropFn : Option UInt16 := none)
    (join : JoinLowering := ordinaryJoin) (profileHeap := false) : LoopOrigins × SinterFunc × ClosedTable :=
  let paramVars := d.params.map Prod.fst
  let hasRt := runtimeSize >= 7
  let layout := d.layout
  let idx := if hasRt then layout.index else {}
  let act : LowerM Unit := do
    if paramVars.length > 255 then
      return ← rejectLowering "function arity exceeds the SSA calling convention"
    if d.signature.result == .v128 || layout.slots.any (fun (_,r,_) => r == .v128) then
      return ← rejectLowering "v128 requires a vector calling convention"
    let (b0, pRegs, tokP, pOff, pCnt) ← allocBlockHeader paramVars
    startAllocatedBlock b0 paramVars pRegs tokP pOff pCnt layout.scalarParams
    emitObs
    if tmcSelf.isNone && runtimeSize > runtimeTransferIdx.toNat && expNeedsLocalRow d.body then
      let zero ← emitConst 0
      let row ← emitLocalRow zero
      modify fun s => { s with localRowReg := some row }
    match tmcSelf, self with
    | some f, _ => if hasRt then startTmc f paramVars pRegs
    | none, some f => if hasSelfTail f d.body then startTailLoop f paramVars pRegs d.body
    | _, _ => pure ()
    let fusion := if hasRt && !idx.wide.isEmpty then comparePrefix true else fuse
    lowerExpInBlock hasRt d.body fusion join
  let (_, st) := act.run { baseFuncs := runtimeSize, profileHeap, applyFnIdx, applyTwo, applyThree, wideArgs, decls, dropFn,
                            closed := { enabled, table },
                            layout := idx }
  if let some msg := loweringError? st then
    ([], SinterFunc.ofSlots (d.name ++ ": " ++ msg) 0 .i64 #[] #[] #[] #[], table)
  else
  let (cBlocks, cSlots, cArgs) := canonicalizeFuncBlocks st
  (st.loopOrigins, SinterFunc.ofSlots d.name paramVars.length.toUInt8 .i64 st.regTypes cBlocks cSlots cArgs,
    st.closed.table)

def lowerWithConstants (enabled : Bool) (table : ClosedTable)
    (runtimeSize : Nat) (d : AnfFunDecl) (_fuel : Nat := 512)
    (fuse : PrefixLowering := noFusion) (applyFnIdx : Option UInt16 := none)
    (tmcSelf : Option Nat := none) (wideArgs : Array (List Bool) := #[])
    (self : Option Nat := none) (decls : Array AnfFunDecl := #[])
    (applyTwo applyThree dropFn : Option UInt16 := none) : SinterFunc × ClosedTable :=
  (lowerWithOrigins enabled table runtimeSize d _fuel fuse applyFnIdx tmcSelf wideArgs self decls
    applyTwo applyThree dropFn).2

/-- Lower a single `AnfFunDecl` into a `SinterFunc` (`ObservePt` emitted at procedure entry so mutual
    tail-calls and self-loops satisfy `checkObserveBounded`). -/
def lowerAnfDecl (runtimeFuncs : Array SinterFunc) (d : AnfFunDecl) (fuel : Nat := 512)
    (fuse : PrefixLowering := noFusion) (applyFnIdx : Option UInt16 := none)
    (tmcSelf : Option Nat := none) (wideArgs : Array (List Bool) := #[])
    (self : Option Nat := none) (decls : List AnfFunDecl := [])
    (applyTwo applyThree : Option UInt16 := none) : SinterFunc :=
  (lowerWithConstants (!needsFreshObjects d.body) [] runtimeFuncs.size d fuel fuse applyFnIdx tmcSelf
    wideArgs self decls.toArray applyTwo applyThree).1

/-- The information read across an ANF call by ownership and SSA lowering.
A stub has no executable body. The table retains the caller's slot numbering. -/
structure CallABI where
  modes : List BorrowMode
  wide : List Bool
  result : SlotRep
  returns : Option ResultShape
  deriving DecidableEq, Inhabited

def CallABI.ofDecl (d : AnfFunDecl) : CallABI :=
  ⟨d.params.map Prod.snd, d.paramReps.map SlotRep.wide, d.signature.result, d.signature.returns⟩

def CallABI.stub (a : CallABI) : AnfFunDecl :=
  { name := "", params := a.modes.zipIdx.map fun (b,i) => (i,b)
    body := .ret (.scalar 0)
    signature := {result := a.result, returns := a.returns
                  slots := a.wide.zipIdx.filterMap fun (w,i) => if w then some (i,.rawWord 64,false) else none} }

theorem stub_modes (a : CallABI) : a.stub.params.map Prod.snd = a.modes := by
  simp [CallABI.stub, List.map_map, Function.comp_def]

structure CallTable where
  abis : List CallABI
  stubs : Array AnfFunDecl
  wide : Array (List Bool)
  spec : stubs = (abis.map CallABI.stub).toArray ∧ wide = (abis.map (·.wide)).toArray

def CallTable.make (ds : List AnfFunDecl) : CallTable :=
  let abis := ds.map CallABI.ofDecl
  ⟨abis,(abis.map CallABI.stub).toArray,(abis.map (·.wide)).toArray,rfl,rfl⟩

theorem CallTable.ext {a b : CallTable} (h : a.abis = b.abis) : a = b := by
  cases a with | mk _ _ _ sa =>
    cases b with | mk _ _ _ sb =>
      simp only at h
      obtain ⟨rfl,rfl⟩ := sa
      obtain ⟨rfl,rfl⟩ := sb
      cases h
      rfl

/-- Closed constants and outlined helper indices are module-local too. -/
structure LowerContext where
  enabled : Bool
  table : ClosedTable
  runtimeSize : Nat
  fuel : Nat
  applyOne : Option UInt16
  self : Nat
  applyTwo : Option UInt16
  applyThree : Option UInt16
  drop : Option UInt16
  deriving DecidableEq

def lowerOneWithOrigins (fuse : PrefixLowering) (tmc : Nat → AnfFunDecl → Bool)
    (calls : CallTable) (c : LowerContext) (d : AnfFunDecl) (join : JoinLowering := ordinaryJoin) (profileHeap := false) : LoopOrigins × SinterFunc × ClosedTable :=
  let loop := if tmc c.self d then some c.self else none
  lowerWithOrigins c.enabled c.table c.runtimeSize d c.fuel fuse c.applyOne loop
    calls.wide (some c.self) calls.stubs c.applyTwo c.applyThree c.drop join profileHeap

def lowerOne (fuse : PrefixLowering) (tmc : Nat → AnfFunDecl → Bool)
    (calls : CallTable) (c : LowerContext) (d : AnfFunDecl) : SinterFunc × ClosedTable :=
  (lowerOneWithOrigins fuse tmc calls c d).2

abbrev LowerStep (σ : Type) :=
  σ → CallTable → LowerContext → AnfFunDecl → σ × SinterFunc × ClosedTable

abbrev LowerRows (σ : Type) :=
  LowerStep σ → σ → CallTable → (ClosedTable → AnfFunDecl → Nat → LowerContext) →
    List (AnfFunDecl × Nat) → σ × List SinterFunc × ClosedTable

/-- Lower a complete `ANF-Perceus` module (linking `runtimeFuncs` at `0..k-1` when provided, and
    appending `__sinter_apply_1` automatically whenever `hasRuntime && modHasApplyN m`) into a
    `SinterModule`. -/
def lowerModuleWith {σ : Type} (state : σ)
    (step : LowerStep σ)
    (m : AnfModule) (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 512)
    (fuse : PrefixLowering := noFusion) (bare : σ → LoopOrigins → σ := fun s _ => s)
    (rows : LowerRows σ := fun run initial calls context ds =>
      ds.foldl (init := (initial, [], [])) fun (st,fs,table) (d,i) =>
        let (st,fn,table') := run st calls (context table d i) d
        (st, fn :: fs, table'))
    (bareMap : ((AnfFunDecl × Nat) → LoopOrigins × SinterFunc × ClosedTable) →
        List (AnfFunDecl × Nat) → List (LoopOrigins × SinterFunc × ClosedTable) := List.map)
    (profileHeap := false)
    : σ × SinterModule :=
  let hasRt := runtimeFuncs.size >= 7
  -- A drop expands to seven blocks, including the shallow drain. Share
  -- exactly that implementation in procedures with many release sites.
  -- Keep all existing procedure and PAP target indices stable.
  let outline := fun (d : AnfFunDecl) => decide (dropSites d.body ≥ (if d.layout.hasFloat then 8 else 4))
  let share := hasRt && m.funcs.any outline
  let dropIdx := (runtimeFuncs.size + m.funcs.length).toUInt16
  let needApply := hasRt && modHasApplyN m
  let applyIdx? : Option UInt16 :=
    if needApply then some (dropIdx + (if share then 1 else 0)) else none
  let wideArgs := if hasRt then (m.funcs.map fun d =>
    d.paramReps.map SlotRep.wide).toArray else #[]
  let use := if needApply then m.funcs.foldl (fun u d => collectPap u d.body) {targets := ⟨Array.replicate m.funcs.length 0⟩} else {}
  let unary := applyIdx?.getD noReg
  let two := if use.two then some (unary + 1) else none
  let three := if use.three then some (unary + (if use.two then 2 else 1)) else none
  let canIntern := !m.funcs.any (fun d => needsFreshObjects d.body)
  let (state,userFuncs) := if hasRt then
      let abis := CallTable.make m.funcs
      let context := fun table d i => (⟨canIntern, table, runtimeFuncs.size, fuel, applyIdx?, i, two, three,
        if share && outline d then some dropIdx else none⟩ : LowerContext)
      let (st,fs,_) := rows step state abis context m.funcs.zipIdx
      (st,fs.reverse.toArray)
    else
      let lower : AnfFunDecl × Nat → LoopOrigins × SinterFunc × ClosedTable := fun (d,i) =>
        lowerWithOrigins (!needsFreshObjects d.body) [] runtimeFuncs.size d fuel fuse
          applyIdx? none wideArgs (some i) #[] two three
      (bareMap lower m.funcs.zipIdx).foldl (init := (state,#[])) fun (st,fs) (origins,fn,_) =>
        (bare st origins,fs.push fn)
  let userFuncs := if !share then userFuncs else
    userFuncs.push (lowerAnfDecl runtimeFuncs {
      name := "__sinter_release", params := [(0,.owned)], body := .drop 0 (.ret (.scalar 0)) })
  -- Apply dispatchers are generated outside the per-declaration step.
  -- A raw result can need a fresh box even in a split dispatch leaf,
  -- so every helper must inherit the caller’s heap profiling mode.
  let extraFuncs := if !needApply then #[] else
    let targets := papTargets m.funcs use
    let counts := [1] ++ (if use.two then [2] else []) ++ (if use.three then [3] else [])
    let chunks := chunksFor targets (unary.toNat + counts.length) counts
    let roots := counts.map fun k =>
      if k == 1 then buildUnary runtimeFuncs.size targets chunks profileHeap
      else buildMulti runtimeFuncs.size k unary targets chunks profileHeap
    (roots ++ chunks.map (buildLeaf runtimeFuncs.size profileHeap)).toArray
  -- Never silently wrap a callee index into a different procedure.
  if runtimeFuncs.size + userFuncs.size + extraFuncs.size > 65535 then
    (state,{ funcs := #[], entryFunc := noReg })
  else
    (state,{ funcs := runtimeFuncs ++ userFuncs ++ extraFuncs
             entryFunc := (runtimeFuncs.size + m.entryFunc).toUInt16 })

def lowerAnfToSinterModule (m : AnfModule) (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 512)
    (fuse : PrefixLowering := noFusion)
    (tmc : Nat → AnfFunDecl → Bool := fun _ _ => false) : SinterModule :=
  (lowerModuleWith () (fun _ a c d => ((),lowerOne fuse tmc a c d)) m runtimeFuncs fuel fuse).2

end LowerM

export LowerM (lowerAnfDecl lowerAnfToSinterModule)

end Sinter.Perceus
