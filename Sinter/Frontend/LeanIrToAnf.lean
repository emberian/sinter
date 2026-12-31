/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionMiddle
import Sinter.Ir.WfFast

/-! A word ABI for the explicit ownership IR. Names are Init names, including
numeric components. No environment, declaration extension or compiler import
is needed. The input is already in ANF and has already had RC inserted. -/
set_option autoImplicit false
namespace Sinter.Frontend.LambdaRcIr
open Sinter.Ir

inductive IrType where
  | float | uint8 | uint16 | uint32 | uint64 | usize | erased | object | tobject | float32
  | struct (name : Option Lean.Name) (fields : Array IrType)
  | union (name : Lean.Name) (fields : Array IrType)
  | tagged | void
  deriving Inhabited, BEq

structure IrParam where
  x : Nat
  borrow : Bool
  ty : IrType
  deriving Inhabited

structure IrCtor where
  name : Lean.Name
  cidx : Nat
  size : Nat := 0
  usize : Nat := 0
  ssize : Nat := 0
  deriving Inhabited, BEq

inductive IrArg where
  | var (x : Nat)
  | erased
  deriving Inhabited, BEq

inductive IrLit where
  | num (n : Nat)
  | str (s : String)
  deriving Inhabited, BEq

inductive IrExpr where
  | ctor (info : IrCtor) (ys : Array IrArg)
  | reset (n x : Nat)
  | reuse (x : Nat) (info : IrCtor) (update : Bool) (ys : Array IrArg)
  | proj (i x : Nat)
  | uproj (i x : Nat)
  | sproj (i offset x : Nat)
  | fap (f : Lean.Name) (ys : Array IrArg)
  | pap (f : Lean.Name) (ys : Array IrArg)
  | ap (x : Nat) (ys : Array IrArg)
  | box (ty : IrType) (x : Nat)
  | unbox (x : Nat)
  | lit (v : IrLit)
  | isShared (x : Nat)
  deriving Inhabited

inductive IrFnBody where
  | vdecl (x : Nat) (ty : IrType) (e : IrExpr) (k : IrFnBody)
  | jdecl (j : Nat) (ps : Array IrParam) (v k : IrFnBody)
  | set (x i : Nat) (y : IrArg) (k : IrFnBody)
  | uset (x i y : Nat) (k : IrFnBody)
  | sset (x i offset y : Nat) (ty : IrType) (k : IrFnBody)
  | setTag (x tag : Nat) (k : IrFnBody)
  | inc (x n : Nat) (check persistent : Bool) (k : IrFnBody)
  | dec (x n : Nat) (check persistent : Bool) (k : IrFnBody)
  | del (x : Nat) (k : IrFnBody)
  | case (tid : Lean.Name) (x : Nat) (ty : IrType) (alts : List (Option IrCtor × IrFnBody))
  | ret (a : IrArg)
  | jmp (j : Nat) (ys : Array IrArg)
  | unreachable
  deriving Inhabited

inductive IrDecl where
  | fdecl (name : Lean.Name) (ps : Array IrParam) (ty : IrType) (body : IrFnBody) (maxVar : Nat)
  | extern (name : Lean.Name) (ps : Array IrParam) (ty : IrType)
  deriving Inhabited

def IrType.scalar : IrType → Bool
  | .uint8 | .uint16 | .uint32 | .uint64 | .usize => true
  | _ => false

-- Floats travel through the interpreter, joins and raw calls as IEEE bits.
-- Keep them distinct from integer scalars for arithmetic and case selection.
def IrType.floating (t : IrType) := t == .float || t == .float32

private def heapBox (t : IrType) := t == .uint64 || t == .usize || t.floating

private def word : IrType → Bool
  | .struct .. | .union .. => false
  | _ => true

/-- The ABI of each import is a raw module call. Arguments are ordered
left-to-right. Direct calls carry the source type at each use site, including
world tokens, with none for an erased operand. Closure arguments are boxed.
Calls, including reads of mutable headers, advance the token. -/
inductive Import where
  | tag
  | heapTag
  | read (offset : Nat) (ty : IrType)
  | write (offset : Nat) (ty : IrType)
  | rc (inc : Bool) (n : Nat) (check persistent : Bool)
  | del
  | reset (n : Nat)
  | ctor (info : IrCtor) (reuse : Option Bool)
  | shared
  | box (ty : IrType)
  | literal (s : String)
  | fap (name : Lean.Name) (ty : IrType) (args : Array (Option IrType))
  | pap (name : Lean.Name) (erased : Array Bool)
  | ap (erased : Array Bool)
  deriving Inhabited, BEq

def Import.arity : Import → Nat
  | .write .. => 2
  | .ctor i r => i.size + (if r.isSome then 1 else 0)
  | .literal .. => 0
  | .fap _ _ a | .pap _ a => a.size
  | .ap a => a.size + 1
  | _ => 1

/-- Fail closed if evaluated without a host. Native linkers resolve the
suffix by function index, never by inspecting instruction bytes. -/
private def signature (imp : Import) : SinterFunc :=
  let n := imp.arity
  SinterFunc.ofSlots "λrc.import" n.toUInt8 .i64 ((Array.replicate n .i64).push .tok)
    #[⟨0,1,0,n.toUInt8,n.toUInt16⟩] #[.trap 0] ((Array.range n).map Nat.toUInt16)

abbrev Labels := List (Nat × UInt16)
structure Lifted where
  ir : SinterModule
  imports : Array Import
  labels : Labels

/-- A source variable always has the same word register. Tokens and
temporaries are allocated strictly above the source bank. -/
def reg (x : Nat) : VReg := (x - 1).toUInt16
def params (ps : Array IrParam) := ps.toList.map fun p => reg p.x

private structure Build where
  types : Array ValTy
  code : Array SinterSlot := #[]
  blocks : Array SinterBlock := #[]
  args : Array VReg := #[]
  imports : Array Import := #[]
  token : VReg := 0
  sourceTypes : Array IrType
  labels : Labels := []
  pending : Array (Nat × Nat) := #[]

private abbrev Emit := StateT Build Option

private def fresh (ty := ValTy.i64) : Emit VReg := do
  guard ((← get).types.size < 65535)
  modifyGet fun s => (s.types.size.toUInt16,{s with types := s.types.push ty})

private def emit (op : SinterSlot) : Emit Unit :=
  modify fun s => {s with code := s.code.push op}

private def saveArgs (xs : Array VReg) : Emit UInt16 := do
  guard (xs.size ≤ 255 && (← get).args.size + xs.size ≤ 65535)
  modifyGet fun s => (s.args.size.toUInt16,{s with args := s.args ++ xs})

private def start (ps : Array IrParam) : Emit UInt16 := do
  let off ← saveArgs (params ps).toArray
  let t ← fresh .tok
  guard ((← get).blocks.size < 65535)
  modifyGet fun s =>
    let b := SinterBlock.mk s.code.size.toUInt32 0 off ps.size.toUInt8 t
    let sourceTypes := ps.foldl (fun ts p => ts.set! p.x p.ty) s.sourceTypes
    (s.blocks.size.toUInt16, {s with token := t, blocks := s.blocks.push b, sourceTypes})

private def close (op : SinterSlot) : Emit Unit := do
  emit op
  modify fun s => {s with blocks := s.blocks.modify (s.blocks.size-1) (fun b =>
    {b with endOp := s.code.size.toUInt32})}

private def call (d id : VReg) (xs : Array VReg) : Emit Unit := do
  let off ← saveArgs xs
  let t ← fresh .tok
  emit (.call .i64 d t id off xs.size.toUInt8 (← get).token)
  modify fun s => {s with token := t}

private def invoke (d : VReg) (i : Import) (xs : Array VReg) : Emit Unit := do
  guard (i.arity == xs.size)
  let idx := (← get).imports.idxOf i
  if idx == (← get).imports.size then
    guard (idx < 65534)
    modify fun s => {s with imports := s.imports.push i}
  call d (idx+1).toUInt16 xs

private def literal (n : UInt64) : Emit VReg := do
  let r ← fresh
  emit (.const64 .i64 r n)
  return r

private def arg (maxVar : Nat) : IrArg → Emit VReg
  | .var x => do guard (0 < x && x ≤ maxVar); return reg x
  | .erased => literal 1

private def alu : String → Option AluOp
  | "add" => some .add64 | "sub" => some .sub64 | "mul" => some .mul64
  | "land" => some .and64 | "lor" => some .or64 | "xor" => some .xor64
  | "shiftLeft" => some .shl64 | "shiftRight" => some .lshr64
  | _ => none

private def cmp : String → Option CmpCond
  | "decEq" => some .eq | "decLt" => some .ult | "decLe" => some .ule
  | _ => none

/-- The one-instruction fragment. Keep the source operand order even
for commutative primitives, so replay does not need an equivalence oracle. -/
def primitive (ty : IrType) : IrExpr → Option Sinter.Core.Expr
  | .lit (.num n) =>
    if ty.scalar then some (.lit .i64 n.toUInt64)
    else match ty with
      | .float => some (.lit .i64 n.toFloat.toBits)
      | .float32 => some (.lit .i64 n.toFloat32.toBits.toUInt64)
      | _ => none
  | .fap (.str base op) #[.var x, .var y] => do
    guard (base == `UInt64 || base == `USize)
    if let some cc := cmp op then return .cmp cc false (reg x) (reg y)
    return .bin (← alu op) (reg x) (reg y)
  | _ => none

private def mask (ys : Array IrArg) := ys.map (· == .erased)

private def expression (name : Lean.Name) (bound : Nat) (d : VReg) (ty : IrType)
    (e : IrExpr) : Emit Unit := do
  let read := fun x => arg bound (.var x)
  if let some p := primitive ty e then
    if let .fap _ ys := e then discard <| ys.mapM (arg bound)
    return ← emit (p.slot d)
  match e with
  | .lit (.num n) =>
    guard (n < 2^63)
    emit (.const64 .i64 d (2*n+1).toUInt64)
  | .lit (.str s) => invoke d (.literal s) #[]
  | .fap f ys =>
    let xs ← ys.mapM (arg bound)
    if f == name then return ← call d 0 xs
    if let .str base op := f then
      let w := if base == `UInt8 then 8 else if base == `UInt16 then 16 else
        if base == `UInt32 then 32 else if base == `UInt64 || base == `USize then 64 else 0
      if w != 0 then
        if let #[a,b] := xs then
          if let some cc := cmp op then return ← emit (.cmp cc false d a b)
          if let some o := alu op then
            let mut rhs := b
            if op == "shiftLeft" || op == "shiftRight" then
              rhs ← fresh
              emit (.aluImm .and64 rhs b (w-1).toUInt32)
            let r ← fresh
            emit (.alu o r a rhs)
            return ← emit (.alu .and64 d r (← literal (2^w-1).toUInt64))
        if let #[a] := xs then
          if op == "complement" then return ← emit (.alu .xor64 d a (← literal (2^w-1).toUInt64))
          if op == "neg" then
            let r ← if w == 64 then pure d else fresh
            emit (.alu .sub64 r (← literal 0) a)
            if w != 64 then emit (.alu .and64 d r (← literal (2^w-1).toUInt64))
            return
    let ts := (← get).sourceTypes
    let args := ys.map fun | .erased => none | .var x => ts[x]?
    invoke d (.fap f ty args) xs
  | .pap f ys => invoke d (.pap f (mask ys)) (← ys.mapM (arg bound))
  | .ap x ys => invoke d (.ap (mask ys)) (#[← read x] ++ (← ys.mapM (arg bound)))
  | .proj i x | .uproj i x => invoke d (.read (8+8*i) ty) #[← read x]
  | .sproj i off x => invoke d (.read (8+8*i+off) ty) #[← read x]
  | .box t x =>
    guard (t.scalar || t.floating)
    if heapBox t then invoke d (.box t) #[← read x]
    else
      let r ← fresh
      emit (.aluImm .shl64 r (← read x) 1)
      emit (.aluImm .or64 d r 1)
  | .unbox x =>
    guard (ty.scalar || ty.floating)
    if heapBox ty then invoke d (.read 8 ty) #[← read x]
    else emit (.aluImm .lshr64 d (← read x) 1)
  | .isShared x => invoke d .shared #[← read x]
  | .reset n x => invoke d (.reset n) #[← read x]
  | .ctor i ys =>
    guard (i.size == ys.size && i.cidx < 244)
    if i.size + i.usize + i.ssize == 0 then emit (.const64 .i64 d (2*i.cidx+1).toUInt64)
    else invoke d (.ctor i none) (← ys.mapM (arg bound))
  | .reuse x i update ys =>
    invoke d (.ctor i (some update)) (#[← read x] ++ (← ys.mapM (arg bound)))

private def validParams (limit : Nat) (ps : Array IrParam) :=
  ps.all fun p => 0 < p.x && p.x ≤ limit && word p.ty

/-- The two ANDs in the checked-decrement guard branch past the calls
exactly when both arguments have the immediate bit set. -/
theorem dropPair_guard (a b : UInt64) :
    (evalAlu .and64 a b >>= fun t => evalAlu .and64 t 1) =
      some (if a.toNat % 2 = 1 ∧ b.toNat % 2 = 1 then 1 else 0) := by
  have lo (x : UInt64) : x &&& 1 = if x.toNat % 2 = 1 then 1 else 0 := by
    apply UInt64.toNat_inj.mp
    split <;> simp only [UInt64.toNat_and, UInt64.toNat_one, UInt64.toNat_zero,
      Nat.and_one_is_mod] <;> omega
  change some (a &&& b &&& 1) = _
  rw [UInt64.and_assoc, lo b]
  split <;> simp_all only [lo a, UInt64.and_zero, and_true, and_false, ↓reduceIte]

/-- Two adjacent checked decrements need no calls when both words are
immediate. A heap operand takes the original pair in source order. -/
private def dropPair (a b : VReg) (first second : Import) : Emit Unit := do
  let both ← fresh
  let scalar ← fresh
  emit (.alu .and64 both a b)
  emit (.aluImm .and64 scalar both 1)
  let slow := (← get).blocks.size.toUInt16
  close (.brCond scalar (slow+1) 0 0 slow 0 0 (← get).token)
  discard <| start #[]
  invoke (← fresh) first #[a]
  invoke (← fresh) second #[b]
  close (.br (slow+1) 0 0 (← get).token)
  discard <| start #[]

/-- Emit continuations before join bodies. Each branch reads its entire
argument window in the predecessor, so a jump is a parallel assignment.
Deferred labels keep even nested joins forward in block order. -/
private def lower (name : Lean.Name) (limit : Nat) (scope : List Nat)
    (b : IrFnBody) (fuel : Nat) : Emit Unit := do
  let fuel+1 := fuel | failure
  let next := fun k => lower name limit scope k fuel
  let read := fun x => arg limit (.var x)
  match b with
  | .vdecl x ty e k =>
    guard (word ty && 0 < x && x ≤ limit)
    if let .fap f ys := e then
      if let .ret (.var y) := k then
        if x == y && f == name then
          let off ← saveArgs (← ys.mapM (arg limit))
          -- Re-enter after the prologue. Give the allocator a real
          -- back edge, with the observation required on every latch.
          let s ← get
          emit (.observePt s.code.size.toUInt32 s.token)
          return ← close (.br 0 off ys.size.toUInt8 s.token)
    expression name limit (reg x) ty e
    modify fun s => {s with sourceTypes := s.sourceTypes.set! x ty}
    next k
  | .jdecl j ps v k =>
    guard (validParams limit ps && !scope.contains j)
    lower name limit (j::scope) k fuel
    guard (((← get).labels.lookup j).isNone)
    let target ← start ps
    modify fun s => {s with labels := (j,target)::s.labels}
    next v
  | .jmp j ys =>
    guard (scope.contains j)
    let off ← saveArgs (← ys.mapM (arg limit))
    modify fun s => {s with pending := s.pending.push (s.code.size,j)}
    close (.br 0 off ys.size.toUInt8 (← get).token)
  | .ret a => close (.ret .i64 (← arg limit a) (← get).token)
  | .case _ x ty alts =>
    guard (word ty && !ty.floating && !alts.isEmpty && alts.length ≤ 256)
    let mut r ← read x
    unless ty.scalar do
      let t ← fresh
      invoke t (if ty == .object then .heapTag else .tag) #[r]
      r := t
    for (a,k) in alts, n in [:alts.length] do
      if n+1 == alts.length then next k
      else
        let some i := a | failure
        guard (i.cidx < 2^32)
        let mut test := r
        if i.cidx != 0 then
          test ← fresh
          emit (.alu .xor64 test r (← literal i.cidx.toUInt64))
        let pc := (← get).code.size
        let tok := (← get).token
        close (.trap 0)
        let hit ← start #[]
        next k
        let miss ← start #[]
        modify fun s => {s with code := s.code.set! pc (.brCond test miss 0 0 hit 0 0 tok)}
  | .dec x n true p (.dec y m true q k) =>
    let fuel+1 := fuel | failure
    dropPair (← read x) (← read y) (.rc false n true p) (.rc false m true q)
    lower name limit scope k fuel
  | .inc x n check persistent k | .dec x n check persistent k =>
    invoke (← fresh) (.rc (b matches .inc ..) n check persistent) #[← read x]
    next k
  | .del x k => invoke (← fresh) .del #[← read x]; next k
  | .setTag x tag k =>
    guard (tag < 244)
    invoke (← fresh) (.write 7 .uint8) #[← read x, ← literal tag.toUInt64]
    next k
  | .set x i y k =>
    guard (i < 256)
    invoke (← fresh) (.write (8+8*i) .object) #[← read x, ← arg limit y]
    next k
  | .uset x i y k =>
    invoke (← fresh) (.write (8+8*i) .usize) #[← read x, ← read y]
    next k
  | .sset x i off y ty k =>
    guard ((ty.scalar || ty.floating) && ty != .usize)
    invoke (← fresh) (.write (8+8*i+off) ty) #[← read x, ← read y]
    next k
  | .unreachable => failure

private def build (name : Lean.Name) (ps : Array IrParam) (ty : IrType) (b : IrFnBody)
    (limit : Nat) : Emit Lifted := do
  guard (word ty && validParams limit ps)
  discard <| start ps
  lower name limit [] b 4096
  let s ← get
  let mut code := s.code
  for (pc,j) in s.pending do
    let some (.br _ off cnt t) := code[pc]? | failure
    let some dst := s.labels.lookup j | failure
    code := code.set! pc (.br dst off cnt t)
  guard (code.size < 2^32)
  let f := SinterFunc.ofSlots name.toString ps.size.toUInt8 .i64 s.types s.blocks code s.args
  let m : SinterModule := {funcs := #[f] ++ s.imports.map signature, entryFunc := 0}
  return ⟨m,s.imports,s.labels⟩

private def draft : IrDecl → Option Lifted
  | .extern .. => none
  | .fdecl name ps ty b limit => do
    guard (limit ≤ 4096)
    let init : Build := {types := Array.replicate limit .i64, sourceTypes := Array.replicate (limit+1) .void}
    return (← (build name ps ty b limit).run init).1

private def Lifted.checked (l : Lifted) : Option Lifted := do
  guard (checkModuleWfFast l.ir)
  return l

def translate (d : IrDecl) : Option Lifted := draft d >>= Lifted.checked

/-- Use the same pre-publication structured pass as native compilation,
then the fixed-layout region pass and published SSA dead-code elimination. -/
def Lifted.native (l : Lifted) : SinterModule :=
  Sinter.Core.RegionLower.middle 0 (Sinter.Opt.mapFrom 0 Sinter.Core.prepareNative l.ir)

set_option maxHeartbeats 1200000

/-! Translation validation for the functional sublanguage. A source
environment is an array of words indexed by the one-based variable IDs.
The source has no PCs, tokens, blocks, high register bank or call frames.
Only the word algebra and simultaneous substitution are shared with Sem. -/
abbrev Env := Array UInt64
abbrev Joins := List (Nat × Array IrParam × IrFnBody)

private def evalWord (ρ : Env) : Sinter.Core.Expr → Option UInt64
  | .lit _ v => some v
  | .bin op a b => evalAlu op (rdReg ρ a) (rdReg ρ b)
  | .cmp cc w a b => some (evalCmp cc w (rdReg ρ a) (rdReg ρ b))
  | _ => none

/-- Source primitives are specified by their word operations. The rules
do not consult the instruction selector or the SSA interpreter. -/
inductive WordOp (x y : UInt64) : String → UInt64 → Prop where
  | add : WordOp x y "add" (x+y)
  | sub : WordOp x y "sub" (x-y)
  | mul : WordOp x y "mul" (x*y)
  | land : WordOp x y "land" (x &&& y)
  | lor : WordOp x y "lor" (x ||| y)
  | xor : WordOp x y "xor" (x ^^^ y)
  | shl : WordOp x y "shiftLeft" (x <<< (y &&& 63))
  | shr : WordOp x y "shiftRight" (x >>> (y &&& 63))
  | eq : WordOp x y "decEq" (if x == y then 1 else 0)
  | lt : WordOp x y "decLt" (if decide (x < y) then 1 else 0)
  | le : WordOp x y "decLe" (if decide (x ≤ y) then 1 else 0)

inductive Evaluates (ρ : Env) (ty : IrType) : IrExpr → UInt64 → Prop where
  | num {n : Nat} (scalar : ty.scalar = true) : Evaluates ρ ty (.lit (.num n)) n.toUInt64
  | double {n : Nat} (ht : ty = .float) : Evaluates ρ ty (.lit (.num n)) n.toFloat.toBits
  | single {n : Nat} (ht : ty = .float32) : Evaluates ρ ty (.lit (.num n)) n.toFloat32.toBits.toUInt64
  | binary {base op x y r} (width : base = `UInt64 ∨ base = `USize)
      (value : WordOp (rdReg ρ (reg x)) (rdReg ρ (reg y)) op r) :
      Evaluates ρ ty (.fap (.str base op) #[.var x,.var y]) r

private theorem select_word {ρ ty e v} (h : Evaluates ρ ty e v) :
    ∃ op, primitive ty e = some op ∧ evalWord ρ op = some v := by
  cases h with
  | @num n scalar =>
    refine ⟨.lit .i64 n.toUInt64,?_,rfl⟩
    cases ty <;> simp only [IrType.scalar, Bool.false_eq_true] at scalar <;> rfl
  | @double n ht =>
    subst ty
    exact ⟨.lit .i64 n.toFloat.toBits,rfl,rfl⟩
  | @single n ht =>
    subst ty
    exact ⟨.lit .i64 n.toFloat32.toBits.toUInt64,rfl,rfl⟩
  | binary width value =>
    rcases width with rfl | rfl <;> cases value <;> exact ⟨_,rfl,rfl⟩

def operands (ys : Array IrArg) : Option (List VReg) :=
  ys.toList.mapM fun | .var x => some (reg x) | .erased => none

inductive Finds (j : Nat) (ps : Array IrParam) (v : IrFnBody) (outer : Joins) : Joins → Prop where
  | here : Finds j ps v outer ((j,ps,v)::outer)
  | there {i qs u js} (ne : i ≠ j) (hit : Finds j ps v outer js) :
      Finds j ps v outer ((i,qs,u)::js)

/-- Big-step evaluation. Jumps enter the declaration's lexical scope.
Binary switches test zero, with the exhaustive second arm as fallback. -/
inductive Runs : Joins → Env → IrFnBody → UInt64 → Prop where
  | ret {js ρ x} : Runs js ρ (.ret (.var x)) (rdReg ρ (reg x))
  | val {js ρ x ty e k v r} (expr : Evaluates ρ ty e v)
      (rest : Runs js (wrReg ρ (reg x) v) k r) :
      Runs js ρ (.vdecl x ty e k) r
  | cases {js ρ name x} {ty : IrType} {i : IrCtor} {a alt b r} (zero : i.cidx = 0) (scalar : ty.scalar = true)
      (arm : Runs js ρ (if rdReg ρ (reg x) == 0 then a else b) r) :
      Runs js ρ (.case name x ty [(some i,a),(alt,b)]) r
  | join {js ρ j ps v k r} (rest : Runs ((j,ps,v)::js) ρ k r) :
      Runs js ρ (.jdecl j ps v k) r
  | jump {js ρ j ys ps v outer xs r} (hit : Finds j ps v outer js)
      (args : operands ys = some xs) (arity : ps.size = xs.length)
      (body : Runs outer (bindParams ρ (params ps) (xs.map (rdReg ρ))) v r) :
      Runs js ρ (.jmp j ys) r

/-- A certificate refers to the actual decoded slots, including both
successors of every conditional and both argument windows of every jump. -/
private inductive Matches (f : SinterFunc) (ls : Labels) : UInt32 → IrFnBody → Prop where
  | ret {p : UInt32} {x t} (atPc : f.getSlot? p.toNat = some (.ret .i64 (reg x) t)) :
      Matches f ls p (.ret (.var x))
  | val {p : UInt32} {x ty e k op} (prim : primitive ty e = some op)
      (atPc : f.getSlot? p.toNat = some (op.slot (reg x))) (rest : Matches f ls (p+1) k) :
      Matches f ls p (.vdecl x ty e k)
  | cases {p : UInt32} {name x ty i a alt b l r t left right}
      (atPc : f.getSlot? p.toNat = some (.brCond (reg x) r 0 0 l 0 0 t))
      (noArgs : f.getArgs 0 0 = some [])
      (hl : f.blocks[l.toNat]? = some left) (hr : f.blocks[r.toNat]? = some right)
      (lp : f.getArgs left.paramsOff left.paramsCnt = some [])
      (rp : f.getArgs right.paramsOff right.paramsCnt = some [])
      (yes : Matches f ls left.startOp a) (no : Matches f ls right.startOp b) :
      Matches f ls p (.case name x ty [(some i,a),(alt,b)])
  | join {p j ps v k d blk} (label : ls.lookup j = some d)
      (target : f.blocks[d.toNat]? = some blk)
      (formals : f.getArgs blk.paramsOff blk.paramsCnt = some (params ps))
      (body : Matches f ls blk.startOp v) (rest : Matches f ls p k) :
      Matches f ls p (.jdecl j ps v k)
  | jump {p : UInt32} {j ys d off cnt t xs} (label : ls.lookup j = some d)
      (atPc : f.getSlot? p.toNat = some (.br d off cnt t))
      (args : operands ys = some xs) (actuals : f.getArgs off cnt = some xs) :
      Matches f ls p (.jmp j ys)

private def witness {α : Type} (o : Option α) : Option {x // o = some x} :=
  match o with
  | some v => some ⟨v,rfl⟩
  | none => none

private def replay (f : SinterFunc) (ls : Labels) (p : UInt32) (b : IrFnBody) (fuel : Nat) :
    Option (PLift (Matches f ls p b)) :=
  match fuel with
  | 0 => none
  | fuel+1 =>
    match b with
    | .ret (.var x) => do
      let ⟨.ret .i64 r _t,h⟩ ← witness (f.getSlot? p.toNat) | failure
      if eq : r = reg x then return ⟨.ret (eq ▸ h)⟩ else failure
    | .vdecl x ty e k => do
      let ⟨op,hp⟩ ← witness (primitive ty e)
      if h : f.getSlot? p.toNat = some (op.slot (reg x)) then
        return ⟨.val hp h (← replay f ls (p+1) k fuel).down⟩
      else failure
    | .case _ x _ [(some _,a),(_,b)] => do
      let ⟨.brCond c r 0 0 l 0 0 _t,h⟩ ← witness (f.getSlot? p.toNat) | failure
      let ⟨left,hl⟩ ← witness (f.blocks[l.toNat]?)
      let ⟨right,hr⟩ ← witness (f.blocks[r.toNat]?)
      if ok : c = reg x ∧ f.getArgs 0 0 = some [] ∧
          f.getArgs left.paramsOff left.paramsCnt = some [] ∧
          f.getArgs right.paramsOff right.paramsCnt = some [] then
        return ⟨.cases (ok.1 ▸ h) ok.2.1 hl hr ok.2.2.1 ok.2.2.2
          (← replay f ls left.startOp a fuel).down (← replay f ls right.startOp b fuel).down⟩
      else failure
    | .jdecl j ps v k => do
      let ⟨d,hd⟩ ← witness (ls.lookup j)
      let ⟨blk,hb⟩ ← witness (f.blocks[d.toNat]?)
      if hp : f.getArgs blk.paramsOff blk.paramsCnt = some (params ps) then
        return ⟨.join hd hb hp (← replay f ls blk.startOp v fuel).down (← replay f ls p k fuel).down⟩
      else failure
    | .jmp j ys => do
      let ⟨.br d off cnt _t,h⟩ ← witness (f.getSlot? p.toNat) | failure
      let ⟨xs,hx⟩ ← witness (operands ys)
      if ok : ls.lookup j = some d ∧ f.getArgs off cnt = some xs then
        return ⟨.jump ok.1 h hx ok.2⟩
      else failure
    | _ => failure

private inductive Ready (f : SinterFunc) (ls : Labels) : Joins → Prop where
  | nil : Ready f ls []
  | cons {j ps v js d blk} (label : ls.lookup j = some d)
      (target : f.blocks[d.toNat]? = some blk)
      (formals : f.getArgs blk.paramsOff blk.paramsCnt = some (params ps))
      (body : Matches f ls blk.startOp v) (tail : Ready f ls js) :
      Ready f ls ((j,ps,v)::js)

private theorem lookup_ready {f ls js j ps v outer d}
    (env : Ready f ls js) (hit : Finds j ps v outer js) (label : ls.lookup j = some d) :
    ∃ blk, f.blocks[d.toNat]? = some blk ∧
      f.getArgs blk.paramsOff blk.paramsCnt = some (params ps) ∧
      Matches f ls blk.startOp v ∧ Ready f ls outer := by
  induction hit with
  | here =>
    cases env with
    | cons hd hb hp body tail =>
      cases Option.some.inj (hd.symm.trans label)
      exact ⟨_,hb,hp,body,tail⟩
  | there _ _ ih => cases env with | cons _ _ _ _ tail => exact ih tail

private theorem word_step {ρ : Env} {e : Sinter.Core.Expr} {v : UInt64} {s : ExecState}
    (regs : s.regs = ρ) (value : evalWord ρ e = some v) :
    ∃ hi, e.eval s = some (v,hi) := by
  subst ρ
  cases e <;> simp [evalWord,Sinter.Core.Expr.eval] at value ⊢ <;> simp [value]

private theorem more {m : SinterModule} {s u : ExecState} {out : StepOutcome}
    (step : stepState m s = some (.next u)) (later : ∃ n, runSteps n m u = some out) :
    ∃ n, runSteps n m s = some out := by
  obtain ⟨n,h⟩ := later
  exact ⟨n+1,by rw [runSteps,step]; exact h⟩

private theorem simulate {f : SinterFunc} {ls : Labels} {m : SinterModule}
    {js ρ b r} (ev : Runs js ρ b r) (env : Ready f ls js)
    (s : ExecState) (cur : Sinter.Core.Current f m s) (code : Matches f ls s.pc b)
    (regs : s.regs = ρ) (frames : s.frames = []) :
    ∃ n, runSteps n m s = some (.returned r s.arenas s.snaps) := by
  induction ev generalizing s with
  | ret =>
    cases code with
    | ret h =>
      refine ⟨1,?_⟩
      rw [runSteps,Sinter.Core.fetch_eq cur h]
      obtain ⟨hf,hb⟩ := cur
      obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
      simp only [Sinter.Core.suppliedStep,stepWith,hi,hb,↓reduceDIte,frames,regs]
  | val expr _ ih =>
    obtain ⟨_,op,value⟩ := select_word expr
    cases code with
    | val prim h rest =>
      cases Option.some.inj (prim.symm.trans op)
      obtain ⟨hi,eval⟩ := word_step regs value
      have step := Sinter.Core.RegionLower.scalar_step cur h
      unfold Sinter.Core.RegionLower.scalarStep at step
      rw [eval] at step
      apply more step
      exact ih env _ cur rest (by simp only [Sinter.Core.put,regs]) frames
  | join _ ih =>
    cases code with
    | join hd hb hp body rest => exact ih (.cons hd hb hp body env) s cur rest regs frames
  | jump hit args _ _ ih =>
    cases code with
    | jump hd h hx actual =>
      cases Option.some.inj (hx.symm.trans args)
      obtain ⟨blk,hb,hp,body,outer⟩ := lookup_ready env hit hd
      obtain ⟨ht,rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      have step := Sinter.Core.fetch_eq cur h
      obtain ⟨hf,hs⟩ := cur
      obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
      simp only [Sinter.Core.suppliedStep,stepWith,hi,hs,ht,↓reduceDIte,actual,hp] at step
      apply more step
      refine ih outer _ ⟨Array.getElem?_eq_getElem hi,ht⟩ body
        (by simp only [regs]) frames
  | cases _ _ _ ih =>
    cases code with
    | cases h ha hl hr lp rp yes no =>
      have step := Sinter.Core.fetch_eq cur h
      obtain ⟨hf,hs⟩ := cur
      obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
      simp only [Sinter.Core.suppliedStep,stepWith,hi,hs,↓reduceDIte] at step
      rw [← regs] at ih
      split at ih
      · rename_i test
        obtain ⟨ht,rfl⟩ := Array.getElem?_eq_some_iff.mp hl
        simp only [bne, test, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht, ↓reduceDIte, ha,lp] at step
        apply more step
        refine ih env _ ⟨Array.getElem?_eq_getElem hi,ht⟩ yes (by rfl) frames
      · rename_i test
        obtain ⟨ht,rfl⟩ := Array.getElem?_eq_some_iff.mp hr
        have ne := Bool.eq_false_iff.mpr test
        simp only [bne,ne,Bool.not_false,↓reduceIte,ht,↓reduceDIte,ha,rp] at step
        apply more step
        refine ih env _ ⟨Array.getElem?_eq_getElem hi,ht⟩ no (by rfl) frames

def core : Nat → IrFnBody → Bool
  | 0, _ => false
  | _+1, .ret (.var _) => true
  | n+1, .vdecl _ ty e k => (primitive ty e).isSome && core n k
  | n+1, .jdecl _ _ v k => core n v && core n k
  | n+1, .case _ _ ty [(some i,a),(_,b)] =>
    ty.scalar && i.cidx == 0 && core n a && core n b
  | _+1, .jmp _ ys => (operands ys).isSome
  | _, _ => false

private def Certified (l : Lifted) (ps : Array IrParam) (b : IrFnBody) : Prop :=
  ∃ f blk, l.ir.funcs[l.ir.entryFunc.toNat]? = some f ∧ f.blocks[0]? = some blk ∧
    f.getArgs blk.paramsOff blk.paramsCnt = some (params ps) ∧ Matches f l.labels blk.startOp b

private def certificate (l : Lifted) (ps : Array IrParam) (b : IrFnBody) :
    Option (PLift (Certified l ps b)) := do
  let ⟨f,hf⟩ ← witness l.ir.funcs[l.ir.entryFunc.toNat]?
  let ⟨blk,hb⟩ ← witness f.blocks[0]?
  if hp : f.getArgs blk.paramsOff blk.paramsCnt = some (params ps) then
    let proof ← replay f l.labels blk.startOp b 4096
    return ⟨_,_,hf,hb,hp,proof.down⟩
  else failure

def validate (l : Lifted) (ps : Array IrParam) (b : IrFnBody) :=
  (certificate l ps b).isSome

/-- Only the import list is needed to resolve a call group. Keep the
module private until the host has bindings and validation succeeds. -/
structure LiftPlan where
  private result : Lifted
  private params : Array IrParam
  private body : IrFnBody

def planLift (d : IrDecl) : Option LiftPlan := do
  let .fdecl _ ps _ b _ := d | failure
  return ⟨← draft d, ps, b⟩

def LiftPlan.imports (p : LiftPlan) := p.result.imports

/-- Fail closed on any disagreement between the functional source and
the emitted program. Foreign operations retain their separate ABI contract. -/
def LiftPlan.finish (p : LiftPlan) : Option Lifted := do
  let l ← p.result.checked
  guard (!core 4096 p.body || validate l p.params p.body)
  return l

/-- Validation preserves the complete import list in adapter order. -/
theorem LiftPlan.finish_spec {p : LiftPlan} {l : Lifted} (h : p.finish = some l) :
    checkModuleWf l.ir = true ∧ l.imports = p.imports := by
  rw [checkModuleWf_eq_fast]
  simp only [finish,Lifted.checked,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,⟨_,ok,rfl⟩,_,_,rfl⟩ := h
  refine ⟨?_, rfl⟩
  unfold guard at ok
  split at ok
  · assumption
  · contradiction

def liftIrToSsa (d : IrDecl) : Option Lifted := planLift d >>= LiftPlan.finish

def initial (l : Lifted) (ps : Array IrParam) (args : List UInt64) :=
  let n := (l.ir.funcs[l.ir.entryFunc.toNat]?.getD default).numRegs.toNat
  bindParams (Array.replicate n 0) (params ps) args

/-- For arbitrary inputs, memory and terminating source derivations,
the actual module interpreter returns the same word and unchanged memory.
The result survives the checked middle end at the same fuel. -/
theorem liftIrToSsa_sound {name ps ty b limit l args r}
    (lift : liftIrToSsa (.fdecl name ps ty b limit) = some l)
    (supported : core 4096 b = true) (arity : (params ps).length = args.length)
    (ev : Runs [] (initial l ps args) b r) (mem : Array ArenaView) :
    ∃ n, evalModule n l.ir args mem = some (.returned r mem []) ∧
      evalModule n (Sinter.Core.RegionLower.middle 0 l.ir) args mem = some (.returned r mem []) := by
  have valid : Certified l ps b := by
    simp only [liftIrToSsa,planLift,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at lift
    obtain ⟨p,⟨_,_,rfl⟩,h⟩ := lift
    simp only [LiftPlan.finish,supported,Bool.not_true,Bool.false_or,Option.bind_eq_bind,
      Option.bind_eq_some_iff,guard,validate] at h
    obtain ⟨x,_,h⟩ := h
    cases hc : certificate x ps b with
    | none => simp [hc] at h
    | some ok =>
      simp [hc] at h
      subst l
      exact ok.down
  obtain ⟨f,blk,hf,hb,hp,code⟩ := valid
  unfold initial at ev
  rw [hf] at ev
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
  obtain ⟨ht,rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨n,h⟩ := simulate ev .nil
    {funcId := l.ir.entryFunc, blkId := 0, pc := _, regs := _, frames := [], arenas := mem, snaps := []}
    (m := l.ir) ⟨Array.getElem?_eq_getElem hi,ht⟩ code rfl rfl
  have run : evalModule n l.ir args mem = some (.returned r mem []) := by
    simp only [evalModule,hi,ht,↓reduceDIte,hp,arity,beq_self_eq_true,↓reduceIte]
    exact h
  exact ⟨n,run,Sinter.Core.RegionLower.middle_forward 0 run⟩

end Sinter.Frontend.LambdaRcIr
