/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.WasmBinary
import Sinter.Runtime.Allocator
import Sinter.Core.RegionStats
import Sinter.Backend.WasmLocals

/-! Structured wasm32 output. Dominated regions use nested loops
and forward join labels. A bounded-depth dispatcher tree handles other
graphs, with direct branches for forward edges inside a leaf. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Sinter.Backend.WasmEmit
open Sinter.Ir Sinter.Isa.FloatSimd Sinter.Frontend.Wasm Sinter.Object.WasmBinary

abbrev Code := List WasmInstr

def ty : ValTy → WasmTy
  | .v128 => .v128 | .f32 => .f32 | .f64 => .f64 | _ => .i64

def regType (fn : SinterFunc) (r : VReg) : WasmTy :=
  ty (fn.regTypes[r.toNat]?.getD .i64)

def params (fn : SinterFunc) (i : Nat) : Option (List VReg) := do
  let b ← fn.blocks[i]?
  fn.getArgs b.paramsOff b.paramsCnt

def funcType (fn : SinterFunc) : Option WasmFuncType := do
  let rs ← params fn 0
  guard (rs.length == fn.arity.toNat)
  return ⟨rs.map (regType fn), some (ty fn.retTy)⟩

/-- Keep the original WebAssembly ABI across optimization. Internally SSA
    uses an i64 zero-extended word even for an i32 argument or result. -/
structure Context where
  fn : SinterFunc
  sig : WasmFuncType
  sigs : Array WasmFuncType
  source : Option WasmModule
  largeMemory : Bool := false

def Context.reg (c : Context) (r : VReg) := c.sig.params.length + r.toNat
def Context.pc (c : Context) := c.sig.params.length + c.fn.regTypes.size
def Context.get (c : Context) (r : VReg) := WasmInstr.localGet (c.reg r)
def Context.set (c : Context) (r : VReg) := WasmInstr.localSet (c.reg r)

def narrow : WasmTy → Code
  | .i32 => [.i32WrapI64] | _ => []

def widen : WasmTy → Code
  | .i32 => [.i64ExtendI32 false] | _ => []

def toBits : WasmTy → Code
  | .f32 => [.fpSimdUn .i32FromBitsF32 .f32 .i32 0, .i64ExtendI32 false]
  | .f64 => [.fpSimdUn .i64FromBitsF64 .f64 .i64 0]
  | t => widen t

def fromBits : WasmTy → Code
  | .f32 => [.i32WrapI64, .fpSimdUn .f32FromBitsI32 .i32 .f32 0]
  | .f64 => [.fpSimdUn .f64FromBitsI64 .i64 .f64 0]
  | t => narrow t

def Context.word (c : Context) (r : VReg) : Code :=
  match regType c.fn r with
  | .v128 => [c.get r, .fpSimdUn .v128Extract64 .v128 .i64 0]
  | t => c.get r :: toBits t

def truth (c : Context) (r : VReg) : Code := c.word r ++ [.intEqz true, .intEqz false]

def swapBytes (n : Nat) (a : Code) : Code :=
  (List.range n).flatMap fun i =>
    a ++ [.i64Const (8*i).toUInt64, .intBin true .lshr64, .i64Const 255, .intBin true .and64,
          .i64Const (8*(n-1-i)).toUInt64, .intBin true .shl64] ++
    if i == 0 then [] else [.intBin true .or64]

def alu (op : AluOp) (a b : Code) : Code :=
  match op with
  | .blsr64 => a ++ a ++ [.i64Const 1, .intBin true .sub64, .intBin true .and64]
  | .bswap16 => swapBytes 2 a
  | .bswap32 => swapBytes 4 a
  | .bswap64 => swapBytes 8 a
  | .zext8 => a ++ [.i64Const 255, .intBin true .and64]
  | .zext16 => a ++ [.i64Const 65535, .intBin true .and64]
  | .zext32 => a ++ [.i32WrapI64, .i64ExtendI32 false]
  | .sext8 => a ++ [.i64Const 56, .intBin true .shl64, .i64Const 56, .intBin true .ashr64]
  | .sext16 => a ++ [.i64Const 48, .intBin true .shl64, .i64Const 48, .intBin true .ashr64]
  | .sext32 => a ++ [.i32WrapI64, .i64ExtendI32 true]
  | .clz32 | .ctz32 | .popcnt32 => a ++ [.i32WrapI64, .intUn false op, .i64ExtendI32 false]
  | .clz64 | .ctz64 | .popcnt64 => a ++ [.intUn true op]
  | _ =>
    let big := aluCode op ≥ 0x7c
    let t := if big then WasmTy.i64 else .i32
    let x := a ++ narrow t
    let y := b ++ narrow t
    -- SSA traps on signed remainder overflow as well as division overflow.
    let pre : Code := if op == .srem64 || op == .srem32 then
        x ++ y ++ [.intBin big (if big then .sdiv64 else .sdiv32), .drop]
      else []
    pre ++ x ++ y ++ [.intBin big op] ++ widen t

/-- Split multiplication in radix 2^32. Include carry from all three
    contributions to the middle word before shifting it out. -/
def wide (c : Context) (op : WideOp) (q r : VReg) (x y z : Code) : Code × Code :=
  let bin (p : AluOp) (a b : Code) := a ++ b ++ [WasmInstr.intBin true p]
  let lt (a b : Code) := a ++ b ++ [WasmInstr.intCmp true .ult, .i64ExtendI32 false]
  let add := bin .add64
  let sub := bin .sub64
  let mul := bin .mul64
  let carry := bin .and64 z [.i64Const 1]
  match op with
  | .addCarry64 =>
    let ab := add x y
    (add ab carry, bin .or64 (lt ab x) (lt (add ab carry) ab))
  | .subBorrow64 =>
    let ab := sub x y
    (sub ab carry, bin .or64 (lt x y) (lt ab carry))
  | .udiv128 =>
    -- Wasm has only single-word division. Shift r:q as a pair and
    -- retain bit 64 of the new remainder for the unsigned test.
    let top (a : VReg) := bin .lshr64 [c.get a] [.i64Const 63]
    let twice (a : VReg) := add [c.get a] [c.get a]
    let take := sub [c.get r] y ++ [c.set r] ++ add [c.get q] [.i64Const 1] ++ [c.set q]
    let body := top r ++ [.i32WrapI64] ++ add (twice r) (top q) ++ [c.set r] ++
      twice q ++ [c.set q, c.get r] ++ y ++
      [.intCmp true .uge, .intBin false .or32, .ifElse none take [],
       .localGet c.pc, .i32Const 1, .intBin false .sub32, .localTee c.pc, .brIf 0]
    -- Save the dispatcher's program counter across the private loop.
    let full := x ++ [c.set q, .localGet c.pc, .i32Const 64, .localSet c.pc,
      .loop none body, .localSet c.pc]
    -- A zero upper limb needs no bit-serial division. Keep both results
    -- on the operand stack until the last input read. The outer test
    -- proves the divisor is nonzero on either successful path.
    let single := bin .udiv64 x y ++ bin .urem64 x y ++ [c.set r, c.set q]
    let run := [c.get r, .intEqz true, .ifElse none single full]
    (z ++ [c.set r, c.get r] ++ y ++ [.intCmp true .ult,
      .ifElse none run [.i64Const 0xffffffffffffffff, c.set q], c.get q], [c.get r])
  | .umulWide64 | .smulWide64 =>
    let lo (a : Code) := bin .and64 a [.i64Const 0xffffffff]
    let hi (a : Code) := bin .lshr64 a [.i64Const 32]
    let cross := mul (lo x) (hi y)
    let other := mul (hi x) (lo y)
    let mid := add (hi (mul (lo x) (lo y))) (add (lo cross) (lo other))
    let high := add (mul (hi x) (hi y)) (add (hi mid) (add (hi cross) (hi other)))
    let correction (a b : Code) := bin .and64 (bin .ashr64 a [.i64Const 63]) b
    (mul x y, if op == .umulWide64 then high
      else sub (sub high (correction x y)) (correction y x))

def fp (c : Context) (op : FpSimdOp) (dst a b d : VReg) (imm : UInt32) : Option Code := do
  let result := regType c.fn dst
  if op == .v128FromPair64 then
    guard (result == .v128 && regType c.fn a == .i64 && b != noReg && regType c.fn b == .i64)
    return [c.get a, .fpSimdUn .i64x2Splat .i64 .v128 0, c.get b,
            .fpSimdBin .v128Replace64 .v128 .i64 .v128 1]
  let lane := match op with
    | .v128Extract8U => imm % 16
    | .v128Extract32 | .v128Replace32 | .f32x4ExtractLane | .f32x4ReplaceLane => imm % 4
    | .v128Extract64 | .v128Replace64 | .f64x2ExtractLane | .f64x2ReplaceLane => imm % 2
    | _ => 0
  -- Lean scalar float primitives carry native IEEE bit patterns. Use
  -- Wasm arithmetic directly, including bit-preserving negation.
  let scalar := match op with
    | .f64AddRaw => FpSimdOp.f64Add
    | .f32AddRaw => .f32Add
    | .f32SubRaw => .f32Sub
    | .f32MulRaw => .f32Mul
    | .f32DivRaw => .f32Div
    | .f32SqrtRaw => .f32Sqrt
    | .f32PromoteRaw => .f64PromoteF32
    | .f64DemoteRaw => .f32DemoteF64
    | .f64SubRaw => .f64Sub
    | .f64MulRaw => .f64Mul
    | .f64DivRaw => .f64Div
    | .f64SqrtRaw => .f64Sqrt
    | .f64NegRaw => .f64Neg
    | op => op
  let (ins, _) ← fpEncoding lane scalar
  let arg (r : VReg) (t : WasmTy) : Option Code := do
    guard (r != noReg && regType c.fn r == ty t.toMachTy)
    return c.get r :: narrow t
  match ins with
  | .fpSimdUn _ t u _ =>
    guard (result == ty u.toMachTy)
    return (← arg a t) ++ [ins] ++ widen u
  | .fpSimdBin _ t u v _ =>
    guard (result == ty v.toMachTy)
    return (← arg a t) ++ (← arg b u) ++ [ins] ++ widen v
  | .fpSimdTern _ t u v w =>
    guard (result == ty w.toMachTy)
    return (← arg a t) ++ (← arg b u) ++ (← arg d v) ++ [ins] ++ widen w
  | _ => none

/-- Each static view has a disjoint 16-byte guard tail. Heap offsets stay
    relative to zero, including the allocator's control words. -/
def heapBytes (large : Bool) : Nat := (if large then 256 else 16) * 1024 * 1024
-- The deferred-drop stack can exceed 131072 words before a drain.
def workBytes (large : Bool) : Nat := heapBytes large / 8
def schedulerBytes : Nat := 65536

def view (large : Bool) : UInt16 → Option (Nat × Nat)
  | 0 => some (0, heapBytes large)
  | 1 => some (heapBytes large + 16, workBytes large)
  | 2 => some (heapBytes large + 16 + workBytes large + 16, schedulerBytes)
  | 3 => some (heapBytes large + workBytes large + schedulerBytes + 48, workBytes large)
  | 4 => some (heapBytes large + workBytes large*2 + schedulerBytes + 64, workBytes large)
  | _ => none

def address (c : Context) (vid idx : UInt16) (disp : UInt32) : Option (Code × UInt32) := do
  if c.source.isSome then
    guard (vid == 0)
    return ([c.get idx, .i32WrapI64], disp)
  let (base, len) ← view c.largeMemory vid
  let delta : Code := if disp == 0 then [] else [.i32Const disp, .intBin false .add32]
  return ([c.get idx, .i32WrapI64] ++ delta ++ [.i32Const (len-1).toUInt32, .intBin false .and32],
    base.toUInt32)

def load (c : Context) (w : MemWidth) (z : Bool) (vid idx : UInt16) (disp : UInt32) :
    Option Code := do
  if let some src := c.source then
    if vid == 1 then
      let g ← src.globals[disp.toNat / 16]?
      return .globalGet (disp.toNat / 16) :: toBits g.ty
  let (ptr, off) ← address c vid idx disp
  let t := if w == .w128 then WasmTy.v128 else .i64
  return ptr ++ [.memLoad t w (z || w == .w128 || w == .w64) off]

def store (c : Context) (w : MemWidth) (vid idx v : UInt16) (disp : UInt32) : Option Code := do
  let value := if w == .w128 then [c.get v] else c.word v
  if let some src := c.source then
    if vid == 1 then
      let g ← src.globals[disp.toNat / 16]?
      return value ++ fromBits g.ty ++ [.globalSet (disp.toNat / 16)]
  let (ptr, off) ← address c vid idx disp
  let t := if w == .w128 then WasmTy.v128 else .i64
  return ptr ++ value ++ [.memStore t w off]

def arguments (c : Context) (id off : UInt16) (n : UInt8) : Option (Code × WasmFuncType) := do
  let s ← c.sigs[id.toNat]?
  let rs ← c.fn.getArgs off n
  guard (rs.map (regType c.fn) == s.params.map (fun t => ty t.toMachTy))
  return ((rs.zip s.params).flatMap (fun (r,t) => c.get r :: narrow t), s)

def copies (pairs : List (Nat × Nat)) : Code :=
  pairs.flatMap fun (a,b) => [.localGet a, .localSet b]

def tempClass : WasmTy → Nat
  | .f32 => 1 | .f64 => 2 | .v128 => 3 | _ => 0

/-- The second half of a parallel assignment reads only scratch locals.
    Non-interfering edges require no staging. -/
def parallel (c : Context) (xs ys : List VReg) : Code :=
  let pairs := (xs.zip ys).filter fun (x,y) => x != y
  if !pairs.any (fun (_,y) => xs.contains y) then
    copies (pairs.map fun (x,y) => (c.reg x, c.reg y))
  else
    let staged := pairs.zipIdx.map fun ((x,y),i) =>
      (c.reg x, c.pc + 1 + i*4 + tempClass (regType c.fn x), c.reg y)
    copies (staged.map fun (a,b,_) => (a,b)) ++ copies (staged.map fun (_,b,d) => (b,d))

structure Position where
  index : Nat
  stop : Nat
  depth : Nat
  headers : Option (List Nat) := none

def edge (c : Context) (p : Position) (extra : Nat) (dst off : UInt16) (n : UInt8) :
    Option Code := do
  let xs ← c.fn.getArgs off n
  let ys ← params c.fn dst.toNat
  guard (xs.length == ys.length)
  let jump : Code :=
    if p.index < dst.toNat && (dst.toNat < p.stop || p.headers.isSome) then
      [.br (extra + (dst.toNat - p.index - 1))]
    else match p.headers with
      | some hs => [.br (extra + p.depth + hs.idxOf dst.toNat)]
      | none => [.i32Const dst.toUInt32, .localSet c.pc, .br (extra + p.depth)]
  return parallel c xs ys ++ jump

def threadAddress (c : Context) (v i : UInt16) (d : UInt32) : Option (Code × UInt32) := do
  let (ptr,off) ← address c v i d
  if c.source.isSome then return (ptr,off)
  return (ptr ++ [.i32Const 0xfffffff8,.intBin false .and32],off)

def slot (c : Context) (p : Position) : SinterSlot → Option Code
  | .const64 t r x =>
    let i := match ty t with
      | .f32 => WasmInstr.f32Const x.toUInt32
      | .f64 => .f64Const x
      | .v128 => .v128Const x 0
      | _ => .i64Const x
    some [i,c.set r]
  | .mov _ r x => some [c.get x,c.set r]
  | .alu op r a b => do
    guard (regType c.fn r == .i64)
    return alu op (c.word a) (c.word b) ++ [c.set r]
  | .aluImm op r a k => do
    guard (regType c.fn r == .i64)
    let x := UInt64.ofBitVec (k.toBitVec.signExtend 64)
    return alu op (c.word a) [.i64Const x] ++ [c.set r]
  | .wide op lo hi a b d =>
    let (x,y) := wide c op lo hi (c.word a) (c.word b) (if d == noReg then [.i64Const 0] else c.word d)
    some (x ++ y ++ [c.set hi,c.set lo])
  | .cmp cc small r a b =>
    let wrap := narrow (if small then .i32 else .i64)
    some (c.word a ++ wrap ++ c.word b ++ wrap ++ [.intCmp (!small) cc,.i64ExtendI32 false,c.set r])
  | .select _ r cond a b => some ([c.get a,c.get b] ++ truth c cond ++ [.select,c.set r])
  | .sliceLoad w z r vid idx _ disp => do return (← load c w z vid idx disp) ++ [c.set r]
  | .sliceStore w _ vid idx v _ disp => store c w vid idx v disp
  | .viewLen r vid _ => do
    if c.source.isSome then
      guard (vid == 0)
      return [.memorySize,.i64ExtendI32 false,.i64Const 16,.intBin true .shl64,c.set r]
    let (_, len) ← view c.largeMemory vid
    return [.i64Const len.toUInt64,c.set r]
  | .atomicLoad64 r _ _ v i _ d => do
    let (ptr,off) ← threadAddress c v i d
    return ptr ++ [.thread64 .load off,c.set r]
  | .atomicStore64 _ _ v i x _ d => do
    let (ptr,off) ← threadAddress c v i d
    return ptr ++ c.word x ++ [.thread64 .store off]
  | .atomicCas64 r _ _ v i x y _ d => do
    let (ptr,off) ← threadAddress c v i d
    return ptr ++ c.word x ++ c.word y ++ [.thread64 .cas off,c.set r]
  | .atomicRmw64 op r _ _ v i x _ d => do
    let (ptr,off) ← threadAddress c v i d
    return ptr ++ c.word x ++ [.thread64 (.rmw op) off,c.set r]
  | .atomicFence .. => some [.threadFence]
  | .atomicOr64 _ vid r _ => do
    guard c.source.isNone
    let (base, _) ← view c.largeMemory vid
    return [.i32Const base.toUInt32,c.get r,.thread64 (.rmw .or64) 0,.drop]
  | .observePt .. => some []
  | .call _ r _ id off n _ => do
    let (args,s) ← arguments c id off n
    let result := match s.ret with
      | none => [WasmInstr.i64Const 0]
      | some t => widen t
    return args ++ [.call id.toNat] ++ result ++ [c.set r]
  | .fpSimd op r a b d imm => do
    let op ← FpSimdOp.ofCode? op
    return (← fp c op r a b d imm) ++ [c.set r]
  | .br dst off n _ => edge c p 0 dst off n
  | .brTable r off n d _ => do
    let ts ← c.fn.getTable off n
    -- The program counter dispatcher accepts an i32 block ID. Compare
    -- against full i64 keys before narrowing so high indices miss.
    let select := ts.zipIdx.foldl (init := [WasmInstr.i32Const d.toUInt32]) fun code (t,i) =>
      code ++ [.i32Const t.toUInt32, c.get r, .i64Const i.toUInt64, .intCmp true .ne, .select]
    return select ++ [.localSet c.pc, .br p.depth]
  | .brCond cond y yo yn n no nn _ => do
    let yes ← edge c p 1 y yo yn
    let neg ← edge c p 1 n no nn
    return truth c cond ++ [.ifElse none yes neg]
  | .tailCall id off n _ => do
    let (args,s) ← arguments c id off n
    guard (s.ret == c.sig.ret)
    return args ++ [.returnCall id.toNat]
  | .ret _ r _ =>
    match c.sig.ret with
    | none => some [.ret]
    | some t => some (c.get r :: (narrow t ++ [.ret]))
  | .trap .. => some [.unreachable]
  | .shapeGuard .. | .shapeLoad .. | .shapeStore .. => none

/-- Wrap case zero first. Entering case i leaves exactly n-i-1 case
    labels between its terminator and the enclosing dispatcher. -/
def nestCases (pc start : Nat) (bodies : List Code) : Code :=
  let index : Code := [.localGet pc] ++
    if start == 0 then [] else [.i32Const start.toUInt32, .intBin false .sub32]
  let selectCase := index ++ [WasmInstr.brTable (List.range bodies.length) 0]
  bodies.foldl (fun acc b => .block none acc :: b) selectCase

def emitBlock (c : Context) (p : Position) (xs : List SinterSlot) : Option Code := do
  return (← xs.mapM (slot c p)).flatten

/-- A balanced tree selects leaves of at most 16 cases. Each split adds
    one if-label. Even a full 16-bit block space uses fewer than 32 labels. -/
def dispatch (c : Context) (slices : Array (List SinterSlot)) :
    Nat → Nat → Nat → Nat → Option Code
  | 0, _, _, _ => none
  | k+1, start, count, depth => do
    if count ≤ 16 then
      let stop := start + count
      let bodies ← (List.range count).mapM fun i => do
        let xs ← slices[start+i]?
        emitBlock c ⟨start+i,stop,depth+(count-i-1),none⟩ xs
      return nestCases c.pc start bodies
    let left := count / 2
    let mid := start + left
    let y ← dispatch c slices k start left (depth+1)
    let n ← dispatch c slices k mid (count-left) (depth+1)
    return [.localGet c.pc, .i32Const mid.toUInt32, .intCmp false .ult, .ifElse none y n]

namespace Direct
open Sinter.Core

/-- The only dynamic targets on this path are lexical labels. A missing
label denotes a cross-entry SCC. Unsupported slots propagate as errors. -/
inductive Error where
  | cfg (reason : String)
  | unsupported
  deriving Inhabited

abbrev Emit := StateT (Array WasmTy) (Except Error)
abbrev Labels := List (Option UInt16)
abbrev Temps := List (Expr × VReg)

def alloc (c : Context) (ty : WasmTy) : Emit VReg := do
  let ts ← get
  let next := c.fn.regTypes.size + ts.size
  if next ≥ 65535 then throw (.cfg "temporaries")
  set (ts.push ty)
  return next.toUInt16

def lookup (ls : Labels) (i : UInt16) : Emit Nat := do
  let some k := ls.findIdx? (· == some i) | throw (.cfg "cross-entry")
  return k

def jump (ls : Labels) (i : UInt16) (fall : Bool) : Emit Code := do
  if fall then return []
  return [.br (← lookup ls i)]

def simple (c : Context) (op : SinterSlot) : Emit Code := do
  let some code := slot c ⟨0,0,0,none⟩ op | throw .unsupported
  return code

def assign (c : Context) (env : Temps) (a : Assign) (d : VReg) : Emit Code := do
  match a.src with
  | .compute => simple c (a.expr.slot d)
  | .low r => return [c.get r,c.set d]
  | .saved =>
    let some (_,r) := env.find? (fun p => decide (p.1 = a.expr)) | throw .unsupported
    return [c.get r,c.set d]

/-- The Wasm operand stack stages *all* sources before the first
destination write, including cycles and overlapping assignments. -/
def copy (c : Context) (e : Edge) (pred? : Option VReg) : Code :=
  let pairs := (e.args.toList.zip e.params.toList).filter fun (x,d) => x != d
  let loads := pairs.flatMap fun (x,d) => match pred? with
    | none => [c.get x]
    | some p => [c.get x,c.get d] ++ truth c p ++ [.select]
  loads ++ pairs.reverse.map (fun (_,d) => c.set d)

def predicate (c : Context) (outer : Option VReg) (cond dst : VReg) (neg : Bool) : Code :=
  let input := if neg then c.word cond ++ [.intEqz true] else truth c cond
  let gated := match outer with
    | none => input
    | some p => input ++ truth c p ++ [.intBin false .and32]
  gated ++ [.i64ExtendI32 false,c.set dst]

/-- Lower a total predicated program to a straight stream. Keep the old
value on a disabled write. Predicates are saved before any arm writes. -/
def linear (c : Context) (env : Temps) (outer : Option VReg) : Linear → Emit Code
  | .atom (.edge e) => pure (copy c e outer)
  | .atom (.set a) => do
    let some p := outer | assign c env a a.dst
    let tmp ← alloc c (regType c.fn a.dst)
    let value ← assign c env a tmp
    let ty := c.fn.regTypes[a.dst.toNat]?.getD .i64
    return value ++ (← simple c (.select ty a.dst p tmp a.dst))
  | .append a b => do return (← linear c env outer a) ++ (← linear c env outer b)
  | .select cond y z => do
    if outer.isNone then
      if let .atom (.edge a) := y then
        if let .atom (.edge b) := z then
          if a.params == b.params then
            let pairs := a.args.toList.zip b.args.toList
            let vals := pairs.flatMap fun (x,y) =>
              if x == y then [c.get x] else [c.get x,c.get y] ++ truth c cond ++ [.select]
            return vals ++ a.params.toList.reverse.map c.set
    let yes ← alloc c .i64
    let no ← alloc c .i64
    let init := predicate c outer cond yes false ++ predicate c outer cond no true
    return init ++ (← linear c env (some yes) y) ++ (← linear c env (some no) z)

def resultType : Expr → WasmTy
  | .lit t _ | .mov t _ | .mux t .. => ty t
  | _ => .i64

/-- Unsigned 64-bit selectors above the table range must reach the
default, even when their low 32 bits name an existing case. -/
def tableIndex (c : Context) (r : VReg) (size : Nat) : Code :=
  c.word r ++ [.i32WrapI64,.i32Const size.toUInt32] ++ c.word r ++
    [.i64Const size.toUInt64,.intCmp true .ult,.select]

def tableLabel (ls : Labels) : SRegion → Option Nat
  | .step (.edge e) =>
    if e.params.isEmpty then ls.findIdx? (· == some e.target) else none
  | _ => none

/-- Snapshot both operands on the stack before writing either scalar
destination. The temporary is private to the emitted function. -/
def packed (c : Context) (p : Packed.Pair) : Emit Code := do
  let fp := p.op.floating
  let t := if fp then WasmTy.f64 else .i64
  unless [p.lo.x,p.hi.x,p.lo.y,p.hi.y,p.lo.dst,p.hi.dst].all (fun r => regType c.fn r == t) do
    return (← simple c (p.op.slot p.lo)) ++ (← simple c (p.op.slot p.hi))
  let gather (a b : VReg) : Code :=
    let splat := if fp then FpSimdOp.f64x2Splat else .i64x2Splat
    let ins := if fp then FpSimdOp.f64x2ReplaceLane else .v128Replace64
    [c.get a,.fpSimdUn splat t .v128 0] ++
      if a == b then [] else [c.get b,.fpSimdBin ins .v128 t .v128 1]
  let ext := if fp then FpSimdOp.f64x2ExtractLane else .v128Extract64
  let tmp ← alloc c .v128
  return gather p.lo.x p.hi.x ++ gather p.lo.y p.hi.y ++
    [.fpSimdBin p.op.vector .v128 .v128 .v128 0,.localTee (c.reg tmp),
     .fpSimdUn ext .v128 t 0,c.set p.lo.dst,c.get tmp,.fpSimdUn ext .v128 t 1,c.set p.hi.dst]

/-- Counted views start at their payload displacement. Clamp the
unsigned word count before narrowing to a wasm32 byte cursor. The vector
loop stops at the last complete pair, leaving at most one word. -/
def counted (c : Context) (l : Counted.Loop) : Emit Code := do
  if c.source.isSome || (l.packed && l.width % 2 != 0) then throw .unsupported
  let some (start,len) := view c.largeMemory l.view | throw .unsupported
  let base := start + l.offset.toNat
  let pos ← alloc c .i32
  let stop ← alloc c .i32
  let limit := WasmInstr.i64Const ((len - l.offset.toNat)/8).toUInt64
  let init := c.word l.count ++ [limit] ++ c.word l.count ++
    [limit,.intCmp true .ult,.select,.i32WrapI64,.i32Const 3,.intBin false .shl32,c.set stop,
     .i32Const 0,c.set pos]
  let chunk (vec : Bool) : Code :=
    let w := if vec then MemWidth.w128 else .w64
    let t := if vec then WasmTy.v128 else .i64
    let op := match l.op with
      | .xor => AluOp.xor64 | .and => .and64 | .or => .or64
      | .add => .add64 | .sub => .sub64
    let keys := l.operands.toList.flatMap fun r =>
      c.word r ++ if vec then
        [.fpSimdUn .i64x2Splat .i64 .v128 0,.fpSimdBin l.op.vector .v128 .v128 .v128 0]
      else [.intBin true op]
    [c.get pos,c.get pos,.memLoad t w true base.toUInt32] ++ keys ++
      [.memStore t w base.toUInt32,c.get pos,.i32Const (if vec then 16 else 8),.intBin false .add32,c.set pos]
  let body (vec : Bool) : Code :=
    let mask : Code := if vec then [.i32Const 0xfffffff0,.intBin false .and32] else []
    [.loop none ([c.get pos,c.get stop] ++ mask ++ [.intCmp false .ult,
      .ifElse none (chunk vec ++ [.br 1]) []])]
  return init ++ (if l.packed then body true else []) ++ body false

def emit (c : Context) (ls : Labels) (env : Temps) (fall : Bool) : SRegion → Emit Code
  | .cfg => throw (.cfg "layout")
  | .counted l => counted c l
  | .packed p => packed c p
  | .step (.set a) => assign c env a a.dst
  | .step (.edge e) => do return copy c e none ++ (← jump ls e.target fall)
  | .effect op => simple c op
  | .linear p => do
    let body ← linear c env none p
    match RegionIfConvert.plan.linearTarget p with
    | none => return body
    | some i => return body ++ (← jump ls i fall)
  | .seq a b => do return (← emit c ls env true a) ++ (← emit c ls env fall b)
  | .letVal e r => do
    let d ← alloc c (resultType e)
    let init ← simple c (e.slot d)
    return init ++ (← emit c ls ((e,d)::env) fall r)
  | .branch cond y z _ => do
    if ls.length ≥ 60 then throw (.cfg "depth")
    let yes ← emit c (none::ls) env fall y
    let no ← emit c (none::ls) env fall z
    return truth c cond ++ [.ifElse none yes no]
  | .join h a b => do
    if ls.length ≥ 60 then throw (.cfg "depth")
    let body ← emit c (some h::ls) env false a
    return .block none body :: (← emit c ls env fall b)
  | .loop h _ _ b _ => do
    if ls.length ≥ 60 then throw (.cfg "depth")
    return [.loop none (← emit c (some h::ls) env false b)]
  | .switch r arms d _ => do
    let idx := tableIndex c r arms.size
    -- Resolved table edges can target enclosing joins directly.
    if let some deflt := tableLabel ls d then
      if let some targets := arms.toList.mapM (tableLabel ls) then
        return idx ++ [.brTable targets deflt]
    if ls.length + arms.size + 2 ≥ 60 then throw (.cfg "depth")
    let mut cases := idx ++ [.brTable (List.range arms.size) arms.size]
    let mut left := arms.size
    for arm in arms do
      let body ← emit c (List.replicate (left+1) none ++ ls) env fall arm
      cases := .block none cases :: (body ++ [.br left])
      left := left - 1
    let deflt ← emit c (none::ls) env fall d
    return [.block none (.block none cases :: deflt)]
termination_by r => sizeOf r

def lower (c : Context) (r : SRegion) (temps : Array WasmTy := #[]) :
    Except Error (Code × Array WasmTy) :=
  (emit c [] [] false r).run temps

end Direct

def scratch (fn : SinterFunc) : List WasmTy :=
  let width := fn.blocks.toList.foldl (fun n b => max n b.paramsCnt.toNat) 0
  (List.replicate width [.i64, .f32, .f64, .v128]).flatten

private def straight : List SinterSlot → Sinter.Core.SRegion
  | [] => .cfg
  | [last] => .effect last
  | op :: xs => .seq (Sinter.Core.instruction op) (straight xs)

def lowerFunc (c : Context) (typeIdx : Nat) (profile := false) : Option WasmFunc := do
  let blocks ← c.fn.blockSlices
  let entry ← params c.fn 0
  guard (c.sig.params.length == entry.length)
  let init := (entry.zip c.sig.params).zipIdx.flatMap fun ((r,t),i) =>
    WasmInstr.localGet i :: (widen t ++ [c.set r])
  let locals := c.fn.regTypes.toList.map ty
  let counter : Array WasmTy :=
    if blocks.toList.any (fun xs => xs.any (fun | .wide .udiv128 .. => true | _ => false))
    then #[.i32] else #[]
  if let [xs] := blocks.toList then
    if !(xs.any fun s => match s with | .br .. | .brCond .. | .brTable .. => true | _ => false) then
      let r := Sinter.Core.elaborateRegion c.fn.numRegs.toNat (straight xs)
      -- A terminal and at most one operation cannot contain a pair.
      if xs.length ≥ 3 then
        if let .ok (body,temps) := Direct.lower c (Sinter.Core.autoVectorizeRegion r) counter then
          return ⟨typeIdx, locals ++ temps.toList, init ++ body⟩
      let ops ← Sinter.Core.RegionLower.flatten r
      let body ← emitBlock c ⟨0,1,0,none⟩ ops
      return ⟨typeIdx, locals ++ counter.toList, init ++ body⟩
  let r := Sinter.Core.optimize c.fn.numRegs.toNat (Sinter.Core.layout c.fn blocks)
  match Direct.lower c r counter with
  | .ok (body,temps) =>
    if profile then
      dbg_trace "REGIONS direct=1 {(Sinter.Core.stats false false r).line} {c.fn.name}"
    return ⟨typeIdx,locals ++ temps.toList,init ++ body ++ [.unreachable]⟩
  | .error .unsupported =>
    if profile then
      dbg_trace "REGIONS unsupported=1 {c.fn.name}"
    none
  | .error (.cfg why) =>
    if profile then
      dbg_trace "REGIONS fallback=1 {why} {c.fn.name}"
    let body ← dispatch c blocks 17 0 blocks.size 0
    return ⟨typeIdx,locals ++ [.i32] ++ scratch c.fn,init ++ [.loop none body,.unreachable]⟩

/-- Respect the resource bound of parseCodeBody for every emitted function. -/
def emitFunc (c : Context) (typeIdx : Nat) (profile := false) : Option WasmFunc := do
  let f ← lowerFunc c typeIdx profile
  let f ← if f.locals.length ≥ 128 then WasmLocals.compact c.sig.params.length f else some f
  if profile && f.locals.length > 1024 then
    dbg_trace "REGIONS locals={f.locals.length} {c.fn.name}"
  guard (f.locals.length ≤ 1024)
  return f

def functions (m : SinterModule) (sigs : List WasmFuncType) (indices : List Nat)
    (source : Option WasmModule) (profileFrom : Option Nat := none) (large := false) :
    Option (List WasmFunc) := do
  guard (m.funcs.size == sigs.length && indices.length == sigs.length)
  let all := sigs.toArray
  ((m.funcs.toList.zip sigs).zip indices).mapM fun ((fn,sig),i) =>
    emitFunc ⟨fn,sig,all,source,large⟩ i (profileFrom.any (· ≤ i))

def heapImage (large : Bool) : WasmDataSeg :=
  ⟨0, le64 Sinter.Runtime.heapDataStart ++ le64 (heapBytes large).toUInt64⟩

def memoryPages (large : Bool) := (heapBytes large + workBytes large * 3 + schedulerBytes + 80 + 65535) / 65536

def assemble (types : List WasmFuncType) (funcs : List WasmFunc)
    (exports : List (String × Nat)) (large := false) : WasmModule :=
  { types, funcTypes := List.range types.length, funcs, memories := [⟨memoryPages large, some (memoryPages large), true⟩],
    exports := ⟨"memory",2,0⟩ :: exports.map (fun (nm,i) => ⟨nm,0,i⟩), datas := [heapImage large] }

/-- The caller supplies well-formed SSA. The result has no import section,
    and exports the same tagged-word entry points as the native compiler. -/
def emitWasmModule (m : SinterModule) (exports : List (String × Nat))
    (profileFrom : Option Nat := none) (large := false) : Option WasmModule := do
  let types ← m.funcs.toList.mapM funcType
  let funcTypes := List.range types.length
  let funcs ← functions m types funcTypes none profileFrom large
  let names := exports.map Prod.fst
  guard (!names.contains "memory" && names.eraseDups.length == names.length &&
    exports.all (fun e => !e.1.isEmpty && e.2 < funcs.length))
  return assemble types funcs exports large

/-- The frontend currently specializes indirect calls to a candidate.
    Refuse that input until lowering implements full table dispatch. -/
def directOnly : Nat → Code → Bool
  | 0, _ => false
  | k+1, xs => xs.all fun i => match i with
    | .callIndirect .. | .returnCallIndirect .. => false
    | .block _ b | .loop _ b => directOnly k b
    | .ifElse _ y n => directOnly k y && directOnly k n
    | _ => true

/-- The shared parser erases the start section. Reject it before optimizing,
    since removing a start function can change observable initialization. -/
def noStart : Nat → List UInt8 → Bool
  | _, [] => true
  | 0, _ | _+1, 8 :: _ => false
  | k+1, _ :: bs => match parseBytesVec bs with
    | some (_, rest) => noStart k rest
    | none => false

def reemit (src : WasmModule) (m : SinterModule) (profile := false) : Option WasmModule := do
  let sigs ← src.funcTypes.mapM fun i => src.types[i]?
  let funcs ← functions m sigs src.funcTypes (some src) (if profile then some 0 else none)
  return { src with funcs }

/-! ## Cyclic backedge regression -/

def swapLoop : SinterModule :=
  let f := SinterFunc.ofSlots "swap" 3 .i64
    #[.i64,.i64,.i64,.tok,.i64,.i64,.i64,.tok,.i64,.tok]
    #[⟨0,1,0,3,3⟩, ⟨1,4,3,3,7⟩, ⟨4,5,0,0,9⟩]
    #[.br 1 0 3 3, .observePt 0 7, .aluImm .sub64 8 6 1,
      .brCond 6 1 6 3 2 0 0 7, .ret .i64 4 9]
    #[0,1,2,4,5,6,5,4,8]
  { funcs := #[f], entryFunc := 0 }

def swapOutput := emitWasmModule swapLoop [("run",0)]

theorem swap_wf : checkModuleWf swapLoop = true := rfl

theorem swap_valid : (swapOutput.map validateWasmModule) = some true := by decide +kernel

/-- The cyclic swap has one lexical loop and no dispatcher local. -/
theorem tooth_direct_swap :
    (swapOutput.bind fun wm => wm.funcs.head?).any (fun f =>
      f.locals.length == 10 && f.body.any (fun | .loop .. => true | _ => false)) := by
  decide +kernel

/-- A sequential swap destroys the first input before reading it. -/
theorem tooth_sequential_swap (wm : WasmModule) (s : WasmStore) :
    evalWasmInstrs wm (evalWasmCallAux wm 0 0) 4 none [] [⟨11,0⟩,⟨22,0⟩] s
      (copies [(1,0),(0,1)]) = some (.normal [] [⟨22,0⟩,⟨22,0⟩] s) := rfl

def resultWord : Option StepOutcome → Option UInt64
  | some (.returned v ..) => some v
  | _ => none

def wasmWord (wm : Option WasmModule) (fuel : Nat) (args : List UInt64) (s : WasmStore) :
    Option UInt64 := do
  let m ← wm
  let .inl (some v,_) ← evalWasmCall m fuel 0 (args.map fun x => ⟨x,0⟩) s | none
  return v.lo

theorem swap_simulates :
    resultWord (evalModule 32 swapLoop [11,22,1] #[]) = some 22 ∧
    wasmWord swapOutput 40 [11,22,1] ⟨[],[],sampleArena0⟩ = some 22 := by decide +kernel

/-- The operand stack and all non-destination locals survive an overlapping move. -/
theorem staged_swap (wm : WasmModule) (s : WasmStore) (a b t u : WasmVal)
    (rest stack : List WasmVal) :
    evalWasmInstrs wm (evalWasmCallAux wm 0 0) 8 none stack (a::b::t::u::rest) s
      (copies [(1,2),(0,3)] ++ copies [(2,0),(3,1)]) =
    some (.normal stack (b::a::b::a::rest) s) := rfl

/-- Load a vector, update its lanes, and forward the result through
    a normal call and a tail call. The second function consumes both halves. -/
def vectorModule : SinterModule :=
  let update := SinterFunc.ofSlots "update" 1 .i64
    #[.i64,.tok,.v128,.v128,.tok,.i64,.tok]
    #[⟨0,5,0,1,1⟩]
    #[.sliceLoad .w128 true 2 0 0 1 0,
      .fpSimd FpSimdOp.i32x4Add.code 3 2 2 noReg 0,
      .sliceStore .w128 4 0 0 3 1 0, .call .i64 5 6 1 1 1 4, .ret .i64 5 6]
    #[0,3]
  let consume := SinterFunc.ofSlots "consume" 1 .i64
    #[.v128,.tok,.i64,.i64,.i64]
    #[⟨0,4,0,1,1⟩]
    #[.fpSimd FpSimdOp.v128Extract64.code 2 0 noReg noReg 0,
      .fpSimd FpSimdOp.v128Extract64.code 3 0 noReg noReg 1,
      .alu .add64 4 2 3, .tailCall 2 1 1 1] #[0,4]
  { funcs := #[update,consume,sampleFinalizeFunc], entryFunc := 0 }

def vectorOutput := emitWasmModule vectorModule [("run",0)]

theorem vector_wf : checkModuleWf vectorModule = true := by decide +kernel
theorem vector_valid : vectorOutput.map validateWasmModule = some true := by decide +kernel

def wordAndMemory : Option StepOutcome → Option (UInt64 × List UInt8)
  | some (.returned v arenas _) => some (v,arenas[0]!.bytes.data.toList)
  | _ => none

def wasmAndMemory (output : Option WasmModule) (args : List UInt64) (mem : ArenaView) :
    Option (UInt64 × List UInt8) := do
  let m ← output
  let .inl (some v,s) ← evalWasmCall m 64 0 (args.map fun x => ⟨x,0⟩) ⟨[],[],mem⟩ | none
  return (v.lo,s.mem.bytes.data.toList)

theorem vector_simulates :
    let expected := some (1060, ((sampleArena0.writeMasked128 0 0 20 40).bytes.data.toList))
    wordAndMemory (evalModule 32 vectorModule [0] #[sampleArena0]) = expected ∧
    wasmAndMemory vectorOutput [0] sampleArena0 = expected := by decide +kernel

/-! ## Linking typed bodies

The following rules are propositions only. Neither the validator nor any
of these derivations is evaluated during code generation. -/

abbrev Stack := List WasmTy × Bool

/-- A list of local instruction typing derivations with explicit
    intermediate stack shapes. -/
inductive Typed (ctx : WasmTypeCtx) : Stack → Code → Stack → Prop where
  | nil (s) : Typed ctx s [] s
  | cons {s t u i is} :
    validateBlockFuel ctx 64 [ctx.fnRet] s [i] = some t →
    Typed ctx t is u → Typed ctx s (i :: is) u

theorem Typed.sound {ctx : WasmTypeCtx} {s t : Stack} {body : Code}
    (h : Typed ctx s body t) :
    validateBlockFuel ctx 64 [ctx.fnRet] s body = some t := by
  induction h with
  | nil => rfl
  | @cons s t u i is one _ ih =>
    change validateBlockFuel ctx 64 [ctx.fnRet] s ([i] ++ is) = _
    rw [validateBlockFuel,List.foldlM_append]
    rw [validateBlockFuel] at one ih
    rw [one]
    exact ih

def bodyContext (ts : List WasmFuncType) (f : WasmFunc) (s : WasmFuncType) : WasmTypeCtx :=
  ⟨ts,ts,[],s.params ++ f.locals,s.ret,true,false⟩

def TypedFunctions (ts : List WasmFuncType) (fs : List WasmFunc) :=
  fs.length = ts.length ∧ ∀ q ∈ fs.zip ts,
    Typed (bodyContext ts q.1 q.2) ([],false) q.1.body ([],true)

private theorem sig_lookup (ts : List WasmFuncType) :
    (List.range ts.length).filterMap (fun i => (ts.drop i).head?) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
    exact congrArg (t :: ·) ih

theorem assemble_valid (ts : List WasmFuncType) (fs : List WasmFunc) (ex : List (String × Nat))
    (h : TypedFunctions ts fs) (hx : ∀ e ∈ ex, e.2 < fs.length) (large := false) :
    validateWasmModule (assemble ts fs ex large) = true := by
  have hb : (List.range ts.length).all (· < ts.length) = true := by simp
  have ht : (assemble ts fs ex large).funcTypes.filterMap (fun i => (ts.drop i).head?) = ts :=
    sig_lookup ts
  unfold validateWasmModule
  simp only [assemble, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.length_range,
    List.length_nil,List.length_cons,List.all_nil,List.all_cons,List.all_map,Function.comp_def,
    h.1,hb,true_and,and_true,show 1 ≤ (1:Nat) by decide, show 0 < (1:Nat) by decide]
  have he : (ex.all fun p => decide (p.2 < ts.length)) = true :=
    List.all_eq_true.mpr fun e he => decide_eq_true (h.1 ▸ hx e he)
  simp only [he,true_and]
  erw [ht]
  refine ⟨⟨⟨rfl,hb⟩,trivial⟩,rfl,List.all_eq_true.mpr ?_⟩
  intro q hq
  have hs := (h.2 q hq).sound
  unfold bodyContext at hs
  erw [hs]
  cases q.2.ret <;> rfl

/-- Linking preserves a stack typing derivation for each emitted body. -/
theorem emitWasmModule_valid (m : SinterModule) (ex : List (String × Nat)) (wm : WasmModule)
    {large : Bool} (emit : emitWasmModule m ex none large = some wm) (typed : TypedFunctions wm.types wm.funcs) :
    validateWasmModule wm = true := by
  unfold emitWasmModule at emit
  cases ht : m.funcs.toList.mapM funcType with
  | none => simp [ht] at emit
  | some ts =>
    cases hf : functions m ts (List.range ts.length) none none large with
    | none => simp [ht,hf] at emit
    | some fs =>
      simp [ht,hf,guard] at emit
      split at emit
      · rename_i ok
        simp at emit
        subst wm
        apply assemble_valid _ _ _ typed _ large
        intro e he
        simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
        exact (ok.2 e he).2
      · contradiction

/-- A true two-entry SCC. Either of blocks 1 and 2 can be the first
    visited. A counter descends around the cycle. -/
def twoEntry : SinterModule :=
  let f := SinterFunc.ofSlots "twoEntry" 2 .i64
    #[.i64,.i64,.tok,.i64,.tok,.i64,.i64,.tok,.i64,.tok,.i64]
    #[⟨0,1,0,2,2⟩,⟨1,4,2,1,4⟩,⟨4,7,3,1,7⟩,⟨7,8,4,1,9⟩]
    #[.brCond 1 1 0 1 2 0 1 2,
      .observePt 1 4,.aluImm .sub64 5 3 1,.brCond 3 2 5 1 3 2 1 4,
      .observePt 2 7,.aluImm .sub64 8 6 1,.brCond 6 1 6 1 3 7 1 7,
      .ret .i64 10 9] #[0,1,3,6,10,5,8,1]
  { funcs := #[f], entryFunc := 0 }

def twoEntryOutput := emitWasmModule twoEntry [("run",0)]

theorem twoEntry_valid :
    checkModuleWf twoEntry = true ∧ twoEntryOutput.map validateWasmModule = some true := by
  decide +kernel

theorem twoEntry_simulates :
    resultWord (evalModule 32 twoEntry [3,1] #[]) = some 1 ∧
    wasmWord twoEntryOutput 64 [3,1] ⟨[],[],sampleArena0⟩ = some 1 := by decide +kernel

/-- A bounds check from the frontend must trap before the first byte of
    the store. The backend maps explicit trap codes to unreachable. -/
theorem tooth_oob_store :
    (match parseWasmBinaryList sampleWasmOobStoreByteList with
    | none => false
    | some src =>
      match compileWasmModule src with
      | none => false
      | some ir =>
        match reemit src ir with
        | none => false
        | some out =>
          let mem := initCompactWasmArena64 src
          match evalModule 32 ir [60] #[mem], evalWasmCall out 64 0 [⟨60,0⟩] ⟨[],[],mem⟩ with
          | some (.trapped 16 a _), some (.inr (1,s)) =>
            a[0]!.bytes.data.toList == mem.bytes.data.toList &&
            s.mem.bytes.data.toList == mem.bytes.data.toList
          | _,_ => false) = true := by decide +kernel

def binaryModule (op : AluOp) : SinterModule :=
  let fn := SinterFunc.ofSlots "binary" 2 .i64 #[.i64,.i64,.tok,.i64]
    #[⟨0,2,0,2,2⟩] #[.alu op 3 0 1,.ret .i64 3 2] #[0,1]
  { funcs := #[fn], entryFunc := 0 }

def binaryOutput (op : AluOp) := emitWasmModule (binaryModule op) [("run",0)]

theorem binary_valid (op : AluOp) : (binaryOutput op).map validateWasmModule = some true := by
  cases op <;> decide +kernel

private theorem binary_slots (op : AluOp) :
    let m := binaryModule op
    let f := m.funcs[0]'(by exact Nat.zero_lt_succ 0)
    0 < f.blocks.size ∧ f.getSlot? 0 = some (.alu op 3 0 1) ∧ f.getSlot? 1 = some (.ret .i64 3 2) := by
  cases op <;> decide +kernel

theorem binary_eval (op : AluOp) (x y : UInt64) (mem : Array ArenaView) :
    resultWord (evalModule 2 (binaryModule op) [x,y] mem) = evalAlu op x y := by
  let m := binaryModule op
  let st : ExecState := ⟨0,0,0,#[x,y,0,0],#[],[],mem,[]⟩
  have init : evalModule 2 m [x,y] mem = runSteps 2 m st := by
    unfold evalModule
    simp only [SinterFunc.getArgs, SinterFunc.getArgs_eq_window, ← SinterFunc.getArgsList_eq_window]
    rfl
  have hv : 0 < m.funcs.size := Nat.zero_lt_succ 0
  obtain ⟨hb,dec,ret⟩ := binary_slots op
  have done : stepState m st =
      match evalAlu op x y with
      | some z => some (.next { st with regs := #[x,y,0,z], pc := 1 })
      | none => some (.trapped 1 mem []) := by
    unfold stepState stepWith
    erw [dite_eq_left hv, dite_eq_left hb, dec]
    have h0 : rdReg st.regs 0 = x := rfl
    have h1 : rdReg st.regs 1 = y := rfl
    cases he : evalAlu op x y <;> simp only [h0,h1,he] <;> rfl
  rw [init,runSteps,done]
  cases evalAlu op x y with
  | none => rfl
  | some z =>
    simp only [runSteps]
    unfold stepState stepWith
    erw [dite_eq_left hv, dite_eq_left hb, ret]
    rfl

/-- Direct 64-bit ALU operations on arbitrary SSA inputs. -/
theorem emitWasmModule_simulates (op : AluOp) (x y : UInt64) (s : WasmStore)
    (h : op ∈ [AluOp.add64,.sub64,.mul64,.and64,.or64,.xor64,.shl64,.lshr64,.ashr64,
               .popcnt64,.ctz64,.clz64]) :
    wasmWord (emitWasmModule (binaryModule op) [("run",0)]) 12 [x,y] s =
      resultWord (evalModule 2 (binaryModule op) [x,y] #[s.mem]) := by
  rw [binary_eval]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl
