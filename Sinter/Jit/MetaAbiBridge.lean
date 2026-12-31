/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Jit.MetaCacheKey
import Sinter.Cert.CheckNative
import Sinter.Frontend.LeanIrToAnf

set_option autoImplicit false
namespace Sinter.Jit.MetaAbiBridge
open Lean.IR Sinter.Backend Sinter.Backend.X64

/-! Compile well-typed Lean λRC IR. Raw calls use the Sinter module ABI,
boxed entries the owning Lean closure ABI. A group is linked in a single
W^X image. Edges out of it go to earlier images or native functions. -/

namespace Unified
open Sinter.Frontend.LambdaRcIr

-- Names are already Init values. Preserve numerical components and
-- borrowing, including the world token still present in raw calls.
private def ty : IRType → Option IrType
  | .uint8 => some .uint8 | .uint16 => some .uint16 | .uint32 => some .uint32
  | .uint64 => some .uint64 | .usize => some .usize | .void => some .void
  | .tobject => some .tobject | .object => some .object | .tagged => some .tagged
  | .erased => some .erased | .float => some .float | .float32 => some .float32
  | .struct .. | .union .. => none

private def param (p : Param) : Option IrParam := do return ⟨p.x.idx,p.borrow,← ty p.ty⟩
private def arg : Arg → IrArg | .var x => .var x.idx | .erased => .erased
private def ctor (i : CtorInfo) : IrCtor := ⟨i.name,i.cidx,i.size,i.usize,i.ssize⟩

private def expr : Expr → Option IrExpr
  | .ctor i a => some (.ctor (ctor i) (a.map arg))
  | .reset n x => some (.reset n x.idx)
  | .reuse x i u a => some (.reuse x.idx (ctor i) u (a.map arg))
  | .proj i x => some (.proj i x.idx) | .uproj i x => some (.uproj i x.idx)
  | .sproj i o x => some (.sproj i o x.idx)
  | .fap f a => some (.fap f (a.map arg)) | .pap f a => some (.pap f (a.map arg))
  | .ap x a => some (.ap x.idx (a.map arg))
  | .box t x => do return .box (← ty t) x.idx
  | .unbox x => some (.unbox x.idx) | .isShared x => some (.isShared x.idx)
  | .lit (.num n) => some (.lit (.num n)) | .lit (.str s) => some (.lit (.str s))

private def body (b : FnBody) (fuel : Nat) : Option IrFnBody := do
  let fuel+1 := fuel | failure
  let go := fun k => body k fuel
  match b with
  | .vdecl x t e k => return .vdecl x.idx (← ty t) (← expr e) (← go k)
  | .jdecl j ps v k => return .jdecl j.idx (← ps.mapM param) (← go v) (← go k)
  | .jmp j a => return .jmp j.idx (a.map arg)
  | .case n x t as =>
    guard (as.size ≤ 256)
    return .case n x.idx (← ty t) (← as.toList.mapM fun
      | .ctor i v => do return (some (ctor i),← go v)
      | .default v => do return (none,← go v))
  | .ret a => return .ret (arg a)
  | .inc x n c p k => return .inc x.idx n c p (← go k)
  | .dec x n c p k => return .dec x.idx n c p (← go k)
  | .del x k => return .del x.idx (← go k)
  | .set x i a k => return .set x.idx i (arg a) (← go k)
  | .uset x i y k => return .uset x.idx i y.idx (← go k)
  | .sset x i o y t k => return .sset x.idx i o y.idx (← ty t) (← go k)
  | .setTag x n k => return .setTag x.idx n (← go k)
  | .unreachable => return .unreachable

def ofDecl : Decl → Option IrDecl
  | .extern f ps t _ => do return .extern f (← ps.mapM param) (← ty t)
  | .fdecl f ps t b i => do
    guard (i.sorryDep?.isNone && i.maxVar ≤ 4096 && ps.size ≤ maxParams)
    return .fdecl f (← ps.mapM param) (← ty t) (← body b 4096) i.maxVar

def lift (d : Decl) : Option Lifted := ofDecl d >>= liftIrToSsa

/-- A relocatable raw function. The first ABI parameter points at a
dense table of raw host entries in import order. No process addresses
are embedded. Body size excludes the import tail jumps. -/
structure Image where
  text : ByteArray
  bodyBytes : Nat
  spills : Nat
  imports : Array Import

private def x64 (l : Lifted) (m : Sinter.Ir.SinterModule) :
    Option (ByteArray × X64ModWitness × Nat) := do
  let (code,w) ← X64.emitModuleX64 m
  guard (Sinter.Cert.checkNativeModuleX64 m code w && w.funcs.size == l.imports.size+1)
  return (code,w,(w.funcs[1]?.map (·.entryOff)).getD code.size)

/-- Keep the ordinary allocator and branch layout. Only the call target
table changes when linking the host suffix. -/
private def linkX64 (m : Sinter.Ir.SinterModule) (w : X64ModWitness) (size : Nat)
    (targets : Array Nat) : Option ByteArray := do
  let layout ← Sinter.Cert.stepX64Cached (#[0] ++ targets) (fun _ => replayData) false m w {} 0
  guard (layout.text.size == size)
  return layout.text

def emitX64 (l : Lifted) : Option Image := do
  let m := l.native
  let (_,w,size) ← x64 l m
  let mut targets := #[]
  let mut buf := CodeBuf.empty
  for i in [:l.imports.size] do
    targets := targets.push (size + buf.size)
    -- jmp [rdi + 8*i]
    buf := (Encoding.one 0xff ++ memBaseDisp 4 rdi (8*i : Nat)).emit buf
  return ⟨(← linkX64 m w size targets) ++ buf.bytes,size,w.funcs[0]!.alloc.numSpills.toNat,l.imports⟩

def emitArm64 (l : Lifted) : Option Image := do
  let m := l.native
  let (code,w) ← Arm64.emitModuleArm64 m
  guard (Sinter.Cert.checkNativeModuleArm64 m code w && w.funcs.size == l.imports.size+1 &&
    l.imports.size ≤ 4096)
  let size := (w.funcs[1]?.map (·.entryOff)).getD code.size
  let mut targets := #[0]
  let mut buf := CodeBuf.empty
  for i in [:l.imports.size] do
    targets := targets.push (size + buf.size)
    -- ldr x16, [x0, #8*i] / br x16
    buf := (buf.pushU32LE (Arm64.encLdr64UOff 16 0 (8*i))).pushU32LE 0xd61f0200
  let layout ← Sinter.Cert.stepArm64Cached targets (fun _ => replayData) false m w {} 0
  guard (layout.text.size == size)
  return ⟨layout.text ++ buf.bytes,size,w.funcs[0]!.alloc.numSpills.toNat,l.imports⟩

end Unified

/-- Per-image resources, obtained only while compiling. The host copies
    literals and owns lazy cells independently of the source IR. -/
inductive Resource where
  | literal (s : String)
  | initialized (f : FunId)
  | data (symbol : String) (width : Nat) (object : Bool)
  | cell

private structure LocalFn where
  fn : Decl
  boxed : Nat
  raw : Nat
  loop : Nat
  cell : UInt64 := 0
  deriving Inhabited

private structure Context extends LocalFn where
  deps : Cache.ImportIndex
  rt : Runtime
  resolve : Resolve
  signature : FunId → Option Decl
  resource : Resource → UInt64
  arena : UInt64
  slots : Nat
  voids : List VarId
  floats : List VarId

private def useVar (counts : Array Nat) (x : VarId) :=
  counts.modify x.idx (· + 1)

private def useArg (counts : Array Nat) : Arg → Array Nat
  | .var x => useVar counts x
  | .erased => counts

private def useExpr (counts : Array Nat) : Expr → Array Nat
  | .ctor _ ys | .fap _ ys | .pap _ ys => ys.foldl useArg counts
  | .reuse x _ _ ys | .ap x ys => ys.foldl useArg (useVar counts x)
  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x
  | .box _ x | .unbox x | .isShared x => useVar counts x
  | .lit _ => counts

-- These consumers fetch their first operand before emitting any code.
-- The following expression can therefore read a single-use result from
-- RAX even when it has no register or spill slot of its own.
private def forwards (x : VarId) : FnBody → Bool
  | .case _ y .. | .inc y .. | .dec y .. | .del y .. | .set y ..
  | .setTag y .. | .sset y .. | .uset y .. => x == y
  | .vdecl _ _ e _ =>
    match e with
    | .proj _ y | .uproj _ y | .sproj _ _ y | .box _ y | .unbox y
    | .reset _ y | .reuse y .. | .isShared y | .ap y _ => x == y
    | .fap (.str base _) ys =>
      ys.size ≤ 2 && ys[0]? == some (.var x) &&
        [`Nat, `UInt8, `UInt16, `UInt32, `UInt64, `USize].contains base
    | _ => false
  | _ => false

private def countUses (b : FnBody) (counts : Array Nat) (fuel : Nat) : Option (Array Nat) := do
  let fuel+1 := fuel | failure
  match b with
  | .vdecl x _ e k =>
    -- The return shortcut consumes this expression directly in RAX.
    if let .ret (.var y) := k then
      if x == y then return useExpr counts e
    let counts := useExpr counts e
    unless forwards x k do return ← countUses k counts fuel
    let counts ← countUses k counts fuel
    return counts.modify x.idx (fun n => if n == 1 then 0 else n)
  | .jdecl _ _ v k => countUses k (← countUses v counts fuel) fuel
  | .set x _ a k => countUses k (useArg (useVar counts x) a) fuel
  | .uset x _ y k | .sset x _ _ y _ k => countUses k (useVar (useVar counts x) y) fuel
  | .setTag x _ k | .inc x _ _ _ k | .dec x _ _ _ k | .del x k =>
    countUses k (useVar counts x) fuel
  | .case _ x _ alts =>
    guard (alts.size ≤ 256)
    alts.foldlM (fun a alt => countUses alt.body a fuel) (useVar counts x)
  | .ret a => return useArg counts a
  | .jmp _ ys => return ys.foldl useArg counts
  | .unreachable => failure

private inductive Home where
  | reg (r : PReg)
  | spill (word : Nat)
  | unused
  deriving Inhabited

private structure Frame where
  homes : Array Home := #[]
  saved : Array PReg := #[]
  words : Nat := 0
  deriving Inhabited

/-- Give each hot slot one home for the entire procedure, including join
    points and tail loops. All five registers survive both raw and C calls.
    Raw meta entries pass the arena explicitly and do not pin R15. -/
private def allocate (b : FnBody) (slots : Nat) : Option Frame := do
  let mut counts ← countUses b (Array.replicate (slots+1) 0) 4096
  let mut homes := Array.replicate (slots+1) Home.unused
  let mut saved := #[]
  for r in #[rbx, r12, r13, r14, r15] do
    let mut best := 0
    for h : i in [1:counts.size] do
      if counts[i] > counts[best]! then best := i
    if best == 0 then break
    homes := homes.set! best (.reg r)
    counts := counts.set! best 0
    saved := saved.push r
  -- Saved registers occupy the first words below RBP. Compact all spills
  -- below them and omit destinations with no reads.
  let mut words := saved.size
  for h : i in [1:counts.size] do
    if counts[i] > 0 then
      words := words + 1
      homes := homes.set! i (.spill words)
  return ⟨homes, saved, words⟩

private structure Output where
  buf : CodeBuf := CodeBuf.empty 512
  labels : Array Nat := #[]
  group : Array LocalFn := #[]
  -- In a plugin these are PLT32 calls. For the JIT they point to the
  -- immediate field of a MOVABS, never to a literal with the same bits.
  relocs : Array (Nat × String) := #[]
  plugin : Bool := false
  frame : Frame := {}
  -- Slot zero is never a source. Ordinary emission and labels kill the fact.
  raxSlot : Nat := 0
  deriving Inhabited

private abbrev Emit := StateT Output Option

private def emit (e : Encoding) : Emit Unit :=
  modify fun s => { s with buf := e.emit s.buf, raxSlot := 0 }

private def fresh : Emit Nat :=
  modifyGet fun s => (s.labels.size, { s with labels := s.labels.push 0 })

private def bindLabel (i : Nat) : Emit Unit :=
  modify fun s => { s with labels := s.labels.set! i s.buf.size, raxSlot := 0 }

private def branch (opc : Encoding) (i : Nat) : Emit Unit :=
  emit (opc ++ Encoding.fix (.func i) .rel32)

private def displacement (i : Nat) : Int := -(8 * Int.ofNat i)

private def enter (frame : Frame) : Emit Unit := do
  -- ENDBR64 at both indirect entry points, including inter-image calls.
  modify fun s => {s with frame}
  emit (Encoding.four 0xf3 0x0f 0x1e 0xfa ++ encPush rbp ++ encMov64rr rbp rsp)
  for r in frame.saved do emit (encPush r)
  let bytes := (frame.words+1)/2*16 - frame.saved.size*8
  if bytes != 0 then emit (encGrp1Imm true 5 rsp bytes)

private def finish : Emit Unit := do
  let frame := (← get).frame
  unless frame.saved.isEmpty do
    if frame.words != frame.saved.size || frame.words % 2 != 0 then
      emit (Encoding.two 0x48 0x8d ++ memBaseDisp rsp rbp (displacement frame.saved.size))
    for r in frame.saved.reverse do emit (encPop r)
  emit (Encoding.two 0xc9 0xc3)

-- The owning adapter has a separate frame and retains its original arguments.
private def Frame.home (f : Frame) (i : Nat) : Home :=
  f.homes[i]?.getD (.spill i)

private def save (i : Nat) (r : PReg) : Emit Unit := do
  match (← get).frame.home i with
  | .reg dst => emit (encMov64rr dst r)
  | .spill word => emit (encStore64Disp rbp r (displacement word))
  | .unused => pure ()

private def readSlot (r : PReg) (i : Nat) : Emit Unit := do
  let s ← get
  let src := if s.raxSlot == i then Home.reg rax else s.frame.home i
  let inst ← match src with
    | .reg src => pure (encMov64rr r src)
    | .spill word => pure (encLoad64Disp r rbp (displacement word))
    | .unused => failure
  modify fun s => {s with buf := inst.emit s.buf, raxSlot := if r == rax then i else s.raxSlot}

private def argument (c : Context) (r : PReg) (a : Arg) : Emit Unit := do
  match a with
  | .erased => emit (encMov64ri r 1)
  | .var x =>
    guard (0 < x.idx && x.idx ≤ c.slots)
    readSlot r x.idx

private def wordType : IRType → Bool
  | .struct .. | .union .. => false
  | _ => true

private def floating (t : IRType) := t == .float || t == .float32
private def heapBox (t : IRType) := t == .uint64 || t == .usize || floating t

private def width : IRType → Nat
  | .uint8 => 1
  | .uint16 => 2
  | .uint32 | .float32 => 4
  | _ => 8

private def reloc (off : Nat) (name : String) : Emit Unit :=
  modify fun s => {s with relocs := s.relocs.push (s.buf.size + off, name)}

private def address (reg : PReg) (addr : UInt64) (name : String := "") : Emit Unit := do
  guard (!(← get).plugin)
  reloc 2 name
  emit (Encoding.two 0x48 (0xb8 + reg) ++ u64LE addr)

private def callAt (addr : UInt64) (name : String := "") : Emit Unit := do
  address rax addr name
  emit (Encoding.two 0xff 0xd0)

private def runtimeCall (c : Context) (name : String) : Emit Unit := do
  if (← get).plugin then
    reloc 1 name
    emit (Encoding.one 0xe8 ++ u32LE 0)
    return
  let some (_, addr) := c.rt.find? (·.1 == name) | failure
  guard (addr != 0)
  callAt addr

-- test al,1 / jz heap / shr rax,1 / jmp done / heap: movzx eax,byte [rax+7]
private def objectTag : Encoding :=
  Encoding.four 0xa8 1 0x74 6 ++ encShiftImm true 5 rax 1 ++
  Encoding.two 0xeb 4 ++ Encoding.four 0x0f 0xb6 0x40 7

private def testScalar : Encoding := Encoding.four 0x40 0xf6 0xc7 1  -- test dil,1

-- Scalars, MT and persistent objects all fail the exclusivity test.
-- Writing EAX first leaves the high bits clear after SETNE AL.
private def isShared : Encoding :=
  encMov64ri rax 1 ++ testScalar ++ Encoding.two 0x75 6 ++
  Encoding.three 0x83 0x3f 1 ++ Encoding.three 0x0f 0x95 0xc0

/-- RDI holds the object. A single aligned 32-bit read distinguishes ST,
    persistent and MT counts. Only positive counts can be written locally.
    The runtime handles sticky counts, atomic updates and final release. -/
private def rc (c : Context) (inc : Bool) (n : Nat) (heap := false) : Emit Unit := do
  guard (n ≤ 1024)
  if n == 0 then return
  if !inc && n != 1 then
    emit (encMov64ri rsi n.toUInt64)
    return ← runtimeCall c "drop"
  let done ← fresh
  let cold ← fresh
  unless heap do branch (testScalar ++ Encoding.two 0x0f 0x85) done
  emit (Encoding.two 0x8b 7) -- mov eax,[rdi]
  if inc then
    branch (Encoding.four 0x85 0xc0 0x0f 0x8e) cold -- test eax,eax / jle
    emit (encGrp1Imm false 0 rax n)
  else
    branch (encGrp1Imm false 7 rax 1 ++ Encoding.two 0x0f 0x8e) cold
    emit (encGrp1Imm false 5 rax 1)
  branch (Encoding.three 0x89 7 0xe9) done -- mov [rdi],eax / jmp
  bindLabel cold
  -- INC arrives with ZF set for a persistent object. DROP compared to 1.
  unless inc do emit (Encoding.two 0x85 0xc0)
  branch (Encoding.two 0x0f 0x84) done
  if inc || (← get).plugin then
    emit (encMov64ri rsi n.toUInt64)
    runtimeCall c (if inc then "inc" else "drop")
  else runtimeCall c "decRefCold"
  bindLabel done

private def unboxRax (ty : IRType) : Emit Unit := do
  guard (ty.isScalar && wordType ty)
  if ty == .float32 then emit (Encoding.three 0x8b 0x40 0x08)
  else if heapBox ty then emit (encLoad64Disp rax rax 8)
  else emit (encShiftImm true 5 rax 1)

private def boxRax (c : Context) (ty : IRType) : Emit Unit := do
  guard (ty.isScalar && wordType ty)
  if heapBox ty then
    emit (encMov64rr rdi rax)
    runtimeCall c (if ty == .float32 then "box32bits" else "box64")
  else emit (encShiftImm true 4 rax 1 ++ encGrp1Imm true 1 rax 1)

private def cArg : Nat → PReg
  | 0 => rdi
  | i+1 => abiArgReg i

-- Raw module calls reserve RDI for the arena table. Boxed and C calls
-- start in RDI. After PUSH RBP the first incoming stack word is at RBP+16.
private def regCount (boxed : Bool) := if boxed then 6 else 5

private def argReg (boxed : Bool) (i : Nat) :=
  if boxed then cArg i else abiArgReg i

private def incoming (boxed : Bool) (i : Nat) : Emit Unit := do
  if i < regCount boxed then save (i+1) (argReg boxed i)
  else
    emit (encLoad64Disp rax rbp (Int.ofNat (16 + 8*(i - regCount boxed))))
    save (i+1) rax

/-- Reserve aligned outgoing words, with padding above the last argument. -/
private def withStack (words : Nat) (k : Emit Unit) : Emit Unit := do
  let bytes := Int.ofNat ((words+1)/2*16)
  if bytes != 0 then emit (encGrp1Imm true 5 rsp bytes)
  k
  if bytes != 0 then emit (encGrp1Imm true 0 rsp bytes)

/-- Preserve the original owned arguments until the raw call completes. Borrowed
    objects can alias the result, and the raw IR already contains its own RC ops. -/
private def adapter (c : Context) : Emit Unit := do
  let ps := c.fn.params
  enter {words := ps.size + 1}
  for i in [:ps.size] do incoming true i
  let regs := regCount false
  withStack (ps.size - regs) do
    for h : i in [:ps.size] do
      let p := ps[i]
      guard (wordType p.ty)
      readSlot rax (i+1)
      if p.ty.isScalar then unboxRax p.ty
      if i < regs then emit (encMov64rr (abiArgReg i) rax)
      else emit (encStore64Disp rsp rax (Int.ofNat (8*(i-regs))))
    emit (encMov64ri rdi 0)
    branch (Encoding.one 0xe8) c.raw
  let release := fun (p : Param) => (p.borrow && !p.ty.isScalar) || heapBox p.ty
  if ps.any release then
    save (ps.size+1) rax
    for h : i in [:ps.size] do
      if release ps[i] then
        readSlot rdi (i+1)
        rc c false 1
    readSlot rax (ps.size+1)
  if c.fn.resultType.isScalar then boxRax c c.fn.resultType
  finish

private def alu (op : String) (binary : Bool) : Option Encoding := do
  if !binary then
    guard (op == "complement" || op == "neg")
    pure (Encoding.three 0x48 0xf7 (if op == "neg" then 0xd8 else 0xd0))
  else
    match op with
    | "add" => pure (encBinRr true 0x01 rax rcx)
    | "sub" => pure (encBinRr true 0x29 rax rcx)
    | "mul" => pure (encImulRr true rax rcx)
    | "land" => pure (encBinRr true 0x21 rax rcx)
    | "lor" => pure (encBinRr true 0x09 rax rcx)
    | "xor" => pure (encBinRr true 0x31 rax rcx)
    | "shiftLeft" => pure (encShiftCl true 4 rax)
    | "shiftRight" => pure (encShiftCl true 5 rax)
    | "decEq" | "decLt" | "decLe" =>
      let cc := if op == "decEq" then 4 else if op == "decLt" then 2 else 6
      pure (encBinRr true 0x39 rax rcx ++ encSetccRax cc)
    | _ => failure

/-- Enqueue once before emitting any body, so back edges already have labels. -/
private def enqueue (d : Decl) (cell : UInt64 := 0) : Emit LocalFn := do
  let .fdecl _ ps ty _ info := d | failure
  guard (wordType ty && ps.size ≤ maxParams && ps.size ≤ info.maxVar &&
    info.maxVar ≤ 4096 && info.sorryDep?.isNone && (← get).group.size < maxFunctions)
  let l : LocalFn := ⟨d, ← fresh, ← fresh, ← fresh, cell⟩
  modify fun s => { s with group := s.group.push l }
  return l

private inductive Entry where
  | localFn (l : LocalFn)
  | published (d : Decl) (raw boxed : UInt64)

private def Entry.arity : Entry → Nat
  | .localFn l => l.fn.params.size
  | .published d .. => d.params.size

private def lookup (c : Context) (f : FunId) : Emit (Option Entry) := do
  if let some l := (← get).group.find? (·.fn.name == f) then
    return some (.localFn l)
  let some (d, raw, boxed) := c.deps[f]? | return none
  if raw == 0 && boxed == 0 then return some (.localFn (← enqueue d))
  guard (raw != 0 && boxed != 0)
  return some (.published d raw boxed)

/-- Stack storage for an argument vector or the overflow arguments of a
    SysV call. RBP-relative source slots stay valid across the adjustment. -/
private def withVector (c : Context) (ys : Array Arg) (k : Emit Unit) : Emit Unit := do
  withStack ys.size do
    for h : i in [:ys.size] do
      argument c rax ys[i]
      emit (encStore64Disp rsp rax (Int.ofNat (8*i)))
    k

/-- Keep all sources in their assigned homes until the last register and
    stack argument has been read. This also stages parallel loop copies. -/
private def withArgs (c : Context) (boxed : Bool) (ys : Array Arg) (k : Emit Unit) : Emit Unit := do
  let regs := regCount boxed
  withVector c (ys.extract regs ys.size) do
    for h : i in [:ys.size] do
      if i < regs then argument c (argReg boxed i) ys[i]
    k

/-- The IR has already boxed the captures and inserted RC operations.
    The host adds a lifetime token for the entire linked code arena. -/
private def pap (c : Context) (f : FunId) (ys : Array Arg) : Emit Unit := do
  -- An arena-owned constant must never retain a closure pin on that arena.
  guard (c.cell == 0)
  let target ← lookup c f
  let some target ← (match target, unwrapped? f with
    | none, some base => lookup c base
    | _, _ => pure target) | failure
  let arity := target.arity
  guard (ys.size < arity && arity ≤ maxParams && c.arena != 0)
  match target with
  | .localFn l =>
    -- lea rsi, [rip + boxed]
    branch (Encoding.three 0x48 0x8d 0x35) l.boxed
  | .published _ _ boxed => address rsi boxed
  withVector c ys do
    address rdi c.arena
    emit (encMov64ri rdx arity.toUInt64 ++
          encMov64ri rcx ys.size.toUInt64 ++ encMov64rr r8 rsp)
    runtimeCall c "closure"

/-- Both the closure and every argument move into lean_apply_*. -/
private def ap (c : Context) (x : VarId) (ys : Array Arg) : Emit Unit := do
  let some op := applyTarget ys.size | failure
  argument c rdi (.var x)
  if ys.size ≤ 4 then
    for h : i in [:ys.size] do argument c (abiArgReg i) ys[i]
    runtimeCall c op
  else
    withVector c ys do
      emit (encMov64ri rsi ys.size.toUInt64 ++ encMov64rr rdx rsp)
      runtimeCall c op

private def narrowResult (ty : IRType) : Emit Unit := do
  match ty with
  | .uint8 => emit (encGrp1Imm true 4 rax 255)
  | .uint16 => emit (encGrp1Imm true 4 rax 65535)
  | .uint32 | .float32 => emit (encMov32rr rax rax)
  | _ => pure ()

/-- The raw ABI passes floating point bits as words. SysV C has independent
    integer and SSE register banks and a common stack overflow area. -/
private def withCArgs (c : Context) (args : Array (Param × Arg)) (addr : UInt64) (symbol : String) : Emit Unit := do
  if !args.any (fun (p, _) => floating p.ty) then
    return ← withArgs c true (args.map Prod.snd) (callAt addr symbol)
  let mut words := #[]
  let mut xmm := #[]
  let mut stack := #[]
  for (p, a) in args do
    if floating p.ty then
      if xmm.size < 8 then xmm := xmm.push a else stack := stack.push a
    else if words.size < 6 then words := words.push a else stack := stack.push a
  withVector c stack do
    for h : i in [:words.size] do argument c (cArg i) words[i]
    for h : i in [:xmm.size] do
      argument c rax xmm[i]
      -- movq xmm[i], rax
      emit (Encoding.four 0x66 0x48 0x0f 0x6e ++ Encoding.one (modrm 3 i.toUInt8 rax))
    callAt addr symbol

/-- Match the C emitter. Standard externs omit both erased and void slots,
    Lean functions omit only void slots. Use the IR signature to distinguish
    the two, even if an erased type argument occurs in the middle of a call. -/
private def importedCall (c : Context) (ty : IRType) (d : Decl) (ys : Array Arg) : Emit Unit := do
  guard (d.params.size == ys.size && wordType d.resultType && d.params.all (wordType ·.ty))
  let ext := match d with
    | .extern _ _ _ data => Lean.getExternEntryFor data `c
    | _ => none
  let (symbol, foreign) ← match ext with
    | some (.standard _ symbol) => pure (symbol, true)
    | none | some .opaque =>
      -- These two ordinary Lean definitions export their raw entry under
      -- the interpreter's C name, including for numeric literals.
      let name := match d.name with
        | `Float.ofNat => "lean_float_of_nat"
        | `Float32.ofNat => "lean_float32_of_nat"
        | _ => d.name.mangle
      pure (name, false)
    | _ => failure
  let addr := if let some (_, p) := c.rt.find? (·.1 == symbol) then p else c.resolve symbol
  guard (addr != 0)
  let args := (d.params.zip ys).filter fun (p, _) =>
    !p.ty.isVoid && !(foreign && p.ty.isErased)
  guard (floating d.resultType == floating ty)
  withCArgs c args addr symbol
  if floating ty then
    -- movq rax, xmm0
    emit (Encoding.four 0x66 0x48 0x0f 0x7e ++ Encoding.one 0xc0)
  narrowResult ty

/-- Zero-argument references can be data or lazy constants. Never call them. -/
private def nativeCall (c : Context) (ty : IRType) (f : FunId) (ys : Array Arg) : Emit Unit := do
  guard (!ys.isEmpty && ys.size ≤ maxParams)
  if let some d := c.signature f then return ← importedCall c ty d ys
  guard (!floating ty && !ys.any (fun a => match a with
    | .var x => c.floats.contains x
    | .erased => false))
  -- Older hosts have no signature lookup. Reject ambiguous interior world
  -- tokens. A trailing dummy word is harmless on SysV.
  if (unwrapped? f).isNone then
    for h : i in [:ys.size] do
      if i + 1 < ys.size then
        let .var x := ys[i] | failure
        guard (!c.voids.contains x)
  let addr := c.resolve f.mangle
  guard (addr != 0)
  withArgs c true ys (callAt addr f.mangle)
  narrowResult ty

private def direct (c : Context) (target : Entry) (boxed : Bool) (ys : Array Arg) : Emit Unit := do
  guard (ys.size == target.arity && ys.size ≤ maxParams)
  let plugin := (← get).plugin
  guard (!plugin || !boxed)
  withArgs c (boxed || plugin) ys do
    if !boxed && !plugin then emit (encMov64ri rdi 0)
    match target with
    | .localFn l => branch (Encoding.one 0xe8) (if boxed then l.boxed else l.raw)
    | .published _ raw adapter => callAt (if boxed then adapter else raw)

private def loadWord (t : IRType) (disp : Int) : Emit Unit := do
  match width t with
  | 1 | 2 =>
    emit (Encoding.two 0x0f (if t == .uint8 then 0xb6 else 0xb7) ++ memBaseDisp rax rax disp)
  | 4 => emit (Encoding.one 0x8b ++ memBaseDisp rax rax disp)
  | _ => emit (encLoad64Disp rax rax disp)

/-- λRC borrows nullary results. The explicit IR increments acquire ownership.
    Never call a data address or run an initializer during compilation. -/
private def loadConst (c : Context) (f : FunId) (ty : IRType) : Emit Unit := do
  let value := c.resource (.initialized f)
  if value != 0 then
    emit (encMov64ri rax value)
  else
    let addr := c.resource (.data f.mangle (width ty) (!ty.isScalar))
    if addr != 0 then
      emit (encMov64ri rax addr)
      return ← loadWord ty 0
    -- Compiler-generated closed terms have private symbols. Link their
    -- nullary IR and memoize the owning adapter's result in this image.
    let .str _ suffix := f | failure
    guard (suffix.startsWith "_closed_" && (suffix.drop 8).toString.toNat?.isSome)
    let mut target := (← get).group.find? (·.fn.name == f)
    if target.isNone then
      let some d := c.signature f | failure
      guard (d.params.isEmpty && d.name == f)
      -- A literal-only initializer is already a borrowed immutable value.
      if let .fdecl _ _ .object (.vdecl x _ (.lit (.str s)) (.ret (.var y))) info := d then
        guard (x == y && !ty.isScalar && info.sorryDep?.isNone)
        let ptr := c.resource (.literal s)
        guard (ptr != 0)
        return ← emit (encMov64ri rax ptr)
      let cell := c.resource .cell
      guard (cell != 0)
      target := some (← enqueue d cell)
    let some l := target | failure
    guard (l.cell != 0 && l.fn.resultType == ty)
    branch (Encoding.three 0x48 0x8d 0x35) l.boxed
    emit (encMov64ri rdi l.cell)
    runtimeCall c "loadConst"
  if ty.isScalar then unboxRax ty

/-- Both operands are borrowed. Preserve RDI and RSI until the last
    overflow test so the runtime can promote the original small Nats. -/
private def natOp (c : Context) (ty : IRType) (f : FunId) : Emit Unit := do
  let slow ← fresh
  let done ← fresh
  -- The low bit of the intersection is set only for two immediates.
  emit (encMov32rr rax rdi ++ encBinRr false 0x21 rax rsi)
  branch (Encoding.four 0xa8 1 0x0f 0x84) slow
  match f with
  | `Nat.add =>
    -- (2a+1) - 1 + (2b+1). Carry means the tagged sum needs a heap box.
    emit (Encoding.four 0x48 0x8d 0x47 0xff ++ encBinRr true 0x01 rax rsi)
    branch (Encoding.two 0x0f 0x82) slow
  | `Nat.sub =>
    -- Saturate to zero on unsigned borrow, then set the tag.
    emit (encMov64ri rcx 0 ++ encMov64rr rax rdi ++ encBinRr true 0x29 rax rsi ++
      Encoding.four 0x48 0x0f 0x42 0xc1 ++ encGrp1Imm true 1 rax 1)
  | `Nat.mul =>
    -- The nonnegative signed 64-bit range is exactly the small Nat range.
    emit (encMov64rr rax rdi ++ encShiftImm true 5 rax 1 ++
      encMov64rr rcx rsi ++ encShiftImm true 5 rcx 1 ++ encImulRr true rax rcx)
    branch (Encoding.two 0x0f 0x80) slow
    emit (encShiftImm true 4 rax 1 ++ encGrp1Imm true 1 rax 1)
  | `Nat.decEq | `Nat.decLe | `Nat.decLt =>
    let cc := if f == `Nat.decEq then 4 else if f == `Nat.decLt then 2 else 6
    emit (encBinRr true 0x39 rdi rsi ++ encSetccRax cc)
  | _ => failure
  branch (Encoding.one 0xe9) done
  bindLabel slow
  runtimeCall c f.toString
  narrowResult ty
  bindLabel done

private def applyFn (c : Context) (ty : IRType) (f : FunId) (ys : Array Arg) : Emit Unit := do
  if ys.isEmpty then return ← loadConst c f ty
  if c.cell == 0 then
    if let some target ← lookup c f then return ← direct c target false ys
    if let some base := unwrapped? f then
      if let some target ← lookup c base then return ← direct c target true ys
  if let some (op, args) := refCall? f ys then
    for h : i in [:args.size] do argument c (cArg i) args[i]
    runtimeCall c op
    return
  match f with
  | `Array.uget | `Array.ugetBorrowed =>
    let #[_, a, i, _] := ys | failure
    argument c rdi a
    argument c rsi i
    runtimeCall c f.toString
  | `Array.usize =>
    let #[_, a] := ys | failure
    argument c rdi a
    runtimeCall c "Array.usize"
  | `isScalarObj =>
    let #[_, a] := ys | failure
    argument c rax a
    emit (encGrp1Imm false 4 rax 1)
  | `UInt64.toUSize | `USize.toUInt64 | `UInt8.toUInt64 | `UInt16.toUInt64 | `UInt32.toUInt64 =>
    let #[a] := ys | failure
    argument c rax a
  | `UInt64.ofNat | `UInt64.toNat | `USize.ofNat | `USize.toNat =>
    let #[a] := ys | failure
    argument c rdi a
    runtimeCall c f.toString
  | `Nat.add | `Nat.sub | `Nat.mul | `Nat.decEq | `Nat.decLe | `Nat.decLt =>
    let #[a, b] := ys | failure
    argument c rdi a
    argument c rsi b
    natOp c ty f
  | .str base op =>
    let width := match base with
      | `UInt8 => 8
      | `UInt16 => 16
      | `UInt32 => 32
      | `UInt64 | `USize => 64
      | _ => 0
    if width == 0 || ys.size > 2 then return ← nativeCall c ty f ys
    let some inst := alu op (ys.size == 2) | return ← nativeCall c ty f ys
    match ys with
    | #[a] => argument c rax a
    | #[a,b] =>
      argument c rax a
      argument c rcx b
      if width < 64 && (op == "shiftLeft" || op == "shiftRight") then
        emit (encGrp1Imm true 4 rcx (Int.ofNat (width-1)))
    | _ => failure
    emit inst
    if width == 32 then emit (encMov32rr rax rax)
    else if width < 32 then emit (encGrp1Imm true 4 rax (Int.ofNat (2^width-1)))
  | _ => nativeCall c ty f ys

private def field (c : Context) (x : VarId) (off : Nat) (t : IRType) : Emit Unit := do
  guard (off < 65536)
  argument c rax (.var x)
  loadWord t (Int.ofNat (8 + off))

private def storeField (c : Context) (x : VarId) (off : Nat) (a : Arg) (t : IRType) : Emit Unit := do
  guard (off < 65536)
  argument c rax (.var x)
  argument c rcx a
  let op := match width t with
    | 1 => Encoding.one 0x88
    | 2 => Encoding.two 0x66 0x89
    | 4 => Encoding.one 0x89
    | _ => Encoding.two 0x48 0x89
  emit (op ++ memBaseDisp rcx rax (Int.ofNat (8 + off)))

private def setTag (tag : Nat) : Emit Unit := do
  guard (tag < 244)
  emit (Encoding.four 0xc6 0x40 7 tag.toUInt8) -- mov byte [rax+7],tag

private def reset (c : Context) (n : Nat) (x : VarId) : Emit Unit := do
  guard (n < 256)
  argument c rdi (.var x)
  -- Bound the unrolled code for large constructors.
  if n > 4 then
    emit (encMov64ri rsi n.toUInt64)
    return ← runtimeCall c "reset"
  let shared ← fresh
  let done ← fresh
  branch (Encoding.three 0x83 0x3f 1 ++ Encoding.two 0x0f 0x85) shared
  emit (encMov64rr rax rdi)
  for i in [:n] do
    let off := Int.ofNat (8+8*i)
    emit (encLoad64Disp rdi rax off)
    rc c false 1
    -- Reload after a possible cold call. As in lean_ctor_release, a
    -- discarded token must never decrement the moved fields again.
    argument c rax (.var x)
    emit (Encoding.two 0x48 0xc7 ++ memBaseDisp 0 rax off ++ u32LE 1)
  branch (Encoding.one 0xe9) done
  bindLabel shared
  rc c false 1
  emit (encMov64ri rax 1)
  bindLabel done

private def constructor (c : Context) (i : CtorInfo) (ys : Array Arg)
    (reuse : Option (VarId × Bool) := none) : Emit Unit := do
  let bytes := 8 * i.usize + i.ssize
  guard (i.cidx < 244 && i.size == ys.size && i.size < 256 && bytes < 1024)
  if i.isScalar then
    guard reuse.isNone
    return ← emit (encMov64ri rax (i.cidx*2+1).toUInt64)
  let alloc := do
    emit (encMov64ri rdi i.cidx.toUInt64 ++ encMov64ri rsi i.size.toUInt64 ++ encMov64ri rdx bytes.toUInt64)
    runtimeCall c "alloc"
  if let some (x, update) := reuse then
    let freshBlock ← fresh
    let fields ← fresh
    argument c rax (.var x)
    branch (Encoding.four 0xa8 1 0x0f 0x85) freshBlock
    if update then setTag i.cidx
    branch (Encoding.one 0xe9) fields
    bindLabel freshBlock
    alloc
    bindLabel fields
  else alloc
  for h : j in [:ys.size] do
    argument c rcx ys[j]
    emit (encStore64Disp rax rcx (Int.ofNat (8+8*j)))

private def expression (c : Context) (ty : IRType) (e : Expr) : Emit Unit := do
  match e with
  | .lit (.num n) =>
    if ty == .float then emit (encMov64ri rax n.toFloat.toBits)
    else if ty == .float32 then emit (encMov64ri rax n.toFloat32.toBits.toUInt64)
    else if ty.isScalar then emit (encMov64ri rax n.toUInt64)
    else
      guard (n < 2^63)
      emit (encMov64ri rax (n*2+1).toUInt64)
  | .lit (.str s) =>
    let ptr := c.resource (.literal s)
    guard (ptr != 0)
    emit (encMov64ri rdi ptr)
    runtimeCall c "retain"
  | .ctor i ys => constructor c i ys
  | .reset n x => reset c n x
  | .reuse x i update ys => constructor c i ys (some (x, update))
  | .isShared x =>
    argument c rdi (.var x)
    emit isShared
  | .proj i x | .uproj i x => field c x (8*i) ty
  | .sproj i off x => field c x (8*i+off) ty
  | .box t x => argument c rax (.var x); boxRax c t
  | .unbox x => argument c rax (.var x); unboxRax ty
  | .fap f ys => applyFn c ty f ys
  | .pap f ys => pap c f ys
  | .ap x ys => ap c x ys

private abbrev Joins := List (JoinPointId × Nat × Array Param)

/-- Read all sources before overwriting any destination (including cycles). -/
private def jump (c : Context) (label : Nat) (ps : Array Param) (ys : Array Arg) : Emit Unit := do
  guard (ys.size == ps.size && ys.size ≤ maxParams)
  -- Invariant loop parameters already occupy the right register or slot.
  let mut dests := #[]
  let mut args := #[]
  for p in ps, a in ys do
    guard (wordType p.ty && 0 < p.x.idx && p.x.idx ≤ c.slots)
    if a == .var p.x then continue
    dests := dests.push p.x.idx
    args := args.push a
  withArgs c false args do
    for h : i in [:dests.size] do
      if i < regCount false then save dests[i] (abiArgReg i)
      else
        emit (encLoad64Disp rax rsp (Int.ofNat (8*(i - regCount false))))
        save dests[i] rax
  branch (Encoding.one 0xe9) label

private def addVoids (ps : Array Param) (acc : List VarId) :=
  ps.foldl (fun xs p => if p.ty.isVoid then p.x :: xs else xs) acc

private def addFloats (ps : Array Param) (acc : List VarId) :=
  ps.foldl (fun xs p => if floating p.ty then p.x :: xs else xs) acc

private def body (c : Context) (joins : Joins) (b : FnBody) (fuel : Nat) : Emit Unit := do
  let fuel+1 := fuel | failure
  guard ((← get).buf.size ≤ maxCodeBytes)
  match b with
  | .vdecl x ty e k =>
    guard (wordType ty && 0 < x.idx && x.idx ≤ c.slots)
    if let .fap f ys := e then
      if let .ret (.var y) := k then
        if f == c.fn.name && x == y then
          jump c c.loop c.fn.params ys
          return
    expression c ty e
    if let .ret (.var y) := k then
      if x == y then return ← finish
    save x.idx rax
    modify fun s => { s with raxSlot := x.idx }
    let c := if ty.isVoid then { c with voids := x :: c.voids } else c
    let c := if floating ty then { c with floats := x :: c.floats } else c
    body c joins k fuel
  | .set x i a k =>
    guard (i < 256)
    storeField c x (8*i) a .object
    body c joins k fuel
  | .uset x i y k =>
    storeField c x (8*i) (.var y) .usize
    body c joins k fuel
  | .sset x i off y t k =>
    guard (t.isScalar && t != .usize)
    storeField c x (8*i+off) (.var y) t
    body c joins k fuel
  | .setTag x tag k =>
    argument c rax (.var x)
    setTag tag
    body c joins k fuel
  | .del x k =>
    -- Discard an unused reuse token without releasing moved fields again.
    argument c rdi (.var x)
    runtimeCall c "del"
    body c joins k fuel
  | .inc x n _ _ k | .dec x n _ _ k =>
    argument c rdi (.var x)
    rc c (b matches .inc ..) n
    body c joins k fuel
  | .case _ x ty alts =>
    guard (wordType ty && !alts.isEmpty && alts.size ≤ 256)
    argument c rax (.var x)
    unless ty.isScalar do emit objectTag
    -- Lean IR cases are exhaustive. Each arm terminates or jumps, so the
    -- fall-through path still has the discriminant in RAX.
    for h : i in [:alts.size] do
      let alt := alts[i]
      if i+1 == alts.size then body c joins alt.body fuel
      else
        let .ctor info arm := alt | failure
        guard (info.cidx < 2^31)
        let next ← fresh
        emit (encGrp1Imm false 7 rax (Int.ofNat info.cidx))
        branch (Encoding.two 0x0f 0x85) next
        body c joins arm fuel
        bindLabel next
  | .jdecl j ps v k =>
    let target ← fresh
    body c ((j, target, ps) :: joins) k fuel
    bindLabel target
    body { c with voids := addVoids ps c.voids, floats := addFloats ps c.floats } joins v fuel
  | .jmp j ys =>
    let some (_, label, ps) := joins.find? (·.1 == j) | failure
    jump c label ps ys
  | .ret a => argument c rax a; finish
  | _ => failure

private def legacy (c : Context) (b : FnBody) : Emit Unit := do
  let some frame := allocate b c.slots | failure
  let plugin := (← get).plugin
  bindLabel c.boxed
  unless plugin do adapter c
  bindLabel c.raw
  enter frame
  let ps := c.fn.params
  for h : i in [:ps.size] do
    guard (ps[i].x.idx == i+1)
    if frame.home (i+1) matches .unused then continue
    incoming plugin i
    if plugin && ps[i].ty.isScalar then
      -- The upper bits of narrow SysV arguments are unspecified.
      readSlot rax (i+1)
      narrowResult ps[i].ty
      save (i+1) rax
  bindLabel c.loop
  body c [] b 4096

namespace Unified
open Sinter.Frontend.LambdaRcIr

private def runtimeType : IrType → Option IRType
  | .uint8 => some .uint8 | .uint16 => some .uint16 | .uint32 => some .uint32
  | .uint64 => some .uint64 | .usize => some .usize | .void => some .void
  | .tobject => some .tobject | .object => some .object | .tagged => some .tagged
  | .erased => some .erased | _ => none

private def importArgs (mask : Array Bool) (first := 1) : Array Arg :=
  mask.mapIdx fun i erased => if erased then .erased else .var ⟨i+first⟩

/-- Small leaf adapters consume raw ABI registers directly. The slow
path can call a C function and must realign the stack on entry. -/
private def hostEntry (c : Context) (op : Import) : Emit Unit := do
  match op with
  | .tag => emit (encMov64rr rax rsi ++ objectTag ++ encRet)
  | .read off ty =>
    guard (8 ≤ off && off < 65544)
    let t ← runtimeType ty
    if width t == 8 then emit (encLoad64Disp rax rsi off ++ encRet)
    else
      emit (encMov64rr rax rsi)
      loadWord t off
      emit encRet
  | .write off ty =>
    guard (off < 65544)
    let inst := match width (← runtimeType ty) with
      | 1 => Encoding.one 0x88
      | 2 => Encoding.two 0x66 0x89
      | 4 => Encoding.one 0x89
      | _ => Encoding.two 0x48 0x89
    emit (inst ++ memBaseDisp rdx rsi off ++ encRet)
  | .shared => emit (encMov64rr rdi rsi ++ isShared ++ encRet)
  | .rc inc n _ _ =>
    -- test sil,1 / jz heap / ret. Tagged Nats never need a frame.
    emit (Encoding.four 0x40 0xf6 0xc6 1 ++ Encoding.three 0x74 1 0xc3)
    emit (encPush rcx ++ encMov64rr rdi rsi)
    rc c inc n true
    emit (encPop rcx ++ encRet)
  | .ap mask =>
    if mask.isEmpty || mask.size > 4 || (← get).plugin then return ← framed
    let some key := applyTarget mask.size | failure
    let some (_,addr) := c.rt.find? (·.1 == key) | failure
    guard (addr != 0)
    -- Shift one register left to discard the leading table argument.
    for i in [:op.arity] do emit (encMov64rr (cArg i) (abiArgReg i))
    address rax addr
    emit (Encoding.two 0xff 0xe0)
  | .fap f t _ _ =>
    -- A raw callee already expects exactly this argument layout. Leave
    -- overflow words and the caller's return address in their places.
    if c.cell == 0 && op.arity > 0 && !(← get).plugin then
      if let some target ← lookup c f then
        guard (target.arity == op.arity && op.arity ≤ maxParams)
        match target with
        | .localFn l => return ← branch (Encoding.one 0xe9) l.raw
        | .published _ raw _ =>
          address rax raw
          return ← emit (Encoding.two 0xff 0xe0)
    if [`Nat.add,`Nat.sub,`Nat.mul,`Nat.decEq,`Nat.decLt,`Nat.decLe].contains f then
      guard (op.arity == 2)
      emit (encPush rcx ++ encMov64rr rdi rsi ++ encMov64rr rsi rdx)
      natOp c (← runtimeType t) f
      emit (encPop rcx ++ encRet)
    else framed
  | _ => framed
where
  -- Materialize only the arguments of this operation. This also preserves
  -- captured values through allocation and makes parallel C moves safe.
  framed : Emit Unit := do
    let n := op.arity
    let ctx := {c with slots := n, voids := [], floats := []}
    enter {words := n}
    for i in [:n] do incoming false i
    match op with
    | .fap f t mask voids =>
      applyFn {ctx with voids := voids.map VarId.mk} (← runtimeType t) f (importArgs mask)
    | .pap f mask => pap ctx f (importArgs mask)
    | .ap mask => ap ctx ⟨1⟩ (importArgs mask 2)
    | .ctor i reuse =>
      let info : CtorInfo := ⟨i.name,i.cidx,i.size,i.usize,i.ssize⟩
      let first := if reuse.isSome then 2 else 1
      constructor ctx info (importArgs (Array.replicate i.size false) first)
        (reuse.map fun u => (⟨1⟩,u))
    | .reset k => reset ctx k ⟨1⟩
    | .del => readSlot rdi 1; runtimeCall ctx "del"
    | .box t => readSlot rax 1; boxRax ctx (← runtimeType t)
    | .literal s => expression ctx .object (.lit (.str s))
    | _ => failure
    finish

private structure Prepared where
  ir : Sinter.Ir.SinterModule
  imports : Array Import
  witness : X64ModWitness
  size : Nat

private def prepare (d : Decl) : Option Prepared := do
  let l ← lift d
  let m := l.native
  let (_,w,size) ← x64 l m
  return ⟨m,l.imports,w,size⟩

/-- An exported plugin receives SysV arguments in RDI..R8. Shift right
before entering the raw function and zero-extend narrow inputs. -/
private def pluginEntry (ps : Array Param) : Emit Unit := do
  guard (ps.size ≤ 5)
  for i in (List.range ps.size).reverse do
    emit (encMov64rr rax (cArg i))
    narrowResult ps[i]!.ty
    emit (encMov64rr (abiArgReg i) rax)
  emit (encMov64ri rdi 0)

private def publish (c : Context) (p : Prepared) : Emit Unit := do
  let plugin := (← get).plugin
  bindLabel c.boxed
  unless plugin do adapter c
  bindLabel c.raw
  emit (Encoding.four 0xf3 0x0f 0x1e 0xfa)
  if plugin then pluginEntry c.fn.params
  let start := (← get).buf.size
  guard (start + p.size ≤ maxCodeBytes)
  modify fun s => {s with buf := s.buf.zeros p.size}
  let mut targets := #[]
  for op in p.imports do
    targets := targets.push ((← get).buf.size - start)
    hostEntry c op
    guard ((← get).buf.size ≤ maxCodeBytes)
  let some text := linkX64 p.ir p.witness p.size targets | failure
  modify fun s => {s with buf := {s.buf with bytes := text.copySlice 0 s.buf.bytes start p.size}}

end Unified

/-- A host operation is linked only once. Fall back before acquiring
resources if the declaration is outside the raw word ABI. -/
private def generate (c : Context) (b : FnBody) : Emit Unit := do
  if c.fn.params.size ≤ 5 then
    if let some p := Unified.prepare c.fn then
      return ← Unified.publish c p
  legacy c b

private def generateGroup (d : Decl) (deps : Cache.ImportIndex) (rt : Runtime) (resolve : Resolve)
    (arena : UInt64) (signature : FunId → Option Decl) (resource : Resource → UInt64) : Emit Nat := do
  let root ← enqueue d
  for i in [:maxFunctions] do
    let some l := (← get).group[i]? | break
    let .fdecl _ _ _ b info := l.fn | failure
    let voids := addVoids l.fn.params []
    generate ⟨l, deps, rt, resolve, signature, resource, arena, info.maxVar, voids,
      addFloats l.fn.params []⟩ b
  return root.raw

/-- Emit one C-ABI text section for the complete module, including the
    actual owning wrappers present in Lean's IR. No process addresses or
    JIT-only adapters may escape into a plugin. -/
def compilePlugin (ds : Array Decl) :
    Option (ByteArray × Array Nat × Array (Nat × String)) := do
  let (_, out) ← build.run {plugin := true}
  guard (out.buf.size ≤ maxCodeBytes)
  let resolved ← out.buf.resolve out.labels #[]
  return (resolved.bytes, out.group.map (fun l => out.labels[l.raw]!), out.relocs)
where
  build : Emit Unit := do
    for d in ds do
      guard (!d.params.isEmpty && !floating d.resultType &&
        d.params.all fun p => wordType p.ty && !p.ty.isVoid && !floating p.ty)
      discard <| enqueue d
    for l in (← get).group do
      let .fdecl _ _ _ b info := l.fn | failure
      generate ⟨l, {}, #[], fun _ => 0, fun _ => none, fun _ => 0, 0, info.maxVar, [], []⟩ b

/-- Publish only a complete group. The root's owning entry starts at zero. -/
@[export sinter_meta_emit]
private def compileIndexed (d : Decl) (deps : Cache.ImportIndex) (rt : Runtime)
    (resolve : Resolve) (arena : UInt64) (signature : FunId → Option Decl)
    (resource : Resource → UInt64) : Option (ByteArray × Nat × Array (Nat × String)) := do
  let (raw, out) ← (generateGroup d deps rt resolve arena signature resource).run {}
  guard (out.buf.size ≤ maxCodeBytes)
  let resolved ← out.buf.resolve out.labels #[]
  return (resolved.bytes, out.labels[raw]!, out.relocs)

def compileImage (d : Decl) (deps : Imports) (rt : Runtime)
    (resolve : Resolve := fun _ => 0) (arena : UInt64 := 0)
    (signature : FunId → Option Decl := fun _ => none)
    (resource : Resource → UInt64 := fun _ => 0) :=
  compileIndexed d (Cache.index deps) rt resolve arena signature resource

def compile (d : Decl) (deps : Imports) (rt : Runtime)
    (resolve : Resolve := fun _ => 0) (arena : UInt64 := 0)
    (signature : FunId → Option Decl := fun _ => none)
    (resource : Resource → UInt64 := fun _ => 0) : Option (ByteArray × Nat) := do
  let (code, raw, _) ← compileImage d deps rt resolve arena signature resource
  return (code, raw)

end Sinter.Jit.MetaAbiBridge
