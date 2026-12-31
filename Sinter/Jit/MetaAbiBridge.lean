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
-- λRC permits separate arms to reuse a local slot. Assign each binder
-- a distinct SSA ID, keeping the enclosing scope for sibling arms and
-- join continuations. Join labels have a separate namespace.
private abbrev Vars := Std.HashMap Nat Nat
private abbrev Convert := StateT Nat Option

private def bindVar (limit : Nat) (x : VarId) : Convert Nat := do
  guard (0 < x.idx && x.idx ≤ limit && (← get) < 4096)
  modifyGet fun n => (n+1,n+1)

private def bindParams (limit : Nat) (vs : Vars) (ps : Array Param) :
    Convert (Vars × Array IrParam) := do
  let mut env := vs
  let mut out : Array IrParam := #[]
  for p in ps do
    guard (!env.contains p.x.idx)
    let id ← bindVar limit p.x
    env := env.insert p.x.idx id
    out := out.push ⟨id,p.borrow,← ty p.ty⟩
  return (env,out)

-- Zero is the invalid ID rejected by the lifter, even for dead uses.
private def useVar (vs : Vars) (x : VarId) := vs.getD x.idx 0
private def arg (vs : Vars) : Arg → IrArg
  | .var x => .var (useVar vs x)
  | .erased => .erased

private def ctor (i : CtorInfo) : IrCtor := ⟨i.name,i.cidx,i.size,i.usize,i.ssize⟩

private def expr (vs : Vars) : Expr → Option IrExpr
  | .ctor i a => some (.ctor (ctor i) (a.map (arg vs)))
  | .reset n x => some (.reset n (useVar vs x))
  | .reuse x i u a => some (.reuse (useVar vs x) (ctor i) u (a.map (arg vs)))
  | .proj i x => some (.proj i (useVar vs x)) | .uproj i x => some (.uproj i (useVar vs x))
  | .sproj i o x => some (.sproj i o (useVar vs x))
  | .fap f a => some (.fap f (a.map (arg vs))) | .pap f a => some (.pap f (a.map (arg vs)))
  | .ap x a => some (.ap (useVar vs x) (a.map (arg vs)))
  | .box t x => do return .box (← ty t) (useVar vs x)
  | .unbox x => some (.unbox (useVar vs x)) | .isShared x => some (.isShared (useVar vs x))
  | .lit (.num n) => some (.lit (.num n)) | .lit (.str s) => some (.lit (.str s))

private def body (limit : Nat) (vs : Vars) (b : FnBody) (fuel : Nat) : Convert IrFnBody := do
  let fuel+1 := fuel | failure
  let go := fun k => body limit vs k fuel
  match b with
  | .vdecl x t e k =>
    let id ← bindVar limit x
    let rhs ← expr vs e
    return .vdecl id (← ty t) rhs (← body limit (vs.insert x.idx id) k fuel)
  | .jdecl j ps v k =>
    let (inner,qs) ← bindParams limit vs ps
    return .jdecl j.idx qs (← body limit inner v fuel) (← go k)
  | .jmp j a => return .jmp j.idx (a.map (arg vs))
  | .case n x t as =>
    guard (as.size ≤ 256)
    return .case n (useVar vs x) (← ty t) (← as.toList.mapM fun
      | .ctor i v => do return (some (ctor i),← go v)
      | .default v => do return (none,← go v))
  | .ret a => return .ret (arg vs a)
  | .inc x n c p k => return .inc (useVar vs x) n c p (← go k)
  | .dec x n c p k => return .dec (useVar vs x) n c p (← go k)
  | .del x k => return .del (useVar vs x) (← go k)
  | .set x i a k => return .set (useVar vs x) i (arg vs a) (← go k)
  | .uset x i y k => return .uset (useVar vs x) i (useVar vs y) (← go k)
  | .sset x i o y t k => return .sset (useVar vs x) i o (useVar vs y) (← ty t) (← go k)
  | .setTag x n k => return .setTag (useVar vs x) n (← go k)
  | .unreachable => return .unreachable

def ofDecl : Decl → Option IrDecl
  | .extern f ps t _ => do return .extern f (← ps.mapM param) (← ty t)
  | .fdecl f ps t b i => do
    guard (i.sorryDep?.isNone && i.maxVar ≤ 4096 && ps.size ≤ maxParams)
    let ((vs,qs),n) ← (bindParams i.maxVar {} ps).run 0
    let (k,count) ← (body i.maxVar vs b 4096).run n
    return .fdecl f qs (← ty t) k count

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
  argTypes : Array (Option IRType) := #[]

private structure Output where
  buf : CodeBuf := CodeBuf.empty 512
  labels : Array Nat := #[]
  group : Array LocalFn := #[]
  -- In a plugin these are PLT32 calls. For the JIT they point to the
  -- immediate field of a MOVABS, never to a literal with the same bits.
  relocs : Array (Nat × String) := #[]
  plugin : Bool := false
  deriving Inhabited

private abbrev Emit := StateT Output Option

private def emit (e : Encoding) : Emit Unit :=
  modify fun s => { s with buf := e.emit s.buf }

private def fresh : Emit Nat :=
  modifyGet fun s => (s.labels.size, { s with labels := s.labels.push 0 })

private def bindLabel (i : Nat) : Emit Unit :=
  modify fun s => { s with labels := s.labels.set! i s.buf.size }

private def branch (opc : Encoding) (i : Nat) : Emit Unit :=
  emit (opc ++ Encoding.fix (.func i) .rel32)

private def displacement (i : Nat) : Int := -(8 * Int.ofNat i)

-- Only ABI adapters need a frame here. SSA locals belong to the backend.
private def enter (words : Nat) : Emit Unit := do
  emit (Encoding.four 0xf3 0x0f 0x1e 0xfa ++ encPush rbp ++ encMov64rr rbp rsp)
  let bytes := (words+1)/2*16
  if bytes != 0 then emit (encGrp1Imm true 5 rsp bytes)

private def finish : Emit Unit := emit (Encoding.two 0xc9 0xc3)

private def save (i : Nat) (r : PReg) : Emit Unit :=
  emit (encStore64Disp rbp r (displacement i))

private def readSlot (r : PReg) (i : Nat) : Emit Unit :=
  emit (encLoad64Disp r rbp (displacement i))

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
  enter (ps.size + 1)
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

/-- Enqueue once before emitting any body, so back edges already have labels. -/
private def enqueue (d : Decl) (cell : UInt64 := 0) : Emit LocalFn := do
  let .fdecl _ ps ty _ info := d | failure
  guard (wordType ty && ps.size ≤ maxParams && ps.size ≤ info.maxVar &&
    info.maxVar ≤ 4096 && info.sorryDep?.isNone && (← get).group.size < maxFunctions)
  let l : LocalFn := ⟨d, ← fresh, ← fresh, cell⟩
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
    stack argument has been read. -/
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

private inductive Location where
  | gp (r : PReg)
  | xmm (r : PReg)
  | stack (i : Nat)

/-- SysV assigns integer and SSE registers independently. Both banks spill
into one area in source order, with any alignment pad after the last word. -/
private def sysV (ps : Array Param) : Array Location × Nat := Id.run do
  let mut gp := 0
  let mut fp : Nat := 0
  let mut stack := 0
  let mut locs : Array Location := #[]
  for p in ps do
    if floating p.ty && fp < 8 then
      locs := locs.push (.xmm fp.toUInt8)
      fp := fp + 1
    else if !floating p.ty && gp < 6 then
      locs := locs.push (.gp (cArg gp))
      gp := gp + 1
    else
      locs := locs.push (.stack stack)
      stack := stack + 1
  return (locs,stack)

-- MOVD zeroes the upper half of the word for Float32. Neither direction
-- performs floating arithmetic or canonicalizes a NaN.
private def xmmMove (toXmm : Bool) (r : PReg) (ty : IRType) :=
  encSseRR (Encoding.one 0x66) (Encoding.two 0x0f (if toXmm then 0x6e else 0x7e))
    r rax (ty == .float)

private def withCArgs (c : Context) (args : Array (Param × Arg)) (addr : UInt64)
    (symbol : String) : Emit Unit := do
  let (locs,stack) := sysV (args.map Prod.fst)
  withStack stack do
    for (p,a) in args, loc in locs do
      match loc with
      | .gp r => argument c r a
      | .xmm r => argument c rax a; emit (xmmMove true r p.ty)
      | .stack i => argument c rax a; emit (encStore64Disp rsp rax (8*i : Nat))
    callAt addr symbol

private def sameFloatAbi (a b : IRType) :=
  if floating a || floating b then a == b else true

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
  guard (sameFloatAbi d.resultType ty && c.argTypes.size == d.params.size)
  for p in d.params, t in c.argTypes do
    guard (sameFloatAbi p.ty (t.getD .erased))
  withCArgs c args addr symbol
  if floating ty then return ← emit (xmmMove false 0 ty)
  narrowResult ty

/-- Zero-argument references can be data or lazy constants. Never call them. -/
private def nativeCall (c : Context) (ty : IRType) (f : FunId) (ys : Array Arg) : Emit Unit := do
  guard (!ys.isEmpty && ys.size ≤ maxParams)
  if let some d := c.signature f then return ← importedCall c ty d ys
  guard (!floating ty && !c.argTypes.any (fun t => t.any floating))
  -- Without a signature, only a trailing dummy word is unambiguous.
  if (unwrapped? f).isNone then
    for t in c.argTypes, i in [:ys.size] do
      if i+1 < ys.size then guard (t.any fun ty => !ty.isVoid)
  let addr := c.resolve f.mangle
  guard (addr != 0)
  withArgs c true ys (callAt addr f.mangle)
  narrowResult ty

private def directBoxed (c : Context) (target : Entry) (ys : Array Arg) : Emit Unit := do
  guard (ys.size == target.arity && ys.size ≤ maxParams && !(← get).plugin)
  withArgs c true ys do
    match target with
    | .localFn l => branch (Encoding.one 0xe8) l.boxed
    | .published _ _ adapter => callAt adapter

private def loadWord (t : IRType) (base : PReg) (disp : Int) : Encoding :=
  match width t with
  | 1 | 2 =>
    Encoding.two 0x0f (if t == .uint8 then 0xb6 else 0xb7) ++ memBaseDisp rax base disp
  | 4 => Encoding.one 0x8b ++ memBaseDisp rax base disp
  | _ => encLoad64Disp rax base disp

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
      return ← emit (loadWord ty rax 0)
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

/-- Both operands are borrowed. Keep the original raw RSI and RDX until
    the last overflow test. Only a promotion or boxed operand needs the
    aligned C call frame and the move to the runtime argument registers. -/
private def natOp (c : Context) (ty : IRType) (f : FunId) : Emit Unit := do
  let slow ← fresh
  -- The low bit of the intersection is set only for two immediates.
  emit (encMov32rr rax rsi ++ encBinRr false 0x21 rax rdx)
  branch (Encoding.four 0xa8 1 0x0f 0x84) slow
  match f with
  | `Nat.add =>
    -- (2a+1) - 1 + (2b+1). Carry means the tagged sum needs a heap box.
    emit (Encoding.four 0x48 0x8d 0x46 0xff ++ encBinRr true 0x01 rax rdx)
    branch (Encoding.two 0x0f 0x82) slow
  | `Nat.sub =>
    -- Saturate to zero on unsigned borrow, then set the tag.
    emit (encMov64ri rcx 0 ++ encMov64rr rax rsi ++ encBinRr true 0x29 rax rdx ++
      Encoding.four 0x48 0x0f 0x42 0xc1 ++ encGrp1Imm true 1 rax 1)
  | `Nat.mul =>
    -- The nonnegative signed 64-bit range is exactly the small Nat range.
    emit (encMov64rr rax rsi ++ encShiftImm true 5 rax 1 ++
      encMov64rr rcx rdx ++ encShiftImm true 5 rcx 1 ++ encImulRr true rax rcx)
    branch (Encoding.two 0x0f 0x80) slow
    emit (encShiftImm true 4 rax 1 ++ encGrp1Imm true 1 rax 1)
  | `Nat.decEq | `Nat.decLe | `Nat.decLt =>
    let cc := if f == `Nat.decEq then 4 else if f == `Nat.decLt then 2 else 6
    emit (encBinRr true 0x39 rsi rdx ++ encSetccRax cc)
  | _ => failure
  emit encRet
  bindLabel slow
  emit (encPush rcx ++ encMov64rr rdi rsi ++ encMov64rr rsi rdx)
  runtimeCall c f.toString
  narrowResult ty
  emit (encPop rcx ++ encRet)

private def applyFn (c : Context) (ty : IRType) (f : FunId) (ys : Array Arg) : Emit Unit := do
  if ys.isEmpty then return ← loadConst c f ty
  if c.cell == 0 then
    if let some base := unwrapped? f then
      if let some target ← lookup c base then return ← directBoxed c target ys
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
  | _ => nativeCall c ty f ys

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

namespace Unified
open Sinter.Frontend.LambdaRcIr

private def runtimeType : IrType → Option IRType
  | .uint8 => some .uint8 | .uint16 => some .uint16 | .uint32 => some .uint32
  | .uint64 => some .uint64 | .usize => some .usize | .void => some .void
  | .tobject => some .tobject | .object => some .object | .tagged => some .tagged
  | .erased => some .erased | .float => some .float | .float32 => some .float32
  | _ => none

private def importArgs (mask : Array Bool) (first := 1) : Array Arg :=
  mask.mapIdx fun i erased => if erased then .erased else .var ⟨i+first⟩

/-- The out-of-line adapter and a relaxed call use the same load.
Only a definite heap pointer may read the tag byte at offset seven. -/
private def readOp : Import → Option Encoding
  | .heapTag => some (loadWord .uint8 rsi 7)
  | .read off ty => do
    guard (8 ≤ off && off < 65544)
    return loadWord (← runtimeType ty) rsi off
  | _ => none

/-- Small leaf adapters consume raw ABI registers directly. The slow
path can call a C function and must realign the stack on entry. -/
private def hostEntry (c : Context) (op : Import) : Emit Unit := do
  match op with
  | .tag => emit (encMov64rr rax rsi ++ objectTag ++ encRet)
  | .heapTag | .read .. =>
    let some load := readOp op | failure
    emit (load ++ encRet)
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
  | .fap f t _ =>
    -- A raw callee already expects exactly this argument layout. Leave
    -- overflow words and the caller's return address in their places.
    if c.cell == 0 && op.arity > 0 then
      if let some target ← lookup c f then
        guard (target.arity == op.arity && op.arity ≤ maxParams)
        match target with
        | .localFn l => return ← branch (Encoding.one 0xe9) l.raw
        | .published _ raw _ =>
          address rax raw
          return ← emit (Encoding.two 0xff 0xe0)
    if [`Nat.add,`Nat.sub,`Nat.mul,`Nat.decEq,`Nat.decLt,`Nat.decLe].contains f then
      guard (op.arity == 2)
      natOp c (← runtimeType t) f
    else framed
  | _ => framed
where
  -- Materialize only the arguments of this operation. This also preserves
  -- captured values through allocation and makes parallel C moves safe.
  framed : Emit Unit := do
    let n := op.arity
    let ctx := {c with slots := n}
    enter n
    for i in [:n] do incoming false i
    match op with
    | .fap f t args =>
      let some argTypes := args.mapM (fun
        | some ty => some <$> runtimeType ty
        | none => some none) | failure
      applyFn {ctx with argTypes} (← runtimeType t) f (importArgs (args.map Option.isNone))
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
    | .literal s =>
      let ptr := c.resource (.literal s)
      guard (ptr != 0)
      emit (encMov64ri rdi ptr)
      runtimeCall ctx "retain"
    | _ => failure
    finish

/-- Public module symbols use SysV. All intra-image calls, including
recursive ones, use the same raw word layout as the interpreter. -/
private def pluginEntry (c : Context) : Emit Unit := do
  let ps := c.fn.params
  let (locs,_) := sysV ps
  enter ps.size
  for p in ps, loc in locs, i in [:ps.size] do
    match loc with
    | .gp r => emit (encMov64rr rax r)
    | .xmm r => emit (xmmMove false r p.ty)
    | .stack j => emit (encLoad64Disp rax rbp (16 + 8*j : Nat))
    narrowResult p.ty
    save (i+1) rax
  withArgs {c with slots := ps.size} false (importArgs (Array.replicate ps.size false)) do
    emit (encMov64ri rdi 0)
    branch (Encoding.one 0xe8) c.raw
  if floating c.fn.resultType then emit (xmmMove true 0 c.fn.resultType)
  finish

/-- A gap in the adapter stream. Import offsets are relative to the
first byte after the gap. No native code has been requested yet. -/
private structure Pending where
  plan : LiftPlan
  start : Nat
  imports : Array Nat

/-- Resolve the entire group with the real adapters. They discover local
callees and can refuse a missing binding, signature or resource. -/
private def prepare (c : Context) : Emit Pending := do
  let some plan := ofDecl c.fn >>= planLift | failure
  bindLabel c.boxed
  if (← get).plugin then pluginEntry c else adapter c
  bindLabel c.raw
  emit (Encoding.four 0xf3 0x0f 0x1e 0xfa)
  let start := (← get).buf.size
  guard (start ≤ maxCodeBytes)
  let mut imports := #[]
  for op in plan.imports do
    imports := imports.push ((← get).buf.size - start)
    hostEntry c op
    guard ((← get).buf.size ≤ maxCodeBytes)
  return ⟨plan, start, imports⟩

/-- A raw read takes its object in RSI and returns the word in RAX.
With a short displacement the load fits in CALL's five bytes. -/
private def shortRead (op : Import) : Option {e : Encoding // e.length = 5} := do
  let load ← readOp op
  match h : load.length with
  | 3 => return ⟨load ++ Encoding.two 0x66 0x90, by change load.length + 2 = 5; omega⟩
  | 4 => return ⟨load ++ Encoding.one 0x90, by change load.length + 1 = 5; omega⟩
  | _ => none

private def replaceCall (text : ByteArray) (pc : Nat) (e : {e : Encoding // e.length = 5}) :=
  (e.val.emit CodeBuf.empty).bytes.copySlice 0 text pc 5 false

/-- Every short read occupies precisely the original call slot. Keep
all other instructions, branch targets and observation PCs in place. -/
private theorem replaceCall_layout (text : ByteArray) (pc : Nat) (fit : pc+5 ≤ text.size)
    (e : {e : Encoding // e.length = 5}) :
    (replaceCall text pc e).size = text.size ∧
    replaceCall text pc e = text.extract 0 pc ++ (e.val.emit CodeBuf.empty).bytes ++
      text.extract (pc+5) text.size := by
  let bytes := (e.val.emit CodeBuf.empty).bytes
  have size : bytes.size = 5 := e.val.sized.trans e.property
  have same : bytes.extract 0 5 = bytes := size ▸ ByteArray.extract_zero_size
  have eq : replaceCall text pc e =
      text.extract 0 pc ++ bytes ++ text.extract (pc+5) text.size := by
    unfold replaceCall
    rw [ByteArray.copySlice_eq_append]
    change text.extract 0 pc ++ bytes.extract 0 (0+5) ++
      text.extract (pc + min 5 (bytes.size - 0)) text.size = _
    rw [Nat.zero_add, same, size, Nat.sub_zero, show min (5 : Nat) 5 = 5 by decide]
  refine ⟨?_,eq⟩
  rw [eq, ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, size]
  omega

/-- Obtain call sites from the emitter's relocation records. Require
the same allocation and byte-for-byte agreement with the linked replay.
Tail jumps must still reach the returning adapter. -/
private def inlineReads (l : Lifted) (m : Sinter.Ir.SinterModule) (w : X64ModWitness)
    (targets : Array Nat) (body : ByteArray) : Option ByteArray := do
  let fn ← m.funcs[0]?
  let t ← plannedTemplate false m fn (← decodeNative fn) (← w.funcs[0]?).alloc
  let resolved ← t.buf.resolve (#[0] ++ targets) #[]
  guard (resolved.bytes == body)
  let mut out := body
  for f in t.buf.fixups do
    let .func (i+1) := f.target | continue
    let some load := shortRead (← l.imports[i]?) | continue
    let .rel32 := f.kind | none
    guard (0 < f.offset && f.offset + 4 ≤ body.size)
    if body[f.offset-1]! == 0xe8 then out := replaceCall out (f.offset-1) load
  return out

/-- Insert each checked body immediately before its imports. A body uses
only local displacements. Adapter labels and relocation sites move by
the total length of bodies inserted at or before their old offset. -/
private def publish (plans : Array Pending) : Emit Unit := do
  let adapters := (← get).buf
  guard adapters.obs.isEmpty
  -- Check the entire linked group before optimizing any member.
  let some bodies := plans.mapM (·.plan.finish) | failure
  let mut shifts : Array (Nat × Nat) := #[]
  let mut text := ByteArray.empty
  let mut cursor := 0
  for p in plans, l in bodies do
    let m := l.native
    let some (_,w,size) := x64 l m | failure
    let shift := text.size - cursor + size
    guard (adapters.size + shift ≤ maxCodeBytes)
    let targets := p.imports.map (size + ·)
    let some body := linkX64 m w size targets | failure
    let body := if l.imports.any fun op => (shortRead op).isSome then
        (inlineReads l m w targets body).getD body
      else body
    text := adapters.bytes.copySlice cursor text text.size (p.start - cursor) false
    text := body.copySlice 0 text text.size size false
    cursor := p.start
    shifts := shifts.push (cursor,shift)
  text := adapters.bytes.copySlice cursor text text.size (adapters.size - cursor)
  let move := fun (pos : Nat) => Id.run do
    for i in [:shifts.size] do
      let (off,delta) := shifts[shifts.size-1-i]!
      if off ≤ pos then return pos + delta
    return pos
  let some fixups := adapters.fixups.mapM (fun f => do
    let .rel32 := f.kind | none
    some {f with offset := move f.offset}) | failure
  modify fun s => {s with
    buf := {bytes := text, fixups}
    labels := s.labels.map move
    relocs := s.relocs.map fun (off,name) => (move off,name)}

end Unified

private def generateGroup (d : Decl) (deps : Cache.ImportIndex) (rt : Runtime) (resolve : Resolve)
    (arena : UInt64) (signature : FunId → Option Decl) (resource : Resource → UInt64) : Emit Nat := do
  let root ← enqueue d
  let mut plans := #[]
  for i in [:maxFunctions] do
    let some l := (← get).group[i]? | break
    plans := plans.push (← Unified.prepare ⟨l, deps, rt, resolve, signature, resource, arena, 0, #[]⟩)
  Unified.publish plans
  return root.raw

/-- Emit one C-ABI text section for the complete module, including the
    actual owning wrappers present in Lean's IR. No process addresses or
    JIT-only adapters may escape into a plugin. -/
def compilePlugin (ds : Array Decl) :
    Option (ByteArray × Array Nat × Array (Nat × String)) := do
  let (_, out) ← build.run {plugin := true}
  guard (out.buf.size ≤ maxCodeBytes)
  let resolved ← out.buf.resolve out.labels #[]
  return (resolved.bytes, out.group.map (fun l => out.labels[l.boxed]!), out.relocs)
where
  build : Emit Unit := do
    for d in ds do
      guard (!d.params.isEmpty &&
        d.params.all fun p => wordType p.ty && !p.ty.isVoid)
      discard <| enqueue d
    let plans ← (← get).group.mapM fun l =>
      Unified.prepare ⟨l, {}, #[], fun _ => 0, fun _ => none, fun _ => 0, 0, 0, #[]⟩
    Unified.publish plans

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
