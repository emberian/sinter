/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Jit.MetaClosuresRef
import Sinter.Backend.X64Encoding

set_option autoImplicit false
namespace Sinter.Jit.MetaAbiBridge
open Lean.IR Sinter.Backend Sinter.Backend.X64

/-! Compile well-typed Lean λRC IR. Raw calls use the Sinter module ABI,
boxed entries the owning Lean closure ABI. A group is linked in a single
W^X image. Edges out of it go to earlier images or native functions. -/

private structure LocalFn where
  fn : Decl
  boxed : Nat
  raw : Nat
  loop : Nat
  deriving Inhabited

private structure Context extends LocalFn where
  deps : Imports
  rt : Runtime
  resolve : Resolve
  signature : FunId → Option Decl
  arena : UInt64
  slots : Nat
  voids : List VarId

private structure Output where
  buf : CodeBuf := CodeBuf.empty 512
  labels : Array Nat := #[]
  group : Array LocalFn := #[]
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

private def enter (words : Nat) : Emit Unit :=
  -- ENDBR64 at both indirect entry points, including inter-image calls.
  emit (Encoding.four 0xf3 0x0f 0x1e 0xfa ++ encPush rbp ++ encMov64rr rbp rsp ++
        encGrp1Imm true 5 rsp (Int.ofNat ((words+1)/2*16)))

private def finish : Emit Unit := emit (Encoding.two 0xc9 0xc3)

private def displacement (i : Nat) : Int := -(8 * Int.ofNat i)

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
  | .uint8 | .uint16 | .uint32 | .uint64 | .usize | .object | .tobject | .tagged | .erased | .void => true
  | _ => false

private def wide (t : IRType) := t == .uint64 || t == .usize

private def callAt (addr : UInt64) : Emit Unit :=
  emit (encMov64ri rax addr ++ Encoding.two 0xff 0xd0)

private def runtimeCall (c : Context) (name : String) : Emit Unit := do
  let some (_, addr) := c.rt.find? (·.1 == name) | failure
  guard (addr != 0)
  callAt addr

private def rc (c : Context) (op : String) (n : Nat) : Emit Unit := do
  guard (n ≤ 1024)
  emit (encMov64ri rsi n.toUInt64)
  runtimeCall c op

private def unboxRax (ty : IRType) : Emit Unit := do
  guard (ty.isScalar && wordType ty)
  if wide ty then emit (encLoad64Disp rax rax 8)
  else emit (encShiftImm true 5 rax 1)

private def boxRax (c : Context) (ty : IRType) : Emit Unit := do
  guard (ty.isScalar && wordType ty)
  if wide ty then
    emit (encMov64rr rdi rax)
    runtimeCall c "box64"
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
      guard (wordType p.ty && !(p.ty.isScalar && p.borrow))
      readSlot rax (i+1)
      if p.ty.isScalar then unboxRax p.ty
      if i < regs then emit (encMov64rr (abiArgReg i) rax)
      else emit (encStore64Disp rsp rax (Int.ofNat (8*(i-regs))))
    emit (encMov64ri rdi 0)
    branch (Encoding.one 0xe8) c.raw
  save (ps.size+1) rax
  for h : i in [:ps.size] do
    if ps[i].borrow || wide ps[i].ty then
      readSlot rdi (i+1)
      rc c "drop" 1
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
private def enqueue (d : Decl) : Emit LocalFn := do
  let .fdecl _ ps ty _ info := d | failure
  guard (wordType ty && !ps.isEmpty && ps.size ≤ maxParams && ps.size ≤ info.maxVar &&
    info.maxVar ≤ 256 && info.sorryDep?.isNone && (← get).group.size < maxFunctions)
  let l : LocalFn := ⟨d, ← fresh, ← fresh, ← fresh⟩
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
  let some (d, raw, boxed) := c.deps.find? (·.1.name == f) | return none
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

/-- Keep all sources in their frame slots until the last register and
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
  | .published _ _ boxed => emit (encMov64ri rsi boxed)
  withVector c ys do
    emit (encMov64ri rdi c.arena ++ encMov64ri rdx arity.toUInt64 ++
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
  | .uint32 => emit (encMov32rr rax rax)
  | _ => pure ()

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
    | none | some .opaque => pure (d.name.mangle, false)
    | _ => failure
  let addr := if let some (_, p) := c.rt.find? (·.1 == symbol) then p else c.resolve symbol
  guard (addr != 0)
  let args := (d.params.zip ys).filterMap fun (p, a) =>
    if p.ty.isVoid || (foreign && p.ty.isErased) then none else some a
  withArgs c true args (callAt addr)
  narrowResult ty

/-- Zero-argument references can be data or lazy constants. Never call them. -/
private def nativeCall (c : Context) (ty : IRType) (f : FunId) (ys : Array Arg) : Emit Unit := do
  guard (!ys.isEmpty && ys.size ≤ maxParams)
  if let some d := c.signature f then return ← importedCall c ty d ys
  -- Older hosts have no signature lookup. Reject ambiguous interior world
  -- tokens. A trailing dummy word is harmless on SysV.
  if (unwrapped? f).isNone then
    for h : i in [:ys.size] do
      if i + 1 < ys.size then
        let .var x := ys[i] | failure
        guard (!c.voids.contains x)
  let addr := c.resolve f.mangle
  guard (addr != 0)
  withArgs c true ys (callAt addr)
  narrowResult ty

private def direct (c : Context) (target : Entry) (boxed : Bool) (ys : Array Arg) : Emit Unit := do
  guard (ys.size == target.arity && ys.size ≤ maxParams)
  withArgs c boxed ys do
    if !boxed then emit (encMov64ri rdi 0)
    match target with
    | .localFn l => branch (Encoding.one 0xe8) (if boxed then l.boxed else l.raw)
    | .published _ raw adapter => callAt (if boxed then adapter else raw)

private def applyFn (c : Context) (ty : IRType) (f : FunId) (ys : Array Arg) : Emit Unit := do
  guard (!ys.isEmpty)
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
  | `UInt64.toUSize | `USize.toUInt64 =>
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
    runtimeCall c f.toString
    narrowResult ty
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
  let disp := Int.ofNat (8 + off)
  match t with
  | .uint8 | .uint16 =>
    emit (Encoding.two 0x0f (if t == .uint8 then 0xb6 else 0xb7) ++ memBaseDisp rax rax disp)
  | .uint32 => emit (Encoding.one 0x8b ++ memBaseDisp rax rax disp)
  | _ => emit (encLoad64Disp rax rax disp)

private def expression (c : Context) (ty : IRType) (e : Expr) : Emit Unit := do
  match e with
  | .lit (.num n) =>
    if ty.isScalar then emit (encMov64ri rax n.toUInt64)
    else
      guard (n < 2^63)
      emit (encMov64ri rax (n*2+1).toUInt64)
  | .ctor i ys =>
    guard (i.cidx < 244 && i.size == ys.size && i.size < 256 && i.usize == 0 && i.ssize == 0)
    if ys.isEmpty then emit (encMov64ri rax (i.cidx*2+1).toUInt64)
    else
      emit (encMov64ri rdi i.cidx.toUInt64 ++ encMov64ri rsi i.size.toUInt64 ++ encMov64ri rdx 0)
      runtimeCall c "alloc"
      for h : j in [:ys.size] do
        argument c rcx ys[j]
        emit (encStore64Disp rax rcx (Int.ofNat (8+8*j)))
  | .isShared x =>
    argument c rdi (.var x)
    runtimeCall c "isShared"
  | .proj i x | .uproj i x => field c x (8*i) ty
  | .sproj i off x => field c x (8*i+off) ty
  | .box t x => argument c rax (.var x); boxRax c t
  | .unbox x => argument c rax (.var x); unboxRax ty
  | .fap f ys => applyFn c ty f ys
  | .pap f ys => pap c f ys
  | .ap x ys => ap c x ys
  | _ => failure

private abbrev Joins := List (JoinPointId × Nat × Array Param)

/-- Read all sources before overwriting any destination (including cycles). -/
private def jump (c : Context) (label : Nat) (ps : Array Param) (ys : Array Arg) : Emit Unit := do
  guard (ys.size == ps.size && ys.size ≤ maxParams)
  withArgs c false ys do
    for h : i in [:ps.size] do
      guard (wordType ps[i].ty && 0 < ps[i].x.idx && ps[i].x.idx ≤ c.slots)
      if i < regCount false then save ps[i].x.idx (abiArgReg i)
      else
        emit (encLoad64Disp rax rsp (Int.ofNat (8*(i - regCount false))))
        save ps[i].x.idx rax
  branch (Encoding.one 0xe9) label

private def addVoids (ps : Array Param) (acc : List VarId) :=
  ps.foldl (fun xs p => if p.ty.isVoid then p.x :: xs else xs) acc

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
    save x.idx rax
    body (if ty.isVoid then { c with voids := x :: c.voids } else c) joins k fuel
  | .set x i a k =>
    -- λRC has already moved the old field out of the exclusive constructor.
    guard (i < 256)
    argument c rax (.var x)
    argument c rcx a
    emit (encStore64Disp rax rcx (Int.ofNat (8+8*i)))
    body c joins k fuel
  | .del x k =>
    -- Discard an unused reuse token without releasing moved fields again.
    argument c rdi (.var x)
    runtimeCall c "del"
    body c joins k fuel
  | .inc x n _ _ k | .dec x n _ _ k =>
    argument c rdi (.var x)
    rc c (if b matches .inc .. then "inc" else "drop") n
    body c joins k fuel
  | .case _ x ty alts =>
    guard (wordType ty && !alts.isEmpty && alts.size ≤ 256)
    if ty.isScalar then argument c rax (.var x)
    else
      argument c rdi (.var x)
      runtimeCall c "tag"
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
    body { c with voids := addVoids ps c.voids } joins v fuel
  | .jmp j ys =>
    let some (_, label, ps) := joins.find? (·.1 == j) | failure
    jump c label ps ys
  | .ret a => argument c rax a; finish
  | _ => failure

private def generate (c : Context) (b : FnBody) : Emit Unit := do
  bindLabel c.boxed
  adapter c
  bindLabel c.raw
  enter c.slots
  let ps := c.fn.params
  for h : i in [:ps.size] do
    guard (ps[i].x.idx == i+1)
    incoming false i
  bindLabel c.loop
  body c [] b 256

private def generateGroup (d : Decl) (deps : Imports) (rt : Runtime) (resolve : Resolve)
    (arena : UInt64) (signature : FunId → Option Decl) : Emit Nat := do
  let root ← enqueue d
  for i in [:maxFunctions] do
    let some l := (← get).group[i]? | break
    let .fdecl _ _ _ b info := l.fn | failure
    let voids := addVoids l.fn.params []
    generate ⟨l, deps, rt, resolve, signature, arena, info.maxVar, voids⟩ b
  return root.raw

/-- Publish only a complete group. The root's owning entry starts at zero. -/
@[export sinter_meta_emit]
def compile (d : Decl) (deps : Imports) (rt : Runtime)
    (resolve : Resolve := fun _ => 0) (arena : UInt64 := 0)
    (signature : FunId → Option Decl := fun _ => none) : Option (ByteArray × Nat) := do
  let (raw, out) ← (generateGroup d deps rt resolve arena signature).run {}
  guard (out.buf.size ≤ maxCodeBytes)
  let resolved ← out.buf.resolve out.labels #[]
  return (resolved.bytes, out.labels[raw]!)

end Sinter.Jit.MetaAbiBridge
