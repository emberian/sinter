/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Jit.MetaClosuresRef
import Sinter.Backend.CodeBuf

/-! Canonical, address-independent inputs to the metaprogram compiler.
    The published bindings are returned separately in first-use order. -/

set_option autoImplicit false
namespace Sinter.Jit.MetaAbiBridge.Cache
open Lean.IR Sinter.Backend

/-- One index per provider context. Cache keys and emitted calls must see
    the same bindings, including a previous miss promoted to a raw entry. -/
abbrev ImportIndex := Std.HashMap FunId (Decl × UInt64 × UInt64)

def index (deps : Imports) : ImportIndex :=
  deps.foldr (fun item m => m.insert item.1.name item) {}

@[export sinter_meta_empty_imports]
def emptyImports (capacity : USize) : ImportIndex :=
  Std.HashMap.emptyWithCapacity capacity.toNat

@[export sinter_meta_remember]
def remember (deps : ImportIndex) (d : Decl) (raw boxed : UInt64) (limit : USize) : ImportIndex :=
  if raw == 0 && deps.size ≥ limit.toNat then deps
  else deps.insert d.name (d, raw, boxed)

private structure Inputs where
  buf : ByteArray := ByteArray.emptyWithCapacity 512
  ids : Std.HashMap FunId Nat := {}
  refs : Array FunId := #[]

private abbrev Write := StateT Inputs Option

@[inline] private def byte (b : UInt8) : Write Unit :=
  modify fun s => {s with buf := s.buf.push b}

private def largeNat (n : Nat) : Write Unit := do
  guard (n < 2^64)
  modify fun s => {s with buf := (CodeBuf.pushU64LE {bytes := s.buf.push 255} n.toUInt64).bytes}

@[inline] private def nat (n : Nat) : Write Unit :=
  if n < 255 then byte n.toUInt8 else largeNat n

private def string (v : String) : Write Unit := do
  nat v.utf8ByteSize
  modify fun s => {s with buf := s.buf ++ v.toUTF8}

private def name : Lean.Name → Write Unit
  | .anonymous => byte 0
  | .str p s => byte 1 *> string s *> name p
  | .num p n => byte 2 *> nat n *> name p

private def ty : IRType → Write Unit
  | .float => byte 0 | .uint8 => byte 1 | .uint16 => byte 2 | .uint32 => byte 3
  | .uint64 => byte 4 | .usize => byte 5 | .erased => byte 6 | .object => byte 7
  | .tobject => byte 8 | .float32 => byte 9 | .tagged => byte 10 | .void => byte 11
  | _ => failure

private def params (ps : Array Param) : Write Unit := do
  nat ps.size
  for p in ps do nat p.x.idx; ty p.ty; byte p.borrow.toUInt8

private def ctor (i : CtorInfo) : Write Unit := do
  name i.name; nat i.cidx; nat i.size; nat i.usize; nat i.ssize

@[inline] private def arg : Arg → Write Unit
  | .var x => byte 0 *> nat x.idx
  | .erased => byte 1

private def args (ys : Array Arg) : Write Unit := do
  nat ys.size
  for a in ys do arg a

-- Number callees at their first occurrence. Subsequent calls only need
-- the small ordinal, even for long package-qualified names.
private def ref (f : FunId) : Write Unit := do
  if let some i := (← get).ids[f]? then
    nat (i + 1)
  else
    byte 0; name f
    modify fun s => {s with refs := s.refs.push f, ids := s.ids.insert f s.ids.size}

private def expr (e : Expr) : Write Unit := do
  match e with
  | .ctor i ys => byte 0; ctor i; args ys
  | .reset n x => byte 1; nat n; nat x.idx
  | .reuse x i h ys => byte 2; nat x.idx; ctor i; byte h.toUInt8; args ys
  | .proj i x => byte 3; nat i; nat x.idx
  | .uproj i x => byte 4; nat i; nat x.idx
  | .sproj i j x => byte 5; nat i; nat j; nat x.idx
  | .fap f ys =>
    -- Nullary cells and initialized globals have per-image ownership.
    guard (!ys.isEmpty)
    byte 6; ref f; args ys
  | .pap f ys => byte 7; ref f; args ys
  | .ap x ys => byte 8; nat x.idx; args ys
  | .box t x => byte 9; ty t; nat x.idx
  | .unbox x => byte 10; nat x.idx
  | .lit (.num n) => byte 11; nat n
  | .isShared x => byte 12; nat x.idx
  | .lit (.str _) => failure

private def body (b : FnBody) (fuel : Nat) : Write Unit := do
  let fuel+1 := fuel | failure
  guard ((← get).buf.size ≤ maxCodeBytes)
  match b with
  | .vdecl x t e k => byte 0; nat x.idx; ty t; expr e; body k fuel
  | .jdecl j ps v k => byte 1; nat j.idx; params ps; body v fuel; body k fuel
  | .set x i a k => byte 2; nat x.idx; nat i; arg a; body k fuel
  | .setTag x i k => byte 3; nat x.idx; nat i; body k fuel
  | .uset x i y k => byte 4; nat x.idx; nat i; nat y.idx; body k fuel
  | .sset x i j y t k => byte 5; nat x.idx; nat i; nat j; nat y.idx; ty t; body k fuel
  | .inc x n c p k | .dec x n c p k =>
    byte (if b matches .inc .. then 6 else 7)
    nat x.idx; nat n; byte c.toUInt8; byte p.toUInt8; body k fuel
  | .del x k => byte 8; nat x.idx; body k fuel
  | .case tid x t alts =>
    byte 9; name tid; nat x.idx; ty t; nat alts.size
    for alt in alts do
      match alt with
      | .ctor i k => byte 0; ctor i; body k fuel
      | .default k => byte 1; body k fuel
  | .ret a => byte 10; arg a
  | .jmp j ys => byte 11; nat j.idx; args ys
  | .unreachable => failure

private def header (d : Decl) : Write Unit := do
  name d.name; params d.params; ty d.resultType
  if let .extern _ _ _ attr := d then
    match Lean.getExternEntryFor attr `c with
    | some (.standard _ sym) => byte 1; string sym
    | some .opaque | none => byte 0
    | _ => failure
  else byte 0

-- Follow the same name and owning-wrapper precedence as the emitter. Unrelated
-- declarations in a process, their order and ASLR must not perturb the key.
private def collect (root : Decl) (deps : ImportIndex) (signature : FunId → Option Decl) :
    Write Imports := do
  let mut group := #[root]
  let mut published := #[]
  for i in [:maxFunctions] do
    let some d := group[i]? | break
    let .fdecl _ _ _ b info := d | failure
    guard info.sorryDep?.isNone
    header d; nat info.maxVar; nat info.maxJp
    modify fun s => {s with refs := #[]}
    body b 4096
    for f in (← get).refs do
      if group.any (·.name == f) then byte 0; continue
      let mut found := deps[f]?
      if found.isNone then
        if let some base := unwrapped? f then
          if group.any (·.name == base) then byte 1; continue
          found := deps[base]?
      if let some (decl, raw, boxed) := found then
        if raw == 0 && boxed == 0 then
          byte 2; name decl.name
          guard (group.size < maxFunctions)
          group := group.push decl
        else
          guard (raw != 0 && boxed != 0)
          byte 3; header decl
          published := published.push (decl, raw, boxed)
      else if let some decl := signature f then
        byte 4; header decl
      else byte 5
  return published

@[export sinter_meta_inputs]
def indexedInputs (root : Decl) (deps : ImportIndex) (signature : FunId → Option Decl) :
    Option (ByteArray × Imports) := do
  let (published, s) ← (collect root deps signature).run {}
  return (s.buf, published)

def inputs (root : Decl) (deps : Imports) (signature : FunId → Option Decl) :=
  indexedInputs root (index deps) signature

end Sinter.Jit.MetaAbiBridge.Cache
