/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.DeclCache
import Sinter.Cert.CheckNative
import Sinter.Core.FipModal
import Sinter.Object.Sha256
import Sinter.Perceus.DemandUnpack
import Sinter.Runtime.Allocator

/-! SINTMOD1. The independently checksummed interface is a prefix of the
object. The body interns external targets once and stores procedure-local
text, relocation and replay records. No kernel definition bodies are stored.
All offsets within a stencil are relative to its first instruction. -/

set_option autoImplicit false
namespace Sinter.Object
open Sinter.Frontend Sinter.Perceus Sinter.Backend Sinter.Cert Sinter.Ir

namespace ModuleObject

/-- A prefix code, including its law for arbitrary trailing sections. -/
structure Codec (α : Type) where
  put : α → List UInt8
  get : List UInt8 → Option (α × List UInt8)
  law : ∀ a tail, get (put a ++ tail) = some (a,tail)

namespace Codec
variable {α β : Type}

def pair (a : Codec α) (b : Codec β) : Codec (α × β) where
  put x := a.put x.1 ++ b.put x.2
  get bs := do
    let (x,bs) ← a.get bs
    let (y,bs) ← b.get bs
    return ((x,y),bs)
  law := by rintro ⟨x,y⟩ t; simp [List.append_assoc,a.law,b.law]

def via (a : Codec α) (pack : β → α) (unpack : α → β)
    (inv : ∀ b, unpack (pack b) = b) : Codec β where
  put b := a.put (pack b)
  get bs := (a.get bs).map fun (x,t) => (unpack x,t)
  law := by intro b t; simp [a.law,inv]

def byte : Codec UInt8 := ⟨fun b => [b],rdOneByte,fun _ _ => rfl⟩
def word : Codec UInt32 := ⟨u32LeBytes,rdU32Le,rdU32Le_u32LeBytes⟩

-- One byte for small indices. A continuation contains a full low byte.
private def putNat (n : Nat) : List UInt8 :=
  if n < 255 then [n.toUInt8] else 255 :: n.toUInt8 :: putNat (n / 256)
termination_by n
decreasing_by omega

private def getNat : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | x :: t =>
    if x.toNat < 255 then some (x.toNat,t)
    else match t with
      | [] => none
      | y :: ys => (getNat ys).map fun (n,r) => (n * 256 + y.toNat,r)

private theorem natLaw (n : Nat) (t : List UInt8) :
    getNat (putNat n ++ t) = some (n,t) := by
  rw [putNat]
  split
  · have h : n.toUInt8.toNat = n := by simp; omega
    cases t <;> simp only [List.cons_append,List.nil_append,getNat,h,ite_eq_left ‹n < 255›]
  · simp only [List.cons_append,getNat,show ¬ (255 : UInt8).toNat < 255 by decide,
      ↓reduceIte,natLaw (n / 256) t,Option.map_some,Option.some.injEq,Prod.mk.injEq]
    exact ⟨by simp; omega,trivial⟩
termination_by n
decreasing_by omega

def nat : Codec Nat := ⟨putNat,getNat,natLaw⟩

def list (c : Codec α) : Codec (List α) where
  put xs := nat.put xs.length ++ xs.flatMap c.put
  get b := do
    let (n,t) ← nat.get b
    rdItemsN c.get n t
  law := by
    intro xs t
    simp only [List.append_assoc,nat.law,Option.bind_eq_bind,Option.bind_some]
    exact rdItemsN_flatMap c.put c.get c.law xs t

def bytes : Codec ByteArray where
  put b := nat.put b.data.toList.length ++ b.data.toList
  get bs := do
    let (n,t) ← nat.get bs
    let raw := t.take n
    guard (raw.length == n)
    return (⟨raw.toArray⟩, t.drop n)
  law := by
    rintro ⟨⟨xs⟩⟩ t
    simp [List.append_assoc,nat.law,guard]

def string : Codec String where
  put s := bytes.put s.toUTF8
  get bs := do
    let (a,t) ← bytes.get bs
    return (← String.fromUTF8? a,t)
  law := by intro s t; simp [bytes.law,String.fromUTF8?,s.isValidUTF8]

private def segment : Codec (String ⊕ Nat) where
  put
    | .inl s => 0 :: string.put s
    | .inr n => 1 :: nat.put n
  get
    | 0 :: bs => (string.get bs).map fun (s,t) => (.inl s,t)
    | 1 :: bs => (nat.get bs).map fun (n,t) => (.inr n,t)
    | _ => none
  law := by intro x t; cases x <;> simp [string.law,nat.law]

private def path : KName → List (String ⊕ Nat)
  | .anonymous => []
  | .str p s => .inl s :: path p
  | .num p n => .inr n :: path p

private def ofPath : List (String ⊕ Nat) → KName
  | [] => .anonymous
  | .inl s :: t => .str (ofPath t) s
  | .inr n :: t => .num (ofPath t) n

def name : Codec KName :=
  (list segment).via path ofPath (by intro x; induction x <;> simp [path,ofPath, *])

def enum (xs : List α) [DecidableEq α] (complete : ∀ x, x ∈ xs) : Codec α where
  put x := nat.put (xs.idxOf x)
  get bs := do
    let (i,t) ← nat.get bs
    return (← xs[i]?,t)
  law := by
    intro x t
    simp [nat.law,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (complete x))]

private theorem digest_size (b : ByteArray) :
    (Sha256.sha256 b).data.toList.length = 32 := by
  rw [Array.length_toList]
  change (Sha256.sha256 b).size = _
  rw [Sha256.sha256,Sha256.sha256Final_size]

def frame (tag : List UInt8) (c : Codec α) : Codec α where
  put x :=
    let body := c.put x
    tag ++ nat.put body.length ++ (Sha256.sha256 ⟨(tag ++ body).toArray⟩).data.toList ++ body
  get bs := do
    guard (bs.take tag.length == tag)
    let (n,raw) ← nat.get (bs.drop tag.length)
    let b := raw.drop 32
    let payload := b.take n
    guard (payload.length == n && raw.take 32 == (Sha256.sha256 ⟨(tag ++ payload).toArray⟩).data.toList)
    let (x,[]) ← c.get payload | none
    return (x,b.drop n)
  law := by
    intro x t
    have hx := c.law x []
    rw [List.append_nil] at hx
    have size := digest_size ⟨(tag ++ c.put x).toArray⟩
    rw [← size]
    simp [List.append_assoc,nat.law,hx,guard,-List.drop_drop]

end Codec

inductive ISA where
  | x64 | arm64
  deriving DecidableEq, Inhabited

inductive Kind where
  | CallRel32 | TailRel32 | Arm64Bl26 | Arm64B26
  deriving DecidableEq, Inhabited

/-- ABI and optional closed unfolding use the existing DeclCache codec.
The telescope is a single bodyless declaration in the kernel DAG format. -/
structure Export where
  name : KName
  slot : Nat
  telescope : ByteArray
  summary : ByteArray
  mask : ByteArray
  credit : Core.FIPGrade
  demand : List ParamDemand
  deriving Inhabited

structure Interface where
  isa : ISA
  exports : List Export
  deriving Inhabited

/-- Symbolic import. A nonempty unfolding digest also pins inlined code. -/
structure Symbol where
  name : KName
  abiSigHash : ByteArray
  unfoldingHash : ByteArray
  arity : Nat
  deriving Inhabited

/-- Slots below the fixed runtime count are helper IDs. Following slots
index the import table, then the module's private procedure array. -/
structure Relocation where
  offset : Nat
  kind : Kind
  slot : Nat
  deriving Inhabited

structure Procedure where
  text : ByteArray
  reloc : List Relocation
  certificate : ByteArray
  deriving Inhabited

open Codec
private def grade := Codec.enum [Core.FIPGrade.zero,.uniq,.lin,.linExact,.omega,.bot]
  (by intro x; cases x <;> simp)
private def demandCode := Codec.enum [ParamDemand.absent,.usedOnce,.usedMany]
  (by intro x; cases x <;> simp)
private def kind := Codec.enum [Kind.CallRel32,.TailRel32,.Arm64Bl26,.Arm64B26]
  (by intro x; cases x <;> simp)
private def target := Codec.enum [ISA.x64,.arm64] (by intro x; cases x <;> simp)

private def exported : Codec Export :=
  (pair name (pair nat (pair bytes (pair bytes (pair bytes (pair grade (list demandCode))))))).via
    (fun e => (e.name,e.slot,e.telescope,e.summary,e.mask,e.credit,e.demand))
    (fun (n,i,t,s,m,f,d) => ⟨n,i,t,s,m,f,d⟩) (by intro x; rfl)

-- Runtime IDs are ordinals. Bind the full ordered helper ABI before
-- interpreting any ordinal, including the start of the import range.
private def runtimeABI : List UInt8 :=
  let rows := Runtime.processRuntime.toList.map fun f => (f.name,f.arity,f.retTy.code)
  (Sha256.sha256 ⟨((Codec.list (pair string (pair byte byte))).put rows).toArray⟩).data.toList

private def compatible {α : Type} (tag : List UInt8) (c : Codec α) : Codec α where
  put x := tag ++ c.put x
  get bs := do
    guard (bs.take tag.length == tag)
    c.get (bs.drop tag.length)
  law := by intro x t; simp [c.law,guard]

private def header : Codec Interface :=
  frame "SINTMOD1".toUTF8.data.toList <| compatible runtimeABI <|
    (pair target (list exported)).via (fun i => (i.isa,i.exports))
      (fun (t,es) => ⟨t,es⟩) (by intro x; rfl)

private def symbol : Codec Symbol :=
  (pair name (pair bytes (pair bytes nat))).via
    (fun s => (s.name,s.abiSigHash,s.unfoldingHash,s.arity))
    (fun (n,a,h,k) => ⟨n,a,h,k⟩) (by intro x; rfl)

private def relocation : Codec Relocation :=
  (pair nat (pair kind nat)).via (fun r => (r.offset,r.kind,r.slot))
    (fun (o,k,s) => ⟨o,k,s⟩) (by intro x; rfl)

private def proc : Codec Procedure :=
  (pair bytes (pair (list relocation) bytes)).via
    (fun p => (p.text,p.reloc,p.certificate))
    (fun (b,r,c) => ⟨b,r,c⟩) (by intro x; rfl)

def Interface.encode (i : Interface) : ByteArray := ⟨(header.put i).toArray⟩

def readInterface (b : ByteArray) : Option Interface :=
  (header.get b.data.toList).map Prod.fst

/-- The 32-byte checksum gives even the shortest header ample room
to read the variable length field in one small, fixed read. -/
def interfaceSize (pre : ByteArray) : Option Nat := do
  guard (pre.extract 0 8 == "SINTMOD1".toUTF8)
  let (n,rest) ← Codec.nat.get (pre.data.toList.drop 8)
  return pre.size - rest.length + 32 + n

theorem readInterface_encode (i : Interface) : readInterface i.encode = some i := by
  simpa [readInterface,Interface.encode] using congrArg (Option.map Prod.fst) (header.law i [])

end ModuleObject
open ModuleObject

structure ModuleObject where
  interface : Interface
  imports : List Symbol
  procedures : List Procedure
  deriving Inhabited

namespace ModuleObject

private def body (i : Interface) : Codec (List Symbol × List Procedure) :=
  -- Include the interface digest in the body domain to prevent swapping
  -- independently valid headers and text between files.
  Codec.frame (Sha256.sha256 i.encode).data.toList (Codec.pair (Codec.list symbol) (Codec.list proc))

end ModuleObject

def encodeModuleObject (o : ModuleObject) : ByteArray :=
  ⟨(header.put o.interface ++ (body o.interface).put (o.imports,o.procedures)).toArray⟩

def decodeModuleObject (b : ByteArray) : Option ModuleObject := do
  let (i,t) ← header.get b.data.toList
  let ((imports,ps),[]) ← (body i).get t | none
  return ⟨i,imports,ps⟩

namespace ModuleObject

-- Closed units can have tens of megabytes of evidence. Retain the
-- SINTMOD1 byte layout but materialize only one record as a list.
private def compact {α : Type} (c : Codec α) (x : α) : ByteArray := ⟨(c.put x).toArray⟩

def encodeClosed (i : Interface) (ps : List Procedure) : ByteArray := Id.run do
  let hdr := i.encode
  let tag := Sha256.sha256 hdr
  let mut payload := (compact Codec.nat 0) ++ compact Codec.nat ps.length
  for p in ps do
    payload := payload ++ compact Codec.nat p.text.size ++ p.text
    payload := payload ++ compact (Codec.list relocation) p.reloc
    payload := payload ++ compact Codec.nat p.certificate.size ++ p.certificate
  return hdr ++ tag ++ compact Codec.nat payload.size ++ Sha256.sha256 (tag ++ payload) ++ payload

private def field {α : Type} (bs : ByteArray) (off : Nat) (c : Codec α) (maxBytes := 17) :
    Option (α × Nat) := do
  let bytes := bs.extract off (off + maxBytes)
  let (x,t) ← c.get bytes.data.toList
  return (x,off + bytes.size - t.length)

private def blobAt (bs : ByteArray) (off : Nat) : Option (ByteArray × Nat) := do
  let (n,lo) ← field bs off Codec.nat
  guard (lo + n ≤ bs.size)
  return (bs.extract lo (lo+n),lo+n)

private def procedureAt (bs : ByteArray) (off : Nat) : Option (Procedure × Nat) := do
  let (text,next) ← blobAt bs off
  let (count,start) ← field bs next Codec.nat
  guard (count ≤ text.size / 4)
  let mut offset := start
  let mut relocs := #[]
  for _ in [:count] do
    let (r,hi) ← field bs offset relocation 35
    relocs := relocs.push r
    offset := hi
  let (evidence,stop) ← blobAt bs offset
  return (⟨text,relocs.toList,evidence⟩,stop)

-- Untrusted sizes and offsets need at most eight bytes of magnitude,
-- each with its continuation marker, and a terminator. A relocation has
-- two such fields and a one-byte kind.
def decodeForLink (bs : ByteArray) : Option ModuleObject := do
  let n ← interfaceSize (bs.extract 0 24)
  guard (n + 65 ≤ bs.size)
  let (size,start) ← field bs (n+32) Codec.nat
  guard (start + 32 + size == bs.size)
  let (imports,pos) ← field bs (start+32) Codec.nat
  if imports != 0 then return ← decodeModuleObject bs
  let hdr := bs.extract 0 n
  let i ← readInterface hdr
  guard (i.encode == hdr)
  let tag := Sha256.sha256 hdr
  guard (bs.extract n (n+32) == tag)
  guard (bs.extract start (start+32) == Sha256.sha256 (tag ++ bs.extract (start+32) bs.size))
  let (count,first) ← field bs pos Codec.nat
  guard (count + Runtime.processRuntime.size ≤ 65535)
  let mut offset := first
  let mut ps := #[]
  for _ in [:count] do
    let (p,hi) ← procedureAt bs offset
    ps := ps.push p
    offset := hi
  guard (offset == bs.size)
  return ⟨i,[],ps.toList⟩

end ModuleObject

theorem decodeModuleObject_encode (o : ModuleObject) :
    decodeModuleObject (encodeModuleObject o) = some o := by
  have h := (body o.interface).law (o.imports,o.procedures) []
  simp only [List.append_nil] at h
  simp [decodeModuleObject,encodeModuleObject,header.law,h]

theorem readInterface_object (o : ModuleObject) :
    readInterface (encodeModuleObject o) = some o.interface := by
  simp [readInterface,encodeModuleObject,header.law]

end Sinter.Object

namespace Sinter.Object.ModuleObject
open Sinter.Frontend Sinter.Perceus Sinter.Backend Sinter.Cert Sinter.Ir

/-- Decoded telescope, ownership, SlotRep layout and optional ANF template. -/
structure ExportView where
  row : Export
  ty : KExpr
  decl : DeclCache.Summary
  abi : ByteArray

def readExport (r : Export) : Option ExportView := do
  let env ← (decodeKEnvBin r.telescope).toOption
  let [.opaqueDecl n [] ty none] := env.decls | none
  let s ← DeclCache.Summary.decode r.summary
  let arity := s.params.length
  guard (n == r.name && env.csimpRules.isEmpty && arity < 256 && r.mask.data.all (· ≤ 1) &&
    (r.mask.data.toList.count 0) == arity && r.demand.length == arity &&
    s.layout.returns.isNone && s.bytes == r.summary &&
    s.unfolding.all (fun e => Inline.size e < 64 && (Inline.edges e).isEmpty))
  -- Rebind by position. Caller and callee need not have shared a
  -- fresh-variable counter, nor agree on private locals or unfolding.
  let abi : DeclCache.Summary := {
    params := s.params.zipIdx.map fun ((_,m),i) => (i,m)
    layout := {result := s.layout.result
               slots := s.params.zipIdx.map fun ((x,_),i) => (i,s.layout.rep x,false)}
    unfolding := none }
  let key := (Codec.pair Codec.bytes (Codec.pair Codec.bytes Codec.bytes)).put
    (r.telescope,r.mask,abi.bytes)
  return ⟨r,ty,s,Sha256.sha256 ⟨key.toArray⟩⟩

def ExportView.worker (h : ExportView) (slot : Nat) : CompiledFnEntry :=
  {constName := h.row.name, anfIdx := slot, compArity := h.decl.params.length
   eraseMask := h.row.mask.data.toList.map (· == 1), declTy := h.ty}

def ExportView.stub (h : ExportView) : AnfFunDecl :=
  {h.decl.stub with name := h.row.name.toString}

def ExportView.symbol (h : ExportView) (pin : Bool) : Symbol :=
  ⟨h.row.name,h.abi,if pin then Sha256.sha256 h.row.summary else .empty,h.decl.params.length⟩

def buildExport (n : KName) (slot : Nat) (entry : CompiledFnEntry)
    (d : AnfFunDecl) : Export :=
  let ty := encodeKEnvBin {decls := [.opaqueDecl n [] entry.declTy none]}
  let mask := ByteArray.mk (entry.eraseMask.map Bool.toUInt8).toArray
  let use := Demand.uses (fun _ => []) d.body
  let demand := d.params.map fun (x,_) => use x
  let credit : Core.FIPGrade := if (Core.analyzeFip d).isFip then .zero else .omega
  ⟨n,slot,ty,(DeclCache.summarize d).bytes,mask,credit,demand⟩

/-- The native evidence is deliberately independent of the allocator.
Loading a procedure only reconstructs its slots, locations and branch choices. -/
structure Evidence where
  fn : SinterFunc
  plan : AllocPlan
  blocks : Array Nat
  flags : Array (Bool × Bool)
  points : List Nat
  deriving Inhabited

namespace Evidence
open Codec

private def blockCode := pair nat (pair nat (pair nat (pair byte nat)))
private def obsCode := pair word (pair nat (pair word (list nat)))
private def blocksCode := pair (list blockCode) bytes
private def functionCode := pair byte (pair byte (pair bytes (pair bytes (pair bytes blocksCode))))
private def allocCode := pair byte (pair byte (pair nat (pair nat (pair (list nat) (list obsCode)))))
private def planCode := pair allocCode (pair (list nat) (pair (list byte) (list nat)))
private def evidenceCode := pair string (pair functionCode planCode)

private def location : RegLoc → Nat
  | .erased => 0
  | .physGpr i => i.toNat * 4 + 1
  | .physSimd i => i.toNat * 4 + 2
  | .spill i => i.toNat * 4 + 3
  | .spill128 i => i.toNat * 4 + 4

private def readLocation (n : Nat) : Option RegLoc := do
  if n == 0 then return .erased
  let i := (n - 1) / 4
  guard (i < 65536)
  match (n - 1) % 4 with
  | 0 => guard (i < 256); return .physGpr i.toUInt8
  | 1 => guard (i < 256); return .physSimd i.toUInt8
  | 2 => return .spill i.toUInt16
  | _ => return .spill128 i.toUInt16

def encode (e : Evidence) : ByteArray :=
  let f := e.fn
  let p := e.plan
  let blocks := f.blocks.toList.map fun b =>
    (b.startOp.toNat,b.endOp.toNat,b.paramsOff.toNat,b.paramsCnt,b.tokParam.toNat)
  let ext := (f.opExt.foldl CodeBuf.pushU64LE (CodeBuf.empty 0)).bytes
  let ir := (f.arity,f.retTy.code,f.opsSlab,ext,f.argsSlab,blocks,ByteArray.mk (f.regTypes.map ValTy.code))
  let live := p.liveAtObs.map fun (i,b,o,l) => (i,b.toNat,o,l.map (·.1.toNat))
  let alloc := (p.numPhysUsed,p.numSimdUsed,p.numSpills.toNat,p.numSpill128.toNat,
    p.locs.toList.map location,live)
  let flags := e.flags.toList.map fun (a,b) => a.toUInt8 + b.toUInt8 * 2
  let data := evidenceCode.put (f.name,ir,alloc,e.blocks.toList,flags,e.points)
  ⟨(data ++ (Codec.list nat).put f.nativeOrder.toList).toArray⟩

def decode (bs : ByteArray) : Option Evidence := do
  -- Read the contiguous instruction, extension and argument slabs directly.
  -- Only the smaller structured suffix needs a byte list for its codecs.
  let (raw,i) ← blobAt bs 0
  let name ← String.fromUTF8? raw
  let ((arity,ret),i) ← field bs i (pair byte byte) 2
  let (ops,i) ← blobAt bs i
  let (ext,i) ← blobAt bs i
  let (args,i) ← blobAt bs i
  let ((blocks,types),tail) ← blocksCode.get (bs.extract i bs.size).data.toList
  let ((alloc,pcs,flags,points),tail) ← planCode.get tail
  let (order,[]) ← (Codec.list nat).get tail | none
  let (g,s,lo,hi,locs,live) := alloc
  let nativeOrder := order.toArray
  guard ((order.isEmpty && blocks.length ≤ 1) ||
    (Opt.CodeLayout.checked blocks.length nativeOrder).ids == nativeOrder)
  guard (ops.size % 16 == 0 && ops.size / 16 < 2^32 && ext.size % 8 == 0 &&
    types.size < 65536 && lo < 65536 && hi < 65536 && locs.length == types.size &&
    flags.all (· < 4) && points.length == live.length)
  let blocks ← blocks.mapM fun (a,b,c,d,t) => do
    guard (a < b && b ≤ ops.size / 16 && c < 65536 && t < 65536)
    return SinterBlock.mk a.toUInt32 b.toUInt32 c.toUInt16 d t.toUInt16
  let f : SinterFunc := {
    name, nativeOrder, numRegs := types.size.toUInt16, arity, retTy := ← ValTy.ofCode? ret
    numOps := (ops.size / 16).toUInt32, opsSlab := ops
    opExt := (Array.range (ext.size / 8)).map fun i => Slab.baReadU64LE ext (8*i)
    argsSlab := args, blocks := blocks.toArray, regTypes := ← types.data.mapM ValTy.ofCode? }
  let locs ← locs.toArray.mapM readLocation
  let live ← live.mapM fun (i,b,o,l) => do
    guard (b < 65536)
    let regs ← l.mapM fun r => do return (r.toUInt16,← locs[r]?)
    return (i,b.toUInt16,o,regs)
  return ⟨f,⟨g,s,lo.toUInt16,hi.toUInt16,locs,live⟩,pcs.toArray,
    (flags.toArray.map fun b => (b &&& 1 == 1,b &&& 2 == 2)),points⟩

end Evidence

def Relocation.fixup (r : Relocation) : Fixup :=
  ⟨r.offset,.func r.slot,match r.kind with
    | .CallRel32 | .TailRel32 => .rel32
    | .Arm64Bl26 => .imm26 (Arm64.encBl 0)
    | .Arm64B26 => .imm26 (Arm64.encB 0)⟩

def relocationOf (text : ByteArray) (f : Fixup) : Option Relocation := do
  let .func slot := f.target | none
  guard (f.offset + 4 ≤ text.size)
  let kind ← match f.kind with
    | .rel32 => do
      guard (f.offset > 0)
      match text[f.offset-1]? with
      | some 0xe8 => pure Kind.CallRel32
      | some 0xe9 => pure Kind.TailRel32
      | _ => none
    | .imm26 w => do
      guard (f.offset % 4 == 0)
      if w == Arm64.encBl 0 then pure Kind.Arm64Bl26
      else if w == Arm64.encB 0 then pure Kind.Arm64B26 else none
    | _ => none
  return ⟨f.offset,kind,slot⟩

def Procedure.validRelocs (p : Procedure) (isa : ISA) (count : Nat) : Bool := Id.run do
  let mut stop := 0
  for r in p.reloc do
    if r.slot ≥ count || r.offset < stop || r.offset + 4 > p.text.size then return false
    if CodeBuf.readU32LE p.text r.offset != 0 then return false
    match isa,r.kind with
    | .x64,.CallRel32 | .x64,.TailRel32 =>
      if r.offset ≤ stop || p.text[r.offset-1]? !=
          some (if r.kind == .CallRel32 then 0xe8 else 0xe9) then return false
    | .arm64,.Arm64Bl26 | .arm64,.Arm64B26 =>
      if r.offset % 4 != 0 then return false
    | _,_ => return false
    stop := r.offset + 4
  return !p.text.isEmpty

def checkFuncWfFast (fs : Array SinterFunc) (f : SinterFunc) := WfFast.checkArray fs f

-- The ordinary ABI uses the supplied address vector for all calls.
-- Only the function being replayed needs a witness or instruction stream.
def checkNativeFuncX64 (e : Evidence) (pc : Nat) (targets : Array Nat) (text : ByteArray) : Bool :=
  let w : X64.X64FuncWitness := ⟨e.plan,pc,e.blocks.map (pc + ·),e.flags⟩
  checkAllocNonAliasing e.fn e.plan 10 12 &&
    (stepX64Cached targets (fun _ => replayData) false ⟨#[e.fn],0,.empty⟩ ⟨#[w],#[]⟩ {cursor := pc} 0).any
      (fun l => l.cursor == pc + text.size && l.text == text)

def checkNativeFuncArm64 (e : Evidence) (pc : Nat) (targets : Array Nat) (text : ByteArray) : Bool :=
  let w : Arm64.Arm64FuncWitness := ⟨e.plan,pc,e.blocks.map (pc + ·)⟩
  checkAllocNonAliasing e.fn e.plan 16 16 && text.size % 4 == 0 &&
    (stepArm64Cached targets (fun _ => replayData) false ⟨#[e.fn],0,.empty⟩ ⟨#[w],#[]⟩ {cursor := pc} 0).any
      (fun l => l.cursor == pc + text.size && l.text == text)

def nativeCheck : ISA → Evidence → Nat → Array Nat → ByteArray → Bool
  | .x64 => checkNativeFuncX64
  | .arm64 => checkNativeFuncArm64

/-- Replay at distinct synthetic addresses before publishing. The linker
also replays against the final addresses, including every displacement. -/
def preflight (isa : ISA) (fs : Array SinterFunc) (p : Procedure) (e : Evidence) : Bool :=
  checkFuncWfFast fs e.fn && p.validRelocs isa fs.size &&
    let targets := (Array.range fs.size).map fun i => (i+1)*4
    let buf : CodeBuf := ⟨p.text,(p.reloc.map Relocation.fixup).toArray,#[]⟩
    (buf.resolve targets #[]).any fun out => nativeCheck isa e 0 targets out.bytes

def checkProcedure (isa : ISA) (fs : Array SinterFunc) (p : Procedure) : Bool :=
  (Evidence.decode p.certificate).any (preflight isa fs p)

theorem checkProcedure_sound {isa fs p} (h : checkProcedure isa fs p = true) :
    ∃ e out, Evidence.decode p.certificate = some e ∧ checkFuncWf fs e.fn = true ∧
      p.validRelocs isa fs.size = true ∧
      let targets := (Array.range fs.size).map fun i => (i+1)*4
      CodeBuf.resolve ⟨p.text,(p.reloc.map Relocation.fixup).toArray,#[]⟩ targets #[] = some out ∧
      nativeCheck isa e 0 targets out.bytes = true := by
  simp only [checkProcedure,Option.any_eq_true,preflight,checkFuncWfFast,
    WfFast.checkArray_eq,Bool.and_eq_true] at h
  obtain ⟨e,dec,⟨wf,fix⟩,out,placed,checked⟩ := h
  exact ⟨e,out,dec,wf,fix,placed,checked⟩

private def emit (isa : ISA) (m : SinterModule) (fn : SinterFunc) : Option Procedure := do
  let d ← (replayData fn).native
  let (b,e) ← match isa with
    | .x64 => do
      let t ← X64.declTemplate false m fn d
      guard (t.target == 0)
      pure (t.buf,Evidence.mk fn t.witness.alloc t.blocks t.witness.shortFlags
        (t.buf.obs.toList.map (·.nativeOff.toNat)))
    | .arm64 => do
      let t ← Arm64.declTemplate false m fn d
      guard (t.target == 0)
      pure (t.buf,Evidence.mk fn t.witness.alloc t.blocks #[]
        (t.buf.obs.toList.map (·.nativeOff.toNat)))
  return ⟨b.bytes,← b.fixups.toList.mapM (relocationOf b.bytes),e.encode⟩

def compileProcedure (isa : ISA) (m : SinterModule) (fn : SinterFunc) : Option Procedure :=
  (emit isa m fn).filter fun p =>
    (Evidence.decode p.certificate).any fun e =>
      Opt.Dce.exactFuncEq fn e.fn && preflight isa m.funcs p e

theorem compileProcedure_verified {isa m fn p} (h : compileProcedure isa m fn = some p) :
    checkProcedure isa m.funcs p = true ∧ checkFuncWf m.funcs fn = true ∧
    ∃ e, Evidence.decode p.certificate = some e ∧ e.fn = fn := by
  have ok := (Option.filter_eq_some_iff.mp h).2
  simp only [Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨e,dec,eq,replay⟩ := ok
  have same := Opt.Dce.exactFuncEq_eq eq
  refine ⟨Option.any_eq_true _ _ |>.mpr ⟨e,dec,replay⟩,?_,e,dec,same.symm⟩
  simp only [preflight,Bool.and_eq_true,checkFuncWfFast,WfFast.checkArray_eq] at replay
  rw [same]
  exact replay.1.1

theorem verified_after_decode {original loaded : ModuleObject} {fs : Array SinterFunc}
    (checked : ∀ p ∈ original.procedures, checkProcedure original.interface.isa fs p = true)
    (decoded : decodeModuleObject (encodeModuleObject original) = some loaded) :
    ∀ p ∈ loaded.procedures, checkProcedure loaded.interface.isa fs p = true := by
  rw [decodeModuleObject_encode,Option.some.injEq] at decoded
  exact decoded ▸ checked

end Sinter.Object.ModuleObject
