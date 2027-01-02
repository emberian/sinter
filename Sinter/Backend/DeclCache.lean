/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.RuntimeCache
import Sinter.Backend.EmitX64
import Sinter.Frontend.Modular
import Sinter.Frontend.ResidentMiddle
import Sinter.Frontend.OleanGraph

/-! Relocatable procedure cache. Select a closed import plan before erasure.
    Validate the instantiated signature again before relocation. Neither a pathname nor a digest authorizes code.
    The exact local signature is compared on lookup and native replay sees
    the complete newly linked module. Fast jobs never load disk code. -/
set_option autoImplicit false
namespace Sinter.Backend.DeclCache
open Sinter.Ir Sinter.Perceus Sinter.Frontend Sinter.Frontend.OleanPlugin

private def version := "SINTCMX3"

structure DeclUnitSummary where
  params : List (AnfVar × BorrowMode)
  layout : FieldLayout
  unfolding : Option AnfExp

abbrev Summary := DeclUnitSummary

def summarize (d : AnfFunDecl) : Summary :=
  let body := match d.body with
    | .ret .. | .letVal _ (.prim ..) (.ret _) _ | .letVal _ (.projField ..) (.ret _) _ => some d.body
    | _ => none
  ⟨d.params,d.signature,body⟩

private def word (b : CodeBuf) (n : Nat) := b.pushU32LE n.toUInt32
private def blob (b : CodeBuf) (bs : ByteArray) := (word b bs.size).put bs

-- Partition both lookup routes and exact signatures by template revision.
-- Physical layout and the associated observation order are part of the ABI.
private def compilerTag (arm : Bool) :=
  if arm then "sinter-4.37.1-abi18" else "sinter-4.37.1-abi17"

private def putKey (b : CodeBuf) (id : DeclConeHash) :=
  (b.pushU64LE id.1).pushU64LE id.2

private def primOps : Array AnfPrimOp := #[
  .add,.sub,.sub64,.mul,.div,.mod,.bitAnd,.bitOr,.bitXor,.shl,.lshr,.eq,.lt,.le,
  .mask8,.mask16,.mask32,.fp .add,.fp .sub,.fp .mul,.fp .div,.fp .sqrt,.fp .neg,
  .fp .eq,.fp .lt,.fp .le,.fp .fromUInt]

private def atom (b : CodeBuf) : AnfAtom → CodeBuf
  | .scalar v => (b.push8 1).pushU64LE v
  | .var i => word (b.push8 0) i

private def putRep (b : CodeBuf) : SlotRep → CodeBuf
  | .tagged63 => b.push8 0
  | .rawWord n => word (b.push8 1) n.toNat
  | .f64 => b.push8 2
  | .v128 => b.push8 3
  | .scannedPtr n => b.push2 4 n
  | .localScratchPtr => b.push8 5

private def putResult (buf : CodeBuf) (l : FieldLayout) : CodeBuf := Id.run do
  let mut b := putRep buf l.result
  let some r := l.returns | return b.push8 0
  b := word (b.push2 1 r.tagged.toUInt8) r.words
  b := match r.boxedEntry with
    | some i => word (b.push8 1) i
    | none => b.push8 0
  b := word b r.arms.length
  for arm in r.arms do
    b := word (word b arm.tag.toNat) arm.fields.length
    for rep in arm.fields do b := putRep b rep
  return b

/-- Compact interface in original ANF binder coordinates. The supported
    unfoldings are closed over parameters, with no module-local call IDs. -/
def Summary.bytes (s : Summary) : ByteArray := Id.run do
  let l := s.layout
  let mut b := word (CodeBuf.empty 64) s.params.length
  for (v,m) in s.params do b := (word b v).push8 (m == .owned).toUInt8
  b := word (putResult (b.push8 0xf3) l) l.slots.length
  for (v,r,read) in l.slots do b := (putRep (word b v) r).push8 read.toUInt8
  match s.unfolding with
  | some (.ret x) => b := atom (b.push8 1) x
  | some (.letVal v (.projField a i) (.ret x) rep) =>
    b := putRep (atom (word (word (word (b.push8 2) v) a) i) x) rep
  | some (.letVal v (.prim op a c) (.ret x) rep) =>
    b := putRep (atom (atom (atom ((word (b.push8 3) v).push8 (primOps.idxOf op).toUInt8) a) c) x) rep
  | _ => b := b.push8 0
  return b.bytes

/-- Binders are local to the original lowering. Compare the exported
    interface by argument position, so unrelated new binders cannot
    invalidate machine code with the same exact SSA signature. -/
private def Summary.abi (s : Summary) : ByteArray := Id.run do
  -- The optional boxing adapter has already been lowered to a call.
  -- Its presence is ABI data, its table position belongs to this image.
  let returns := s.layout.returns.map fun r => {r with boxedEntry := r.boxedEntry.map fun _ => 0}
  let mut b := word (putResult (CodeBuf.empty 32) {s.layout with returns}) s.params.length
  for (v,mode) in s.params do
    b := putRep (b.push8 (mode == .owned).toUInt8) (s.layout.rep v)
  return b.bytes

-- Distinguish string components containing dots from nested names and
-- numeric components. Only a resolved declaration may authorize a row.
private def putName (b : CodeBuf) : KName → CodeBuf
  | .anonymous => b.push8 0
  | .num p n => blob ((putName b p).push8 1) (toString n).toUTF8
  | .str p s => blob ((putName b p).push8 2) s.toUTF8

private def immutable (units : LibraryUnits) (o : WorkerOrigin) :=
  units.names.contains o.decl

/-- The same encoding identifies a procedure and each symbolic callee.
Unattributed helpers can be callees but never enter the native bank. -/
private def workerRef (d : AnfFunDecl) (residual := false) : ByteArray := Id.run do
  let some o := d.origin | return (ByteArray.empty.push 0) ++ d.name.toUTF8
  let mut b := putName ((CodeBuf.empty 64).push8 (if residual then 2 else 1)) o.decl
  b := word b o.path.length
  for (kind,index) in o.path do b := word (blob b kind.toUTF8) index
  return if residual then b.bytes else (b.pushU64LE o.specialization).bytes

/-- Ordinary units abstract just call ordinals. Native residuals may
    also bind the image-specific slot of a packed PAP header. The arity,
    capture count, register and exact store remain in the signature. -/
private structure UnitKey where
  signature : ByteArray
  callees : Array Nat
  digest : UInt64 × UInt64
  summary : Summary
  headers : Array (UInt16 × UInt64) := #[]

-- LowerM.packPapMeta places the function number in bits 1 through 16.
-- Only consider a direct word-store pair. The final value always comes
-- from this image's SSA, even for an ordinary data store of this shape.
private def headerStore (r : UInt16) (v : UInt64) (next : Option SinterSlot) : Bool :=
  let arity := (v >>> 17) &&& 0xffff
  v &&& 1 == 1 && arity ≤ 255 && v >>> 33 < arity && match next with
    | some (.sliceStore .w64 _ 0 _ x _ 8) => x == r
    | _ => false

private def unitKey (m : SinterModule) (f : SinterFunc) (s : Summary) (slots : List SinterSlot)
    (heap arm : Bool) (imports : Option (Nat × Array AnfFunDecl) := none)
    (origin : Option ByteArray := none) (residual := false) : Option UnitKey := do
  let mut b := blob (CodeBuf.empty |>.put (compilerTag arm).toUTF8 |>.push8 heap.toUInt8 |>.push8 arm.toUInt8)
    (origin.getD f.name.toUTF8)
  b := ((b.push8 f.arity).push8 f.retTy.code).pushU16LE f.numRegs
  let abi := s.abi
  b := b.put abi
  b := word b f.regTypes.size
  for t in f.regTypes do b := b.push8 t.code
  b := word b f.nativeOrder.size
  for label in f.nativeOrder do b := word b label
  b := word b f.blocks.size
  for t in f.blocks do
    b := ((((b.pushU32LE t.startOp).pushU32LE t.endOp).pushU16LE t.paramsOff).push8 t.paramsCnt).pushU16LE t.tokParam
  b := word (blob b f.argsSlab) f.opExt.size
  for x in f.opExt do b := b.pushU64LE x
  let mut calls := #[]
  let mut headers := #[]
  let stream := if residual then slots.toArray else #[]
  let mut ops : CodeBuf := {bytes := f.opsSlab}
  for sl in slots, pc in [:slots.length] do
    match sl with
    | .const64 .i64 r v =>
      if residual && headerStore r v stream[pc+1]? then
        headers := headers.push (r,v)
        ops := ops.patchU32LE (16*pc+8) (v.toUInt32 &&& 0xfffe0001)
    | .call _ _ _ id .. | .tailCall id .. =>
      let target ← m.funcs[id.toNat]?
      let i := calls.idxOf id.toNat
      if i == calls.size then
        calls := calls.push id.toNat
        let callee ← match imports with
          | some (rt,ds) => do
            if id.toNat < rt then pure none
            else if rt + ds.size ≤ id.toNat then
              -- Lowering appends the release thunk and the dynamic PAP
              -- dispatchers after all ANF rows. They have fixed entry ABIs
              -- but image-specific implementations. Keep the entry name,
              -- arity and result type and rebind every call at link time.
              guard (target.retTy == .i64 && match target.name with
                | "__sinter_release" => target.arity == 1
                | "__sinter_apply_1" => target.arity == 2
                | "__sinter_apply_2" => target.arity == 3
                | "__sinter_apply_3" => target.arity == 4
                | _ => false)
              pure none
            else
              let d ← ds[id.toNat-rt]?
              guard (d.name == target.name && d.params.length == target.arity.toNat)
              pure (some d)
          | none => pure none
        -- A residual specialization is parameterized by symbolic
        -- callee slots. Check the entire ABI of each imported slot,
        -- including all target properties used by instruction selection.
        let name := (callee.map fun d => if residual then ByteArray.empty else workerRef d).getD target.name.toUTF8
        b := ((blob b name).push8 target.arity).push8 (isRetain m id).toUInt8
        b := b.push8 (Opt.CodeLayout.slowHelper target.name).toUInt8
        if imports.isSome then
          b := b.push8 target.retTy.code
          b := match callee with
            | none => b.push8 0
            | some d => blob (b.push8 1) (summarize d).abi
      let x := (Opt.RuntimeSlice.rename (fun _ => i.toUInt16) sl).encodeSlot.1
      guard (16 * pc + 8 ≤ f.opsSlab.size)
      ops := (ops.patchU32LE (16*pc) x.toUInt32).patchU32LE (16*pc+4) (x >>> 32).toUInt32
    | _ => pure ()
  if residual then
    b := word b headers.size
    for (r,_) in headers do b := b.pushU16LE r
  let sig := (blob b ops.bytes).bytes
  return ⟨sig,calls,(hash sig,hash (abi ++ sig)),s,headers⟩

/-- Hash the ordered reachable graph, giving recursive back-edges a
    traversal-local index. A call into a mutable unit disqualifies the
    whole caller, even if this happened through a recursive component. -/
private def coneHash (keys : Array (Option UnitKey)) (rt root : Nat) : Option (UInt64 × UInt64) := do
  let mut ids : Std.HashMap Nat Nat := {}
  let mut todo := #[root]
  ids := ids.insert root 0
  let mut a : UInt64 := 0x4d45524b4c45
  let mut b : UInt64 := 0xd1b54a32d192ed03
  for i in [:keys.size] do
    if i ≥ todo.size then break
    let some k ← keys[todo[i]!]? | none
    a := mixHash a k.digest.1
    b := mixHash b k.digest.2
    for callee in k.callees do
      if callee < rt then continue
      let j := callee-rt
      unless ids.contains j do
        ids := ids.insert j todo.size
        todo := todo.push j
      a := mixHash a (ids.getD j 0).toUInt64
      b := mixHash (ids.getD j 0).toUInt64 b
  return (a,b)

private abbrev Stencil := RuntimeTemplate (AllocPlan × Array (Bool × Bool))

private structure Entry where
  signature : ByteArray
  summary : Summary
  stencil : Stencil
  fromDisk : Bool

/-- A compiled component exposes its interface plus symbolic links. CPR
workers have their own slots. The public stub preserves the boxed result
and the worker ABI is carried separately by its own FieldLayout. -/
structure UnitInterfaceRel (d : AnfFunDecl) (s : DeclUnitSummary)
    (code : CodeBuf) (deps : Array DeclConeHash) : Prop where
  params : s.params = d.params
  layout : s.layout = d.signature
  unfolding : s.unfolding = (summarize d).unfolding
  linked : ∀ fix ∈ code.fixups, ∃ i, fix.target = .func i ∧ i < deps.size

def DeclUnitSummary.stub (s : DeclUnitSummary) : AnfFunDecl :=
  {name := "", params := s.params, signature := s.layout, body := .ret (.scalar 0)}

theorem UnitInterfaceRel.callABI {d s code deps} (h : UnitInterfaceRel d s code deps) :
    LowerM.CallABI.ofDecl s.stub = LowerM.CallABI.ofDecl d := by
  simp [LowerM.CallABI.ofDecl,DeclUnitSummary.stub,AnfFunDecl.paramReps,h.params,h.layout]

def symbolicLinks (code : CodeBuf) (count : Nat) : Bool :=
  code.fixups.all fun f => match f.target with
    | .func i => i < count
    | .block .. => false

/-- A successful symbolic link check supplies the relocation part of the
interface. The other fields come from the compiler's own ANF declaration. -/
theorem summarize_rel (d : AnfFunDecl) {code : CodeBuf} {deps : Array DeclConeHash}
    (h : symbolicLinks code deps.size) :
    UnitInterfaceRel d (summarize d) code deps := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro f mem
  obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp mem
  have ok := Array.all_eq_true.mp h j hj
  cases e : code.fixups[j].target <;> simp [e] at ok ⊢
  exact ok

private structure Resident where
  witness : ClosedCone
  plan : Dictionary.UnitPlan

/-- Ephemeral proposals for unchanged project siblings. No project code is
published to the library directory. Check the exact function and every
callee fact consulted by the native emitter. -/
private structure LocalPiece where
  input : SinterFunc
  arm : Bool
  heap : Bool
  callFacts : List (UInt16 × Bool × Bool)
  stencil : Stencil

/-- Read-only toolchain rows. The outer index is just a routing hint.
A hit still needs the full normalized declaration, positional ABI,
callee metadata and final native replay. -/
private structure StdlibBank where
  compiler : UInt64
  writing : Bool
  native : Bool := false
  image : Option (Task (Except IO.Error UInt64)) := none
  rows : Std.HashMap (UInt64 × UInt64) ByteArray := {}
  names : Std.HashSet UInt64 := {}

private def read64 (b : ByteArray) (pos : Nat) : UInt64 :=
  (CodeBuf.readU32LE b pos).toUInt64 ||| ((CodeBuf.readU32LE b (pos+4)).toUInt64 <<< 32)

private def readBank (b : ByteArray) : Option StdlibBank := do
  let native := b.extract 0 8 == "SINTX643".toUTF8
  guard (b.size ≥ 24 && (native || b.extract 0 8 == "SINTLIB1".toUTF8))
  let stop := b.size - 8
  guard (hash (b.extract 0 stop) == read64 b stop)
  let mut pos := 16
  let mut bank : StdlibBank := {compiler := read64 b 8, writing := false, native}
  for _ in [:stop / 20] do
    if pos == stop then break
    guard (pos+20 ≤ stop)
    let name := read64 b pos
    let key := read64 b (pos+8)
    let endPos := pos + 20 + (CodeBuf.readU32LE b (pos+16)).toNat
    guard (endPos ≤ stop)
    bank := {bank with rows := bank.rows.insert (name,key) (b.extract (pos+20) endPos),
                       names := bank.names.insert name}
    pos := endPos
  guard (pos == stop && !bank.rows.isEmpty)
  return bank

structure Store where
  private bank : Option StdlibBank := none
  direct : Sinter.Core.ModularSpec.DirectBank := {}
  routes : Std.HashMap String Sinter.Core.ModularSpec.Address := {}
  middle : Sinter.Frontend.ResidentMiddle.Store := {}
  private plans : Std.HashMap DeclConeHash Resident := {}
  private localPieces : Std.HashMap UInt64 LocalPiece := {}
  private entries : Std.HashMap (UInt64 × UInt64) Entry := {}

/-- The compiler executable itself partitions toolchain builds. A bad
header or incomplete file leaves the ordinary compiler available. -/
def openStdlib (path : String) (write profile : Bool) : IO (Option (IO.Ref Store)) := do
  let start ← IO.monoNanosNow
  let file := System.FilePath.mk path
  let archive := file.withFileName "sinter-stdlib.x64.stencils"
  let useArchive := !write && file.fileName == some "sinter-stdlib.cache" &&
    (← archive.pathExists)
  if !write && !useArchive && !(← file.pathExists) then return none
  let bank ← if write then do
      let compiler := hash (← IO.FS.readBinFile (← IO.appPath))
      pure (some ({compiler, writing := true, native := path.endsWith ".x64.stencils"} : StdlibBank))
    else
      try
        let some b := readBank (← IO.FS.readBinFile (if useArchive then archive else file))
          | pure none
        if useArchive && !b.native then pure none
        else if b.native then
          -- Hash the compiler alongside erasure. Join before using any
          -- displacement, witness or byte from the installation.
          let t ← IO.asTask (do return hash (← IO.FS.readBinFile (← IO.appPath)))
          pure (some {b with image := some t})
        else pure (some b)
      catch _ => pure none
  if profile then
    IO.eprintln s!"STDLIB loaded={(bank.map (·.rows.size)).getD 0} ns={(← IO.monoNanosNow)-start}"
  let some bank := bank | return none
  return some (← IO.mkRef {bank := some bank})

/-- Called only after the complete executable passes native replay. -/
def publishStdlib (ref : IO.Ref Store) (path : String) : IO Unit := do
  let some bank := (← ref.get).bank | throw (IO.userError "missing stdlib builder")
  unless bank.writing && !bank.rows.isEmpty do throw (IO.userError "no verified stdlib templates")
  let magic := if bank.native then "SINTX643" else "SINTLIB1"
  let mut b := (CodeBuf.empty 4096 |>.put magic.toUTF8).pushU64LE bank.compiler
  for (key,row) in bank.rows do b := blob (putKey b key) row
  OleanCatalog.publish path (b.pushU64LE (hash b.bytes)).bytes
  IO.eprintln s!"STDLIB published={bank.rows.size}"

/-- A digest is just a route. Recheck the ordered immutable manifest
and the entire selected ordinal vector, including aliases. -/
def begin (session : Option (IO.Ref Store × LibraryUnits)) : IO Dictionary.UnitPlan := do
  let some (ref,lib) := session | return {}
  let some cone := lib.closed | return {}
  -- Lowering rows prove equality against the complete input declaration,
  -- call table and context. Keep project siblings here too. Only names
  -- from the immutable manifest can become persistent native units.
  if let some prev := (← ref.get).plans[cone.digest]? then
    if prev.witness.manifest == cone.manifest && prev.witness.slots == cone.slots then
      return {prev.plan with keep := fun _ => true}
  return {symbols := cone.symbols, keep := fun _ => true}

def commit (session : Option (IO.Ref Store × LibraryUnits)) (record : EraseUnits)
    (lower : LowerStore) {symbols : InternTable} (origin : Dictionary.Recorded symbols record.produced)
    (profile : Bool) : IO Unit := do
  let some (ref,lib) := session | return ()
  if profile then
    IO.eprintln s!"UNITS closed={lib.closed.isSome} erasedHits={record.hits} filled={record.missed} borrowSteps={lower.borrowHits} rcHits={lower.rcHits} ssaHits={lower.ssaHits}"
  let some cone := lib.closed | return ()
  let plan : Dictionary.UnitPlan := {symbols, rows := record.produced, origin, lower}
  ref.modify fun s =>
    let ps := if s.plans.size ≥ 64 then {} else s.plans
    {s with plans := ps.insert cone.digest ⟨cone,plan⟩}

structure Job where
  store : IO.Ref Store
  units : LibraryUnits
  summaries : Array AnfFunDecl
  profile : Bool
  fast : Bool
  workers : Nat

private def putLoc (b : CodeBuf) : RegLoc → CodeBuf
  | .erased => b.push8 0
  | .physGpr i => b.push2 1 i
  | .physSimd i => b.push2 2 i
  | .spill i => (b.push8 3).pushU16LE i
  | .spill128 i => (b.push8 4).pushU16LE i

/-- The interface is stored with its original ANF binders. The loader
    checks positional ABI compatibility and the full machine signature.
    Raw disk data is never interpreted as an optimizer directive. -/
private def encode (e : Entry) (sites : Array Nat := #[]) : Option ByteArray := do
  let t := e.stencil
  let (p,flags) := t.witness
  let mut b := blob (CodeBuf.empty |>.put version.toUTF8) e.signature
  b := blob b e.summary.bytes
  b := word (blob b t.buf.bytes) t.target
  b := word b t.blocks.size
  for pc in t.blocks do b := word b pc
  b := word b flags.size
  for (x,y) in flags do b := b.push2 x.toUInt8 y.toUInt8
  b := ((b.push2 p.numPhysUsed p.numSimdUsed).pushU16LE p.numSpills).pushU16LE p.numSpill128
  b := word b p.locs.size
  for loc in p.locs do b := putLoc b loc
  guard (t.buf.obs.size == p.liveAtObs.length)
  b := word b t.buf.obs.size
  -- Observation rows follow native addresses. The allocation plan
  -- follows source PCs, so a positional zip can pair unrelated live sets.
  for row in t.buf.obs do
    b := word ((((b.pushU32LE row.obsId).pushU16LE row.blockId).pushU32LE row.opIdx).pushU32LE
      row.nativeOff) row.liveMap.size
    for (r,_) in row.liveMap do b := b.pushU16LE r
  b := word b t.buf.fixups.size
  for fix in t.buf.fixups do
    let .func j := fix.target | none
    b := word (word b fix.offset) j
    match fix.kind with
    | .rel32 => b := b.pushU32LE 0
    | .imm26 op => b := b.pushU32LE op
    | _ => none
  for offset in sites do b := word b offset
  return (b.pushU64LE (hash b.bytes)).bytes

private abbrev Reader := StateT Nat Option

private def take (bs : ByteArray) (n : Nat) : Reader ByteArray := do
  let i ← get
  guard (i+n ≤ bs.size)
  set (i+n)
  return bs.extract i (i+n)

private def byte (bs : ByteArray) : Reader UInt8 := do
  let i ← get
  let some c := bs[i]? | failure
  set (i+1)
  return c

private def readSummary (bs : ByteArray) : Reader Summary := do
  let u32 : Reader Nat := do
    let i ← get
    guard (i+4 ≤ bs.size)
    set (i+4)
    return (CodeBuf.readU32LE bs i).toNat
  let count : Reader Nat := do
    let n ← u32
    guard (n ≤ bs.size / 4)
    return n
  let bit : Reader Bool := do
    let v ← byte bs
    guard (v ≤ 1)
    return v == 1
  let read16 : Reader UInt16 := do
    let n ← u32
    guard (n < 65536)
    return n.toUInt16
  let readRep : Reader SlotRep := do
    match ← byte bs with
    | 0 => return .tagged63
    | 1 => return .rawWord (← read16)
    | 2 => return .f64
    | 3 => return .v128
    | 4 => return .scannedPtr (← byte bs)
    | 5 => return .localScratchPtr
    | _ => failure
  let readShape : Reader (Option ResultShape) := do
    if !(← bit) then return none
    let tagged ← bit
    let width ← u32
    let boxed ← if ← bit then some <$> u32 else pure none
    let mut arms := #[]
    for _ in [:← count] do
      let tag ← read16
      let n ← u32
      guard (n ≤ bs.size)
      let mut fields := #[]
      for _ in [:n] do fields := fields.push (← readRep)
      arms := arms.push (ResultArm.mk tag fields.toList)
    return some ⟨arms.toList,tagged,width,boxed⟩
  let readAtom : Reader AnfAtom := do
    if ← bit then
      let lo ← u32
      return .scalar (lo.toUInt64 ||| ((← u32).toUInt64 <<< 32))
    return .var (← u32)
  let mut params : Array (Nat × BorrowMode) := #[]
  for _ in [:← count] do
    let v ← u32
    params := params.push (v, if ← bit then .owned else .borrowed)
  guard ((← byte bs) == 0xf3)
  let result ← readRep
  let returns ← readShape
  let mut slots := #[]
  for _ in [:← count] do slots := slots.push (← u32,← readRep,← bit)
  let layout := FieldLayout.mk slots.toList result returns
  let unfolding : Option AnfExp ← match ← byte bs with
    | 0 => pure none
    | 1 => do pure (some (.ret (← readAtom)))
    | 2 => do pure (some (.letVal (← u32) (.projField (← u32) (← u32)) (.ret (← readAtom)) (← readRep)))
    | 3 => do
      let v ← u32
      let some op := primOps[(← byte bs).toNat]? | failure
      pure (some (.letVal v (.prim op (← readAtom) (← readAtom)) (.ret (← readAtom)) (← readRep)))
    | _ => failure
  return ⟨params.toList,layout,unfolding⟩

def Summary.decode (bs : ByteArray) : Option Summary := do
  let (s,stop) ← readSummary bs 0
  guard (stop == bs.size)
  return s

private def read (arm : Bool) (bs : ByteArray) : Reader (Summary × Stencil) := do
  let u8 := byte bs
  let u16 : Reader UInt16 := do return (← u8).toUInt16 ||| ((← u8).toUInt16 <<< 8)
  let u32 : Reader UInt32 := do
    let i ← get
    guard (i+4 ≤ bs.size)
    set (i+4)
    return CodeBuf.readU32LE bs i
  let count : Reader Nat := do
    let n := (← u32).toNat
    guard (n ≤ bs.size)
    return n
  let some summary := Summary.decode (← take bs (← count)) | failure
  let bytes ← take bs (← count)
  let target ← u32
  guard (target.toNat < bytes.size)
  let mut blocks := #[]
  for _ in [:← count] do
    let pc := (← u32).toNat
    guard (pc < bytes.size)
    blocks := blocks.push pc
  let mut flags := #[]
  for _ in [:← count] do flags := flags.push ((← u8) == 1,(← u8) == 1)
  let g ← u8
  let s ← u8
  let lo ← u16
  let hi ← u16
  let mut locs : Array RegLoc := #[]
  for _ in [:← count] do
    let l : RegLoc ← match ← u8 with
      | 0 => pure .erased
      | 1 => do pure (.physGpr (← u8))
      | 2 => do pure (.physSimd (← u8))
      | 3 => do pure (.spill (← u16))
      | 4 => do pure (.spill128 (← u16))
      | _ => failure
    locs := locs.push l
  let plan : AllocPlan := ⟨g,s,lo,hi,locs,[]⟩
  let mut live := []
  let mut obs := #[]
  let physical := if arm then Arm64.physical else X64.physical
  for _ in [:← count] do
    let id ← u32
    let block ← u16
    let op ← u32
    let pc ← u32
    guard (pc.toNat ≤ bytes.size)
    let mut rs := #[]
    for _ in [:← count] do
      let r ← u16
      guard (r.toNat < locs.size)
      rs := rs.push (r,plan.locOf r)
    live := (id,block,op,rs.toList) :: live
    obs := obs.push (ObserveEntry.mk id block op pc (rs.map fun (r,l) => (r,physical plan l)))
  let mut fixes := #[]
  for _ in [:← count] do
    let pos := (← u32).toNat
    let idx := (← u32).toNat
    let op ← u32
    guard (pos+4 ≤ bytes.size)
    fixes := fixes.push (Fixup.mk pos (.func idx) (if op == 0 then .rel32 else .imm26 op))
  -- Keep the table in emitted order and restore only the allocation rows.
  let logical := Opt.CodeLayout.stableSort live fun (_,_,a,_) (_,_,b,_) => a ≤ b
  return (summary,⟨⟨bytes,fixes,obs⟩,({plan with liveAtObs := logical},flags),target.toNat,blocks⟩)

private def decode (arm : Bool) (k : UnitKey) (bs : ByteArray) : Option Entry := do
  let pos := 12+k.signature.size
  guard (pos+8 ≤ bs.size && bs.extract 0 8 == version.toUTF8)
  guard ((CodeBuf.readU32LE bs 8).toNat == k.signature.size && bs.extract 12 pos == k.signature)
  let endPos := bs.size-8
  let h := (CodeBuf.readU32LE bs endPos).toUInt64 ||| ((CodeBuf.readU32LE bs (endPos+4)).toUInt64 <<< 32)
  guard (hash (bs.extract 0 endPos) == h)
  let ((summary,t),stop) ← (read arm bs).run pos
  guard (stop + 4*k.headers.size == endPos)
  guard (summary.abi == k.summary.abi && symbolicLinks t.buf k.callees.size)
  let mut buf := t.buf
  for (_,v) in k.headers, i in [:k.headers.size] do
    let off := (CodeBuf.readU32LE bs (stop + 4*i)).toNat
    guard (!arm && off > 0 && off + 4 ≤ buf.size)
    let op ← buf.bytes[off-1]?
    guard (0xb8 ≤ op && op ≤ 0xbf)
    let old := CodeBuf.readU32LE buf.bytes off
    guard ((old ^^^ v.toUInt32) &&& 0xfffe0001 == 0)
    if v >>> 32 != 0 then
      guard (off + 8 ≤ buf.size && read64 buf.bytes off >>> 32 == v >>> 32)
    buf := buf.patchU32LE off v.toUInt32
  return ⟨k.signature,summary,{t with buf},true⟩

private def stencil (arm heap : Bool) (m : SinterModule) (f : SinterFunc)
    (d : DecodedFunc) (port : Option (List UInt8)) (plan : Option AllocPlan := none) : Option Stencil := do
  if arm then
    let t ← match port with
      | some text => Arm64.portTemplate heap m f d text
      | none => match plan with
        | some p => Arm64.plannedTemplate heap m f d p
        | none => Arm64.declTemplate heap m f d
    return ⟨t.buf,(t.witness.alloc,#[]),t.target,t.blocks⟩
  let t ← match port with
    | some text => X64.portTemplate heap m f d text
    | none => match plan with
      | some p => X64.plannedTemplate heap m f d p
      | none => X64.declTemplate heap m f d
  return ⟨t.buf,(t.witness.alloc,t.witness.shortFlags),t.target,t.blocks⟩

/-- Discover immediate offsets at installation time by re-emitting with
    one distinct marker per header register. Require that restoring the
    four-byte operands gives exactly the verified original bytes. A
    missing, repeated or folded immediate disqualifies this variant.
    Readers still replay the fully relocated image. -/
private def headerSites (m : SinterModule) (heap : Bool) (f : SinterFunc)
    (data : ReplayData) (k : UnitKey) (t : Stencil) : Option (Array Nat) := do
  if k.headers.isEmpty then return #[]
  let d ← data.native
  let mut marks : Std.HashMap UInt16 UInt64 := {}
  for (r,v) in k.headers do
    marks := marks.insert r ((v &&& 0xffffffff00000000) ||| 0x5a000000 ||| r.toUInt64)
  let blocks := d.blocks.map fun block => block.map fun
    | .const64 .i64 r v => SinterSlot.const64 .i64 r (marks.getD r v)
    | sl => sl
  let probe ← X64.plannedTemplate heap m f {d with blocks} t.witness.1
  let mut check := probe.buf
  guard (check.size == t.buf.size)
  let mut offsets : Std.HashMap UInt16 Nat := {}
  for i in [1:check.size-3] do
    let v := CodeBuf.readU32LE check.bytes i
    if v >>> 16 == 0x5a00 && marks.contains v.toUInt16 then
      let op ← check.bytes[i-1]?
      guard (0xb8 ≤ op && op ≤ 0xbf && !offsets.contains v.toUInt16)
      offsets := offsets.insert v.toUInt16 i
  let mut sites := #[]
  for (r,v) in k.headers do
    let i ← offsets[r]?
    sites := sites.push i
    check := check.patchU32LE i v.toUInt32
  guard (check.bytes == t.buf.bytes)
  return sites

private def generate (arm heap : Bool) (m : SinterModule) (f : SinterFunc)
    (data : ReplayData) : Option Stencil := do
  stencil arm heap m f (← data.native) none

/-- The resident linker owns the slot table. Keep call IDs symbolic until
publication, resolving local branches exactly as for a cached unit. -/
def residentX64 (m : SinterModule) (f : SinterFunc) : Option CodeBuf := do
  let d := replayData f
  guard (WfFast.replay m.funcs f d.slices)
  let t ← generate false false m f d
  guard (t.target == 0)
  return t.buf

private def symbolic (t : Stencil) (k : UnitKey) : Option Stencil := do
  let fixes ← t.buf.fixups.mapM fun fix => do
    let .func j := fix.target | none
    let id := k.callees.idxOf j
    guard (id < k.callees.size)
    return {fix with target := .func id}
  return {t with buf := {t.buf with fixups := fixes}}

private def remember (job : Job) (id : UInt64 × UInt64) (e : Entry) : IO Unit :=
  job.store.modify fun s =>
    let entries := if s.entries.size ≥ 4096 then {} else s.entries
    {s with entries := entries.insert id e}

private def lookup (job : Job) (arm : Bool) (k : UnitKey) (id : UInt64 × UInt64)
    (path : Option String) : IO (Option (Stencil × Bool)) := do
  if let some e := (← job.store.get).entries[id]? then
    if e.signature == k.signature && e.summary.abi == k.summary.abi && !(job.fast && e.fromDisk) then
      return some (e.stencil,false)
  if job.fast then return none
  let some path := path | return none
  try
    unless ← System.FilePath.pathExists path do return none
    let some e := decode arm k (← IO.FS.readBinFile path) | return none
    remember job id e
    return some (e.stencil,true)
  catch _ => return none

private structure Piece where
  stencil : Stencil
  targets : Option (Array Nat)

private def localId (arm heap : Bool) (f : SinterFunc) :=
  mixHash (hash (f.name,arm,heap)) (hash f.opsSlab)

private def callFacts (m : SinterModule) (j : UInt16) :=
  (isRetain m j, m.funcs[j.toNat]?.any fun f => Opt.CodeLayout.slowHelper f.name)

private def lookupLocal (job : Job) (arm heap : Bool) (m : SinterModule)
    (f : SinterFunc) : IO (Option Stencil) := do
  let id := localId arm heap f
  if let some p := (← job.store.get).localPieces[id]? then
    if p.arm == arm && p.heap == heap && Opt.Dce.exactFuncEq p.input f &&
        p.callFacts.all (fun (j,v) => callFacts m j == v) then return some p.stencil
  return none

private def rememberLocal (job : Job) (arm heap : Bool) (m : SinterModule)
    (f : SinterFunc) (slots : List SinterSlot) (t : Stencil) : IO Unit := do
  let id := localId arm heap f
  let facts := slots.filterMap fun
    | .call _ _ _ j .. | .tailCall j .. => some (j,callFacts m j)
    | _ => none
  job.store.modify fun s =>
    let old := if s.localPieces.size ≥ 8192 then {} else s.localPieces
    {s with localPieces := old.insert id ⟨f,arm,heap,facts,t⟩}

/-- The signature starts with a stable unit reference and the ordered
unit references for the fixup vector. Back edges refer to the same key.
The normalized SSA fingerprint remains a separate validation field. -/
private def bindRefs (m : SinterModule) (rt : Nat) (ids : Array (Option DeclConeHash))
    (i : Nat) (k : UnitKey) (validation : DeclConeHash) : Option UnitKey := do
  let some root ← ids[i]? | none
  let mut b := word (putKey (putKey (CodeBuf.empty 64) root) validation) k.callees.size
  for j in k.callees do
    if j < rt then
      let runtime ← m.funcs[j]?
      b := putKey (b.push8 0) (hash runtime.name,runtime.arity.toUInt64)
    else
      let some ref ← ids[j-rt]? | none
      b := putKey (b.push8 1) ref
  return {k with signature := (b.put k.signature).bytes}

private structure UnitResult where
  piece : Piece
  hit : Bool := false
  issued : Option EmitX64.Allocation := none
  residual : Bool := false
  relocated : Bool := false
  records : List ((UInt64 × UInt64) × ByteArray) := []

private inductive Request where
  | hit (piece : Piece)
  | localMiss (f : SinterFunc) (slots : List SinterSlot)
  | unitMiss (f : SinterFunc) (key : UnitKey) (id : DeclConeHash) (path : Option String)

/-- Only fresh process rows have allocation evidence. A cache hit, even in
    memory, still goes through the independent storage checker. -/
private def Request.run (arm heap process : Bool) (m : SinterModule) :
    Request → Option UnitResult
  | .hit p => some {piece := p, hit := true}
  | .localMiss f _ => fresh f none
  | .unitMiss f key .. => fresh f (some key)
where
  fresh (f : SinterFunc) (key : Option UnitKey) : Option UnitResult := do
    let data := replayData f
    let issued := if process && heap && !arm then some (EmitX64.allocate f data rfl) else none
    let t ← stencil arm heap m f (← data.native) none (issued.map (·.plan))
    match key with
    | none => return {piece := ⟨t,none⟩, issued}
    | some k => return {piece := ⟨← symbolic t k,some k.callees⟩, issued}

/-- Resolve a template by exact local SSA and ABI. Movable call sites
refer to slots in the current callee list. Rebinding them cannot retain
addresses from the executable that built the bank. -/
private def compileRow (m : SinterModule) (arm heap : Bool) (rt : Nat)
    (port : Option (Nat × List UInt8)) (library : Option (StdlibBank × LibraryUnits × Array AnfFunDecl))
    (replay : Option (ModuleReplay m)) (i : Nat) : Option UnitResult := do
  let ⟨f,candidate⟩ ← Sinter.Cert.ParallelProcess.rowAt m replay i
  let data := candidate.val
  let replacement := port.bind fun (k,text) => if k == i then some text else none
  -- Try the precise source specialization first. Two different closed
  -- arguments can erase to exactly the same specialization of the same
  -- source worker. In that case the residual key is its full positional
  -- machine input, with calls bound only at the link of this executable.
  let key := fun (residual : Bool) => do
    let (bank,units,summaries) ← library
    guard (!residual || (bank.native && i ≥ rt))
    guard (replacement.isNone && (!bank.native || !arm))
    let (summary,origin) ← if i < rt then do
        -- Fixed process runtime procedures have SSA signatures only.
        -- The selected port depends on the image and never enters the bank.
        guard (bank.native && heap && port.isSome)
        pure (DeclUnitSummary.mk [] {} none,none)
      else do
        let d ← summaries[i-rt]?
        guard (d.name == f.name && d.params.length == f.arity.toNat)
        let o ← d.origin
        guard (immutable units o)
        if bank.native then
          pure (summarize d,some (workerRef d residual))
        else
          guard (o.decl.toString == f.name)
          pure (summarize d,none)
    let name := match origin with
      | some ref => mixHash (hash ref) (hash (Summary.abi summary))
      | none => hash f.name
    guard (bank.writing || bank.names.contains name)
    let k ← unitKey m f summary (← data.slots) heap arm
      (if bank.native then some (rt,summaries) else none) origin residual
    return (bank,k,(name,k.digest.1))
  let mut pending := []
  for residual in [false,true] do
    let some (bank,k,id) := key residual | continue
    if let some b := bank.rows[id]? then
      if let some e := decode arm k b then
        return {piece := ⟨e.stencil,some k.callees⟩, hit := true, residual, relocated := !k.headers.isEmpty}
    if bank.writing then pending := (id,k) :: pending
  -- Keep liveness, allocation and encoding on the same worker. The
  -- large decoded graph never has to cross the task boundary.
  let issued := if heap && !arm && port.isSome && replacement.isNone then
      some (EmitX64.allocate f data candidate.property)
    else none
  let t ← stencil arm heap m f (← data.native) replacement (issued.map (·.plan))
  let records := pending.filterMap fun (id,k) => do
    let row ← symbolic t k
    let sites ← headerSites m heap f data k t
    return (id,← encode ⟨k.signature,k.summary,row,false⟩ sites)
  return {piece := ⟨t,none⟩, issued, records}

private def compileRows (workers : Nat) (m : SinterModule) (arm heap : Bool) (start rt : Nat)
    (port : Option (Nat × List UInt8)) (library : Option (StdlibBank × LibraryUnits × Array AnfFunDecl))
    (replay : Option (ModuleReplay m) := none) :=
  let rows := List.range' start (m.funcs.size - start)
  let jobs := min workers (max 1 (rows.length / 8))
  (Sinter.Core.ParallelScc.stripedMap jobs (compileRow m arm heap rt port library replay) rows).toArray.mapM id

private theorem compileRows_eq (workers : Nat) (m : SinterModule) (arm heap : Bool) (start rt : Nat)
    (port : Option (Nat × List UInt8)) (library : Option (StdlibBank × LibraryUnits × Array AnfFunDecl))
    (replay : Option (ModuleReplay m)) :
    compileRows workers m arm heap start rt port library replay =
      compileRows 1 m arm heap start rt port library replay := by
  simp only [compileRows,Sinter.Core.ParallelScc.stripedMap_eq]

private def prepareBank (job : Job) (bank : StdlibBank) (arm heap : Bool) (m : SinterModule)
    (start rt : Nat) (port : Option (Nat × List UInt8)) (replay : Option (ModuleReplay m) := none) :
    IO (Option (Array UnitResult)) := do
  let some rows := compileRows job.workers m arm heap start rt port (some (bank,job.units,job.summaries)) replay
    | return none
  -- A small program often has no candidates. Delay reading the entire
  -- compiler binary until a candidate could actually enter the linker.
  -- On a mismatch discard every tentative hit before resolving symbols.
  if rows.any (·.hit) then
    let valid ← try
        match bank.image with
        | some t => pure (t.get.toOption == some bank.compiler)
        | none => pure (bank.compiler == hash (← IO.FS.readBinFile (← IO.appPath)))
      catch _ => pure false
    unless valid do
      if job.profile then IO.eprintln "STDLIB compiler mismatch"
      return compileRows job.workers m arm heap start rt port none replay
  if bank.writing then
    let mut entries := bank.rows
    for row in rows do
      for (id,bytes) in row.records do entries := entries.insert id bytes
    job.store.modify fun s => {s with bank := some {bank with rows := entries}}
  if job.profile then
    let saved := rows.foldl (fun n r => if r.hit then n + r.piece.stencil.buf.size else n) 0
    let total := rows.foldl (fun n r => n + r.piece.stencil.buf.size) 0
    let fixed := (rows.extract 0 (rt-start)).toList.countP (·.hit)
    IO.eprintln s!"STDLIB hits={rows.toList.countP (·.hit)} procedures={rows.size} fixed={fixed} bytes={saved}/{total}"
    if bank.native then
      let mut owners := 0
      let mut hits := 0
      let mut lifted := 0
      let mut liftHits := 0
      let mut lambdas := 0
      let mut lambdaBytes := 0
      let mut liftedBytes := 0
      let mut hitBytes := 0
      let mut ownerBytes := 0
      let mut covered := 0
      let mut specialized := 0
      let mut specHits := 0
      for row in rows, i in [start:m.funcs.size] do
        if i < rt then continue
        let some d := job.summaries[i-rt]? | continue
        -- The prefix is only for comparing the diagnostic count with
        -- symbol-table measurements. It never establishes eligibility.
        let lam := d.name.startsWith "_lam_"
        let size := row.piece.stencil.buf.size
        if lam then
          lambdas := lambdas + 1
          lambdaBytes := lambdaBytes + size
        let some o := d.origin | continue
        unless immutable job.units o do continue
        owners := owners + 1
        ownerBytes := ownerBytes + size
        if row.hit then
          hits := hits + 1
          covered := covered + size
        if lam then
          lifted := lifted + 1
          liftedBytes := liftedBytes + size
          if row.hit then
            liftHits := liftHits + 1
            hitBytes := hitBytes + size
        if o.specialization != 0 then
          specialized := specialized + 1
          if row.hit then specHits := specHits + 1
      IO.eprintln s!"STDLIB manifest={hits}/{owners} lifted={liftHits}/{lifted} specialized={specHits}/{specialized} allLambdas={lambdas} residual={rows.toList.countP (·.residual)} relocated={rows.toList.countP (·.relocated)}"
      IO.eprintln s!"STDLIB manifestBytes={covered}/{ownerBytes} liftedBytes={hitBytes}/{liftedBytes} allLambdaBytes={lambdaBytes}"
  return some rows

/-- The module validator already established exactly the per-row replay
    decision. When no such proof is supplied, run the ordinary check. -/
private def checkedRow (m : SinterModule) (wf : Option (PLift (checkModuleWf m = true)))
    (i : Nat) (hi : i < m.funcs.size) :
    {b // b = WfFast.replay m.funcs m.funcs[i] (replayData m.funcs[i]).slices} :=
  match wf with
  | none => ⟨WfFast.checkArray m.funcs m.funcs[i],by
      rw [WfFast.checkArray_eq,← WfFast.checkFuncSlices_eq_replay]
      rfl⟩
  | some h => ⟨true,by
      rw [← WfFast.checkFuncSlices_eq_replay]
      exact (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.down).2 m.funcs[i] (by simp)).symm⟩

/-- Each miss is emitted as a single procedure with local branches
    resolved. Flow and register allocation are lazy even for disk hits. -/
private def prepare (job : Job) (arm heap : Bool) (m : SinterModule) (rt : Nat)
    (wf : Option (PLift (checkModuleWf m = true)) := none) (process := false) :
    IO (Option (Array UnitResult)) := do
  if !job.fast then
    if let some bank := (← job.store.get).bank then
      return ← prepareBank job bank arm heap m rt rt none
  let mut keys := #[]
  let mut rows := #[]
  for h : i in [rt:m.funcs.size] do
    let f := m.funcs[i]
    unless (checkedRow m wf i h.upper).val do return none
    let some slots := f.decodeAllSlots | return none
    unless slots.all slotSupportedNative do return none
    rows := rows.push (f,slots)
    let k := do
      let d ← job.summaries[i-rt]?
      guard (d.name == f.name && d.params.length == f.arity.toNat)
      guard (immutable job.units (← d.origin))
      unitKey m f (summarize d) slots heap arm (some (rt,job.summaries)) (some (workerRef d))
    keys := keys.push k
  let cone := job.units.closed.map (·.digest)
  -- The normalized signature already records this worker's origin and
  -- ABI. Partition it by the checked transitive cone, without grouping
  -- all specializations by name or numbering them in demand order.
  let mut variants := #[]
  let mut ids := #[]
  for i in [:rows.size] do
    let valid := if keys[i]!.isSome then coneHash keys rt i else none
    variants := variants.push valid
    let route := valid.map fun v => match cone with
      | some h => (mixHash h.1 v.1, mixHash h.2 v.2)
      | none => v
    ids := ids.push route
  let mut hits := 0
  let mut localHits := 0
  let mut modularHits := 0
  let mut modularMisses := 0
  let routes := (← job.store.get).routes
  let mut disk := 0
  -- Look up entries before launching tasks. Workers only see immutable
  -- inputs and never race to publish a disk unit or update an IO.Ref.
  let mut requests : Array Request := #[]
  let dir := job.units.directory
  for (f,slots) in rows, i in [:rows.size] do
    if let some k := keys[i]! then
      if let some id := ids[i]! then
        let some v := variants[i]! | return none
        let some k := bindRefs m rt ids i k v | return none
        let path := s!"{dir}/{id.1}-{id.2}.cmx"
        if let some (t,loaded) ← lookup job arm k id path then
          hits := hits + 1
          if loaded then disk := disk + 1
          requests := requests.push (.hit ⟨t,some k.callees⟩)
        else
          requests := requests.push (.unitMiss f k id path)
        continue
    -- A project worker may move when the library or another root changes.
    -- Check the normalized SSA, retained callee facts and ABI, then rebind
    -- every symbolic fixup. These proposals never go to the disk catalog.
    if let some address := routes[f.name]? then
      let key := do
        let d ← job.summaries[i]?
        guard (d.name == f.name && d.params.length == f.arity.toNat)
        unitKey m f (summarize d) slots heap arm
      if let some k := key then
        let id := (mixHash address.1 (hash (arm,heap)),hash address.2)
        if let some (t,_) ← lookup job arm k id none then
          modularHits := modularHits + 1
          requests := requests.push (.hit ⟨t,some k.callees⟩)
        else
          modularMisses := modularMisses + 1
          requests := requests.push (.unitMiss f k id none)
        continue
    if let some t ← lookupLocal job arm heap m f then
      localHits := localHits + 1
      requests := requests.push (.hit ⟨t,none⟩)
    else
      requests := requests.push (.localMiss f slots)
  let results := Sinter.Core.ParallelScc.stripedMap job.workers (Request.run arm heap process m) requests.toList
  let mut output := Array.emptyWithCapacity requests.size
  let mut misses := 0
  for req in requests, result in results do
    let some row := result | return none
    output := output.push row
    match req with
    | .hit _ => pure ()
    | .localMiss f slots =>
      rememberLocal job arm heap m f slots row.piece.stencil
    | .unitMiss _ k id path =>
      let e := Entry.mk k.signature k.summary row.piece.stencil false
      remember job id e
      let some path := path | continue
      if !job.fast then
        try
          if misses == 0 then IO.FS.createDirAll dir
          if let some bs := encode e then OleanCatalog.publish path bs
        catch err =>
          if job.profile then IO.eprintln s!"CMX write failed {err}"
      misses := misses + 1
  if job.profile then
    IO.eprintln s!"CMX hits={hits} disk={disk} misses={misses} fresh={rows.size-hits-misses-localHits-modularHits} local={localHits}"
    if !routes.isEmpty then
      IO.eprintln s!"MODULAR nativeHits={modularHits} nativeMisses={modularMisses}"
  return some output

private def splice {W} (seed : NativeImage W) (pieces : Array Piece)
    (m : SinterModule) (policy : Option FoldPolicy) (entry : W → Nat)
    (move : W → Nat → Array Nat → W)
    (rebase : Stencil → Nat → Array Nat → W) : Option (ByteArray × Array W × Array ObserveEntry) := do
  let capacity := pieces.foldl (fun n p => n + p.stencil.buf.bytes.size) seed.buf.size
  let mut bytes := ByteArray.emptyWithCapacity capacity ++ seed.buf.bytes
  let mut fixes := seed.buf.fixups
  let mut observations := seed.buf.obs
  let mut targets := seed.targets
  let mut blocks := seed.blocks
  let mut funcs := seed.funcs
  for piece in pieces do
    let t := piece.stencil
    let start := bytes.size
    let offsets := t.blocks.map (· + start)
    blocks := blocks.push offsets
    funcs := funcs.push (rebase t start offsets)
    targets := targets.push (t.target + start)
    bytes := bytes ++ t.buf.bytes
    for fix in t.buf.fixups do
      let .func i := fix.target | none
      let id ← match piece.targets with
        | none => some i
        | some xs => xs[i]?
      fixes := fixes.push {fix with offset := start+fix.offset, target := .func id}
    for row in t.buf.obs do
      let pc := start + row.nativeOff.toNat
      guard (pc < 4294967296)
      observations := observations.push {row with nativeOff := pc.toUInt32}
  let img : NativeImage W := ⟨⟨bytes,fixes,observations⟩,funcs,targets,blocks⟩
  let img ← match policy with
    | some p => img.foldIdenticalProcs m p entry move
    | none => some img
  let out ← img.buf.resolve img.targets img.blocks
  return (out.bytes,img.funcs,out.obs)

private def linkX64 (m : SinterModule) (heap : Bool) (seed : NativeImage X64.X64FuncWitness)
    (policy : FoldPolicy) (pieces : Array Piece) : Option (ByteArray × X64.X64ModWitness) := do
  let (bs,fs,obs) ← splice seed pieces m (if heap then some policy else none)
      (·.entryOff) (fun w pc bs => { w with entryOff := pc, blkOffs := bs }) fun t pc blocks =>
      ⟨t.witness.1,pc,blocks,t.witness.2⟩
  return (bs,⟨fs,obs⟩)

private def linkArm64 (m : SinterModule) (heap : Bool) (seed : NativeImage Arm64.Arm64FuncWitness)
    (policy : FoldPolicy) (pieces : Array Piece) : Option (ByteArray × Arm64.Arm64ModWitness) := do
  let (bs,fs,obs) ← splice seed pieces m (if heap then some policy else none)
      (·.entryOff) (fun w pc bs => { w with entryOff := pc, blkOffs := bs }) fun t pc blocks =>
      ⟨t.witness.1,pc,blocks⟩
  -- A resident template or runtime prefix may bypass fresh entry validation.
  guard (fs.all fun w => Arm64.frameEncodable w.alloc)
  return (bs,⟨fs,obs⟩)


/-- Link independently measured procedures with the usual folding and fixups. -/
def linkPlannedX64 (m : SinterModule) (policy : FoldPolicy)
    (ts : Array (RuntimeTemplate X64.X64FuncWitness)) :=
  linkX64 m true {} policy (ts.map fun t =>
    ⟨⟨t.buf,(t.witness.alloc,t.witness.shortFlags),t.target,t.blocks⟩,none⟩)

def linkPlannedArm64 (m : SinterModule) (policy : FoldPolicy)
    (ts : Array (RuntimeTemplate Arm64.Arm64FuncWitness)) (heap := true) :=
  linkArm64 m heap {} policy (ts.map fun t =>
    ⟨⟨t.buf,(t.witness.alloc,#[]),t.target,t.blocks⟩,none⟩)

/-- Fresh and spliced modules share the resident cache's linker. The
runtime, call indices, heap bridges, folding policy and observation
tables are fixed before scheduling the procedure templates. -/
private def compilePieces (workers : Nat) (arm heap : Bool) (m : SinterModule)
    (start : Nat) (ds : Array DecodedFunc) (port : Option (Nat × List UInt8))
    (plans : Nat → Option AllocPlan) :
    Option (Array Piece) := do
  guard (start + ds.size == m.funcs.size)
  -- Templates use symbolic procedure IDs. Even recursive peers can be
  -- compiled independently, without building a serial SCC permutation.
  let compile := fun (i : Nat) => show Option Piece from do
    let f ← m.funcs[start+i]?
    let d ← ds[i]?
    guard (d.blocks.all fun block => block.all fun
      | .call _ _ _ j .. | .tailCall j .. => j.toNat < m.funcs.size
      | _ => true)
    let replacement := port.bind fun (k,text) => if k == start+i then some text else none
    return ⟨← stencil arm heap m f d replacement (plans (start+i)),none⟩
  (Sinter.Core.ParallelScc.stripedMap workers compile (List.range ds.size)).toArray.mapM id

private theorem compilePieces_eq (workers : Nat) (arm heap : Bool) (m : SinterModule)
    (start : Nat) (ds : Array DecodedFunc) (port : Option (Nat × List UInt8))
    (plans : Nat → Option AllocPlan) :
    compilePieces workers arm heap m start ds port plans = compilePieces 1 arm heap m start ds port plans := by
  simp only [compilePieces,Sinter.Core.ParallelScc.stripedMap_eq]

def emitX64Planned (workers : Nat) (m : SinterModule) (heap : Bool) (seed : NativeImage X64.X64FuncWitness)
    (policy : FoldPolicy) (ds : Array DecodedFunc) (port : Option (Nat × List UInt8) := none)
    (plans : Nat → Option AllocPlan := fun _ => none) :
    Option (ByteArray × X64.X64ModWitness) := do
  let pieces ← compilePieces workers false heap m seed.funcs.size ds port plans
  linkX64 m heap seed policy pieces

def emitArm64Planned (workers : Nat) (m : SinterModule) (heap : Bool) (seed : NativeImage Arm64.Arm64FuncWitness)
    (policy : FoldPolicy) (ds : Array DecodedFunc) (port : Option (Nat × List UInt8) := none)
    (plans : Nat → Option AllocPlan := fun _ => none) :
    Option (ByteArray × Arm64.Arm64ModWitness) := do
  let pieces ← compilePieces workers true heap m seed.funcs.size ds port plans
  linkArm64 m heap seed policy pieces

theorem emitX64Planned_eq (workers : Nat) (m : SinterModule) (heap : Bool) (seed : NativeImage X64.X64FuncWitness)
    (policy : FoldPolicy) (ds : Array DecodedFunc) (port : Option (Nat × List UInt8))
    (plans : Nat → Option AllocPlan := fun _ => none) :
    emitX64Planned workers m heap seed policy ds port plans = emitX64Planned 1 m heap seed policy ds port plans := by
  simp only [emitX64Planned,compilePieces_eq workers]

theorem emitArm64Planned_eq (workers : Nat) (m : SinterModule) (heap : Bool) (seed : NativeImage Arm64.Arm64FuncWitness)
    (policy : FoldPolicy) (ds : Array DecodedFunc) (port : Option (Nat × List UInt8))
    (plans : Nat → Option AllocPlan := fun _ => none) :
    emitArm64Planned workers m heap seed policy ds port plans = emitArm64Planned 1 m heap seed policy ds port plans := by
  simp only [emitArm64Planned,compilePieces_eq workers]

def emitX64 (workers : Nat) (m : SinterModule) (heap : Bool) (seed : NativeImage X64.X64FuncWitness)
    (policy : FoldPolicy) (ds : Array DecodedFunc) (port : Option (Nat × List UInt8) := none) :
    Option (ByteArray × X64.X64ModWitness) :=
  emitX64Planned workers m heap seed policy ds port

def emitArm64 (workers : Nat) (m : SinterModule) (heap : Bool) (seed : NativeImage Arm64.Arm64FuncWitness)
    (policy : FoldPolicy) (ds : Array DecodedFunc) (port : Option (Nat × List UInt8) := none) :
    Option (ByteArray × Arm64.Arm64ModWitness) :=
  emitArm64Planned workers m heap seed policy ds port

theorem emitX64_eq (workers : Nat) (m : SinterModule) (heap : Bool) (seed : NativeImage X64.X64FuncWitness)
    (policy : FoldPolicy) (ds : Array DecodedFunc) (port : Option (Nat × List UInt8)) :
    emitX64 workers m heap seed policy ds port = emitX64 1 m heap seed policy ds port := by
  exact emitX64Planned_eq ..

theorem emitArm64_eq (workers : Nat) (m : SinterModule) (heap : Bool) (seed : NativeImage Arm64.Arm64FuncWitness)
    (policy : FoldPolicy) (ds : Array DecodedFunc) (port : Option (Nat × List UInt8)) :
    emitArm64 workers m heap seed policy ds port = emitArm64 1 m heap seed policy ds port := by
  exact emitArm64Planned_eq ..

/-- A prepared batch job captures a single immutable module, ABI, target
    and runtime boundary. Retain only unlinked stencils. Rebuild every
    relocation, observation and witness against the current runtime seed. -/
private def residentEmitter {W R : Type} (job : Job) (m : SinterModule) (arm heap : Bool)
    (wf : Option (PLift (checkModuleWf m = true))) (policy : FoldPolicy) (link : NativeImage W → FoldPolicy → Array Piece → Option R) :
    IO (NativeImage W → IO (Option R)) := do
  let saved ← IO.mkRef (none : Option (Array Piece))
  return fun seed => do
    unless seed.funcs.size == policy.fixed do return none
    let pieces ← match ← saved.get with
      | some xs => do
        if job.profile then IO.eprintln s!"CMX prepared={xs.size}"
        pure (some xs)
      | none => do
        let xs := (← prepare job arm heap m policy.fixed wf).map (·.map (·.piece))
        saved.set xs
        pure xs
    let some xs := pieces | return none
    return link seed policy xs

def preparedX64 (job : Job) (m : SinterModule) (heap : Bool) (policy : FoldPolicy)
    (wf : Option (PLift (checkModuleWf m = true)) := none) :=
  residentEmitter job m false heap wf policy (linkX64 m heap)

def preparedArm64 (job : Job) (m : SinterModule) (heap : Bool) (policy : FoldPolicy)
    (wf : Option (PLift (checkModuleWf m = true)) := none) :=
  residentEmitter job m true heap wf policy (linkArm64 m heap)

private def prepareX64 (job : Job) (m : SinterModule) (heap : Bool)
    (seed : NativeImage X64.X64FuncWitness) (policy : FoldPolicy)
    (wf : Option (PLift (checkModuleWf m = true))) (process : Bool) :
    IO (Option ((ByteArray × X64.X64ModWitness) × EmitX64.Allocations)) := do
  let some rows ← prepare job false heap m seed.funcs.size wf process | return none
  let start ← IO.monoNanosNow
  let out := linkX64 m heap seed policy (rows.map (·.piece))
  if job.profile then IO.eprintln s!"PROFILE cmx.spliceX64 {(← IO.monoNanosNow)-start} ns"
  -- The prefix already occupies the first slots in the linked image.
  let known := if process then Array.replicate seed.funcs.size none ++ rows.map (·.issued) else #[]
  return out.map (·,known)

def x64 (job : Job) (m : SinterModule) (heap : Bool) (seed : NativeImage X64.X64FuncWitness)
    (policy : FoldPolicy := {}) (wf : Option (PLift (checkModuleWf m = true)) := none) :
    IO (Option (ByteArray × X64.X64ModWitness)) := do
  return (← prepareX64 job m heap seed policy wf false).map Prod.fst

def arm64 (job : Job) (m : SinterModule) (heap : Bool) (seed : NativeImage Arm64.Arm64FuncWitness)
    (policy : FoldPolicy := {}) (wf : Option (PLift (checkModuleWf m = true)) := none) :
    IO (Option (ByteArray × Arm64.Arm64ModWitness)) := do
  let some rows ← prepare job true heap m seed.funcs.size wf | return none
  let start ← IO.monoNanosNow
  let out := linkArm64 m heap seed policy (rows.map (·.piece))
  if job.profile then IO.eprintln s!"PROFILE cmx.spliceArm64 {(← IO.monoNanosNow)-start} ns"
  return out

/-- Fresh process images can include the port in the same striped pass
as runtime and user procedures. A toolchain hit skips allocation and
encoding, then takes the very same linker and replay path. -/
def processX64WithPlans (workers : Nat) (m : SinterModule) (policy : FoldPolicy)
    (port : Nat) (text : List UInt8) (origin : Option (PLift (Sinter.Perceus.HeapOrigin m)))
    (cache : Option Job) (profile : Bool) (wf : Option (PLift (checkModuleWf m = true)) := none)
    (replay : Option (ModuleReplay m) := none) :
    IO (Option ((ByteArray × X64.X64ModWitness) × EmitX64.Allocations)) := do
  let heap := origin.isSome
  let replacement := some (port,text)
  let start ← IO.monoNanosNow
  let rows ← match cache with
    | some job => do
      if let some bank := (← job.store.get).bank then
        if !job.fast then prepareBank job bank false heap m 0 policy.fixed replacement replay
        else return none
      else
        let some seed := X64.processPrefix m policy.fixed port text origin | return none
        return ← prepareX64 job m heap seed policy wf true
    | none => pure (compileRows workers m false heap 0 policy.fixed replacement none replay)
  let some rows := rows | return none
  let emitted ← IO.monoNanosNow
  let image := linkX64 m heap {} policy (rows.map (·.piece))
  if profile then
    IO.eprintln s!"PROFILE x64.procedures {emitted-start} ns"
    IO.eprintln s!"PROFILE x64.link {(← IO.monoNanosNow)-emitted} ns"
  return image.map (·,rows.map (·.issued))

def processX64 (workers : Nat) (m : SinterModule) (policy : FoldPolicy)
    (port : Nat) (text : List UInt8) (origin : Option (PLift (Sinter.Perceus.HeapOrigin m)))
    (cache : Option Job) : IO (Option (ByteArray × X64.X64ModWitness)) := do
  return (← processX64WithPlans workers m policy port text origin cache (cache.any (·.profile))).map Prod.fst

def processArm64 (workers : Nat) (m : SinterModule) (port : Nat) (text : List UInt8)
    (replay : Option (ModuleReplay m) := none) : Option (ByteArray × Arm64.Arm64ModWitness) := do
  let rows ← compileRows workers m true false 0 0 (some (port,text)) none replay
  linkArm64 m false {} {} (rows.map (·.piece))

end Sinter.Backend.DeclCache
