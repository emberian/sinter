/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.ModuleObject
import Sinter.Object.Elf64Exe
import Sinter.Frontend.OleanPlugin
import Sinter.Frontend.Dictionary
import Sinter.Cert.ParallelProcess

/-! Independent compilation and checked static linking. The eraser starts
with a worker table built from the imported interfaces. Imported workers
never enter RC elaboration, SSA lowering, allocation or native emission.
Only opted-in, closed ANF unfoldings are visible to the inliner. -/
set_option autoImplicit false
namespace Sinter.Object.ThinLink

open Sinter.Frontend Sinter.Frontend.OleanPlugin Sinter.Perceus Sinter.Cert
open Sinter.Backend Sinter.Runtime Sinter.Ir
open Sinter.Core.ParallelScc (stripedMap)
open ModuleObject Elf64Exe

abbrev EntryABI := KExpr → Option (Nat × Output)

private def eraseRoot (n : KName) : EraseM (KName × Nat) := do
  let t ← EraseM.resolveCsimp n
  match (← get).env.findDecl? t with
  | some (.defn name levels ty val ext) =>
    return (n,← EraseM.ensureDefCompiled 4096 name levels ty val ext)
  | some (.opaqueDecl name levels ty (some val)) =>
    return (n,← EraseM.ensureDefCompiled 4096 name levels ty val none)
  | _ => throw (.unknownConstant t)

private def specialize (thin : Bool) (imports : List ExportView) (locals : List AnfFunDecl) :
    List Symbol × List AnfFunDecl := Id.run do
  let n := imports.length
  let edges := if thin then Std.HashSet.ofList (locals.flatMap (Inline.edges ·.body)) else {}
  let use := (imports.zipIdx.map fun (h,i) =>
    edges.contains i && h.decl.unfolding.isSome).toArray
  let symbols := imports.zipIdx.map fun (h,i) => h.symbol use[i]!
  unless use.contains true do return (symbols,locals)
  let table := imports.map fun h => {h.stub with body := h.decl.unfolding.getD h.stub.body}
  let plan : Inline.Plan := {cost := fun _ i => if use[i]?.getD false then 63 else 0, hot := true}
  let todo := (List.range' n locals.length).map fun i => (i,plan)
  return (symbols,(Inline.sweep (table ++ locals) todo).drop n)

private def trap (arity : Nat) : SinterFunc :=
  let args := (Array.range arity).map Nat.toUInt16
  SinterFunc.ofSlots "" arity.toUInt8 .i64 ((Array.replicate arity ValTy.i64).push .tok)
    #[⟨0,1,0,arity.toUInt8,arity.toUInt16⟩] #[.trap 255] args

private def prepareProcedures (m : SinterModule) (first : Nat) : SinterModule :=
  -- Pin layout before external callees acquire their final names and
  -- addresses. Replay must use exactly the order chosen for the stencil.
  let locals := (m.funcs.extract first m.funcs.size).map fun f =>
    let f := Core.prepareNative f
    if f.blocks.size ≤ 1 || !f.nativeOrder.isEmpty then f else
      let slowCalls := Opt.CodeLayout.slowCalls m (Opt.CodeLayout.deps f.blockSlices)
      Opt.CodeLayout.layoutFunc f (some {slowCalls})
  {m with funcs := m.funcs.extract 0 first ++ locals}

private def emitProcedures (isa : ISA) (m : SinterModule) (start : Nat) :
    Except String (List Procedure) := do
  let localFns := m.funcs.toList.drop start
  let rows := stripedMap (min 4 localFns.length) (compileProcedure isa m) localFns
  let mut out := #[]
  for p in rows, f in localFns do
    let some p := p | throw s!"procedure failed native verification: {f.name}"
    out := out.push p
  return out.toList

-- Reserve one fixed slot for the process port even for numeric modules.
-- All helper IDs are thus stable across independently compiled objects.
private def lower (imports : Nat) (ds : List AnfFunDecl) : SinterModule :=
  let table := LowerM.CallTable.make ds
  let rc := ds.zipIdx.map fun (d,i) => if i < imports then d else
    UnitLower.rc table (max 512 (Inline.depth d.body + 1)) d
  let step : LowerM.LowerStep Unit := fun _ a c d =>
    if c.self < imports then ((),trap d.params.length,c.table)
    else ((),Core.NatLoopUnswitch.lower a c d)
  let m := (LowerM.lowerModuleWith () step ⟨rc,imports⟩ processRuntime 8192).2
  let first := processRuntime.size + imports
  prepareProcedures m first

def compileModule (isa : ISA) (thin : Bool) (inputs : List Interface)
    (env : KEnv) (ops : OperationalBodies) (roots : List KName) (entryABI : EntryABI) :
    Except String ModuleObject := do
  unless inputs.all (·.isa == isa) do throw "incompatible dependency target"
  let some imports := (inputs.flatMap (·.exports)).mapM readExport
    | throw "invalid dependency interface"
  let names := imports.map (·.row.name)
  let (view,operational,aliases) ← (Dictionary.compilerInputs env false true ops).mapError reprStr
  if (Std.HashSet.ofList names).size != names.length || names.any (fun n => (view.findDecl? n).isSome) then
    throw "duplicate imported definition"
  let process := roots.any fun n => match view.findDecl? n with
    | some (.defn _ _ ty ..) => (entryABI ty).any (·.2.isIO)
    | _ => false
  let initial : EraseSt :=
    {env := view, operational, world := true, process, csimpMap := indexAliases aliases
     fnTable := imports.zipIdx.map fun (h,i) => h.worker i
     outFuncs := (imports.map ExportView.stub).toArray, wideNames := some {}}
  let (exports,st) ← ((roots.mapM eraseRoot).run initial).mapError reprStr
  let n := imports.length
  let locals := (st.outFuncs.toList.drop n).map AnfFunDecl.closeSlots
  let (symbols,locals) := specialize thin imports locals
  let ds := locals.map fun d =>
    let d := freshenDecl d
    if process then d else {d with params := d.params.map fun p => (p.1,.borrowed)}
  let ds := (inferBorrowsModule ⟨imports.map ExportView.stub ++ ds,n⟩ true).funcs
  let m := lower n ds
  let start := processRuntime.size + n
  if m.funcs.size ≤ start then throw "no module procedures or too many function slots"
  let decls := ds.toArray
  let entries := st.fnTable.foldl (init := ({} : Std.HashMap Nat CompiledFnEntry))
    fun t e => t.insert e.anfIdx e
  let exported ← exports.mapM fun (name,i) => do
    let some d := decls[i]? | throw "missing export"
    let some entry := entries[i]? | throw "missing worker signature"
    let row := buildExport name (i-n) entry d
    unless i ≥ n && (readExport row).isSome do throw s!"invalid export {name}"
    return row
  let ps ← emitProcedures isa m start
  return ⟨⟨isa,exported⟩,symbols,ps⟩

-- Compile a closed library entry with the ordinary whole-program eraser.
-- A caller needs only its signature, even when internal definitions need
-- type declarations or reductions that are absent from module interfaces.
private def compileBundle (isa : ISA) (env : KEnv) (ops : OperationalBodies)
    (entry : KName) (entryABI : EntryABI) (partialOK : Bool) : Except String ModuleObject := do
  let some (.defn _ [] ty ..) := env.findDecl? entry | throw "missing monomorphic entry"
  let some (arity,out) := entryABI ty | throw "unsupported bundled entry type"
  let a ← (Dictionary.lowerIndexed env [(entry.toString,entry)] processRuntime 2048
    partialOK ops (process := out.isIO)).mapError reprStr
  let [(_,slot)] := a.exports | throw "missing bundled export"
  let start := processRuntime.size
  let some d := a.summaries[slot-start]? | throw "missing bundled signature"
  unless slot ≥ start && d.params.length == arity do throw "bundled entry arity changed"
  let signature : CompiledFnEntry := {
    constName := entry, anfIdx := slot-start, compArity := arity
    eraseMask := List.replicate arity false, declTy := ty }
  let row := buildExport entry (slot-start) signature d
  unless (readExport row).isSome do throw "invalid bundled interface"
  let m := prepareProcedures a.ssa start
  let ps ← emitProcedures isa m start
  return ⟨⟨isa,[row]⟩,[],ps⟩

private abbrev Key := Nat × Nat
private abbrev Definitions := Std.HashMap KName (Key × ExportView)
private abbrev Dest := Nat ⊕ Key

private structure UnitFile where
  imports : Array Symbol
  procs : Array Procedure
  exports : List ExportView
  deriving Inhabited

private def loadUnit (raw : ByteArray) : Option UnitFile := do
  let o ← decodeForLink raw
  guard (o.interface.isa == .x64 && processRuntime.size + o.imports.length + o.procedures.length ≤ 65535)
  let es ← o.interface.exports.mapM readExport
  guard (es.all fun h => h.row.slot < o.procedures.length)
  return ⟨o.imports.toArray,o.procedures.toArray,es⟩

private def definitions (files : Array UnitFile) : Option Definitions := do
  let mut table : Definitions := {}
  for u in files, mi in [:files.size] do
    for h in u.exports do
      guard (!table.contains h.row.name)
      table := table.insert h.row.name ((mi,h.row.slot),h)
  return table

private def resolve (table : Definitions) (s : Symbol) : Option Key := do
  let (k,h) ← table[s.name]?
  guard (h.abi == s.abiSigHash && h.decl.params.length == s.arity &&
    (s.unfoldingHash.isEmpty || Sha256.sha256 h.row.summary == s.unfoldingHash))
  return k

private structure Node where
  key : Key
  proc : Procedure
  evidence : Evidence
  edges : List (Relocation × Dest)
  deriving Inhabited

private def visit (files : Array UnitFile) (table : Definitions) (k : Key) : Option Node := do
  let u ← files[k.1]?
  let p ← u.procs[k.2]?
  let e ← Evidence.decode p.certificate
  let rt := processRuntime.size
  guard (p.validRelocs .x64 (rt + u.imports.size + u.procs.size))
  let edges ← p.reloc.mapM fun r => do
    if r.slot < rt then return (r,Sum.inl r.slot)
    let i := r.slot - rt
    if let some s := u.imports[i]? then return (r,Sum.inr (← resolve table s))
    return (r,Sum.inr (k.1,i-u.imports.size))
  return ⟨k,p,e,edges⟩

private structure Graph where
  nodes : Array Node
  indices : Std.HashMap Key Nat
  helpers : List Nat

/-- Resolve one frontier at a time. Publish new vertices in relocation
order so neither input ordering nor worker scheduling changes layout. -/
private def reachable (files : Array UnitFile) (table : Definitions) (root : Key) : Option Graph := do
  let mut ids : Std.HashMap Key Nat := ({} : Std.HashMap Key Nat).insert root 0
  let mut seen : Std.HashSet Nat := {}
  let mut nodes := #[]
  let mut helpers := []
  let mut pending := [root]
  for _ in [:files.foldl (fun n u => n + u.procs.size) 0] do
    if pending.isEmpty then break
    let layer := stripedMap (min 4 pending.length) (visit files table) pending
    pending := []
    for row in layer do
      let some node := row | none
      let mi := node.key.1
      if !seen.contains mi then
        -- A fully inlined edge may have no machine relocation left.
        for s in (← files[mi]?).imports do
          unless s.unfoldingHash.isEmpty do let _ ← resolve table s
        seen := seen.insert mi
      nodes := nodes.push node
      for (_,edge) in node.edges do
        match edge with
        | .inl i => helpers := i :: helpers
        | .inr key =>
          if !ids.contains key then
            ids := ids.insert key ids.size
            pending := key :: pending
    pending := pending.reverse
  guard (pending.isEmpty && nodes.size == ids.size)
  return ⟨nodes,ids,helpers⟩

private structure Prefix where
  slice : Opt.RuntimeSlice
  text : ByteArray
  witness : X64.X64ModWitness
  port : Option (Nat × List UInt8)

/-- Link only transitive helper dependencies. The process port has
handwritten text, which the separate process checker verifies verbatim. -/
private def runtime (helpers : List Nat) (arity : Nat) (io : Bool) : Option Prefix := do
  let extra := if io then [runtimeProcessIdx,ArrayLayout.alloc,ArrayLayout.prepare,procAllocIdx]
    else if arity == 0 then [] else [NumLayout.index .add,NumLayout.index .mul]
  let roots := (procDropLazyIdx :: procDrainDropsIdx :: extra).map UInt16.toNat ++ helpers
  let fs := if io then processRuntime else runtimeFuncs
  let src : SinterModule := {funcs := fs, entryFunc := procDropLazyIdx}
  let p ← Opt.pruneUnreachableRuntime fs.size roots src
  if io then
    let i ← p.relocate? runtimeProcessIdx.toNat
    let port ← NativePorts.X64Asm.linuxPort
    if h : checkModuleWf p.ir then
      let (text,w) ← X64.emitProcessX64 p.ir h port i
      return ⟨p,text,w,some (i,port)⟩
    else none
  let image ← runtimeCache.x64 p false
  return ⟨p,image.buf.bytes,⟨image.funcs,image.buf.obs⟩,none⟩

private def newIndex (g : Graph) (rt : Opt.RuntimeSlice) : Dest → Option Nat
  | .inl i => rt.relocate? i
  | .inr k => (g.indices[k]?).map (rt.rtCount + ·)

private structure Placed where
  fn : SinterFunc
  fixups : Array Fixup
  witness : X64.X64FuncWitness
  obs : Array ObserveEntry

/-- Attach the builder's decode certificate to the relocated slab. The
object owns its extension words and count, so retain those fields even
for noncanonical inputs that need the ordinary byte decoder. -/
private def relocatedFunc (f : SinterFunc) (slots : List SinterSlot) : SinterFunc :=
  let ss := slots.toArray
  let bytes := SinterFunc.encodeOps slots
  let decoded : SinterFunc.Decode f.numOps bytes f.opExt :=
    if h : ss.size.toUInt32 = f.numOps ∧ SinterSlot.extensions ss = f.opExt then
      h.1 ▸ SinterFunc.fromSlots ss bytes f.opExt (by simp [ss,bytes]) h.2
    else .raw
  {f with opsSlab := bytes, decoded}

/-- Relocate the *witness* independently of the code. Missing call slots
are errors, including an SSA call with a deleted machine relocation. -/
private def place (g : Graph) (rt : Opt.RuntimeSlice) (piece : Node × Nat) : Option Placed := do
  let (node,pc) := piece
  let e := node.evidence
  let f := e.fn
  let mut map : Std.HashMap Nat UInt16 := {}
  let mut fixes := #[]
  for (r,dest) in node.edges do
    let i ← newIndex g rt dest
    map := map.insert r.slot i.toUInt16
    fixes := fixes.push (Fixup.mk (pc+r.offset) (.func i) .rel32)
  let slots ← f.decodeAllSlots
  let relocated ← slots.mapM fun op => do
    match op with
    | .call _ _ _ id .. | .tailCall id .. =>
      let j ← map[id.toNat]?
      return Opt.RuntimeSlice.rename (fun _ => j) op
    | _ => return op
  let fn := relocatedFunc f relocated
  let w : X64.X64FuncWitness := ⟨e.plan,pc,e.blocks.map (pc + ·),e.flags⟩
  let order := Opt.CodeLayout.checked f.blocks.size f.nativeOrder
  let obs ← ((placedObservations e.plan order).zip e.points).mapM fun ((id,b,i,regs),off) => do
    guard (off ≤ node.proc.text.size && pc + off < 2^32)
    return ObserveEntry.mk id b i (pc+off).toUInt32
      (regs.toArray.map fun (r,l) => (r,X64.physical e.plan l))
  return ⟨fn,fixes,w,obs.toArray⟩

/-- Exact displacements are read back from final code. -/
structure Call where
  field : Nat
  target : Nat

def Call.valid (code : ByteArray) (c : Call) : Bool :=
  c.field + 4 ≤ code.size && c.target < code.size &&
  (c.field : Int) + 4 + (CodeBuf.readU32LE code c.field).toInt32.toInt == c.target

structure Image where
  ir : SinterModule
  code : ByteArray
  witness : X64.X64ModWitness
  port : Option (Nat × List UInt8)
  calls : List Call
  launch : Launch
  elf : ByteArray

private def launchFor (pre : Prefix) (arity : Nat) (out : Output) : Option Launch := do
  let pc := fun (i : UInt16) => do
    let j ← pre.slice.relocate? i.toNat
    return (← pre.witness.funcs[j]?).entryOff
  let drop ← pc procDropLazyIdx
  let drain ← pc procDrainDropsIdx
  let entry := pre.text.size
  if out.isIO then
    let process := some (ProcessLayout.mk (← pc runtimeProcessIdx) (← pc ArrayLayout.alloc)
      (← pc ArrayLayout.prepare) (← pc procAllocIdx))
    return {arity,output := out,entry,drop,drain,add := 0,mul := 0,process}
  let add ← if arity == 0 then some 0 else pc (NumLayout.index .add)
  let mul ← if arity == 0 then some 0 else pc (NumLayout.index .mul)
  return {arity,output := out,entry,drop,drain,add,mul}

private def assemble (entryABI : EntryABI) (files : Array UnitFile) (entry : KName) :
    Option Image := do
  let table ← definitions files
  let (root,h) ← table[entry]?
  let (arity,out) ← entryABI h.ty
  let g ← reachable files table root
  let pre ← runtime g.helpers arity out.isIO
  let rt := pre.slice
  guard (rt.rtCount + g.nodes.size ≤ 65535)
  let mut bytes := pre.text
  let mut pieces := #[]
  for n in g.nodes do
    pieces := pieces.push (n,bytes.size)
    bytes := bytes ++ n.proc.text
  let mut fs := rt.ir.funcs
  let mut ws := pre.witness.funcs
  let mut obs := pre.witness.observeTable
  let mut fixes := #[]
  for placed in stripedMap (min 4 pieces.size) (place g rt) pieces.toList do
    let some p := placed | none
    fs := fs.push p.fn
    ws := ws.push p.witness
    obs := obs ++ p.obs
    fixes := fixes ++ p.fixups
  -- The same arity checked at the import site must hold at the definition.
  for (k,exported) in table.toList.map Prod.snd do
    if let some i := g.indices[k]? then
      let fn ← fs[rt.rtCount+i]?
      guard (fn.arity.toNat == exported.decl.params.length && fn.retTy == .i64)
  guard ((← fs[rt.rtCount]?).arity.toNat == arity)
  let targets := ws.map (·.entryOff)
  let code := (← CodeBuf.resolve ⟨bytes,fixes,#[]⟩ targets #[]).bytes
  let calls ← fixes.toList.mapM fun f => do
    let .func idx := f.target | none
    return Call.mk f.offset (← targets[idx]?)
  let launch ← launchFor pre arity out
  let elf ← writeStandaloneElf64Exe launch code
  return ⟨{funcs := fs,entryFunc := rt.rtCount.toUInt16},code,⟨ws,obs⟩,pre.port,calls,launch,elf⟩

def Image.native (i : Image) : Bool :=
  match i.port with
  | none => checkNativeModuleX64Parallel 4 i.ir i.code i.witness
  | some (slot,port) =>
    if h : checkModuleWf i.ir then ParallelProcess.checkX64 4 i.ir h slot port i.code i.witness
    else false

-- The process path needs a proof of well-formedness for the relocated
-- module. Use the same parallel array checker as compile-olean.
private def Image.replay (i : Image) : Bool :=
  match i.port with
  | none => checkNativeModuleX64Parallel 4 i.ir i.code i.witness
  | some (slot,port) =>
    if h : ParallelProcess.wellFormed 4 i.ir then
      let wf := (ParallelProcess.wellFormed_eq 4 i.ir).symm.trans h
      ParallelProcess.checkX64 4 i.ir wf slot port i.code i.witness
    else false

private theorem Image.replay_eq (i : Image) : i.replay = i.native := by
  unfold replay native
  split
  · rfl
  · by_cases h : checkModuleWf i.ir = true <;> simp [ParallelProcess.wellFormed_eq, h]

def Image.valid (i : Image) : Bool :=
  i.replay && i.calls.all (Call.valid i.code) &&
  i.witness.funcs.toList.all (·.entryOff < i.code.size) && checkLaunch i.launch i.code i.elf

def linkMods (entryABI : EntryABI) (inputs : List ByteArray) (entry : KName) : Option Image :=
  (do
    let files ← (stripedMap (min 4 inputs.length) loadUnit inputs).mapM id
    assemble entryABI files.toArray entry).filter Image.valid

theorem linkMods_certified {abi inputs entry i} (h : linkMods abi inputs entry = some i) :
    i.native = true ∧ checkStandaloneElf64Exe i.elf = true ∧
    i.elf.extract codeOff i.elf.size = i.code ∧
    (∀ off ∈ i.launch.targets, base + codeOff + off < base + i.elf.size ∧
      base + codeOff + off < 2^32) ∧
    (∀ f ∈ i.witness.funcs.toList, f.entryOff < i.code.size) ∧
    ∀ c ∈ i.calls, c.field + 4 ≤ i.code.size ∧ c.target < i.code.size ∧
      (c.field : Int) + 4 + (CodeBuf.readU32LE i.code c.field).toInt32.toInt = c.target := by
  have valid := (Option.filter_eq_some_iff.mp h).2
  simp only [Image.valid,Image.replay_eq,Bool.and_eq_true,List.all_eq_true,Call.valid,
    decide_eq_true_eq,beq_iff_eq,and_assoc] at valid
  obtain ⟨native,calls,targets,launch⟩ := valid
  obtain ⟨hdr,_,text,bounds,_⟩ := checkLaunch_sound _ _ _ launch
  exact ⟨native,hdr,text,bounds,targets,calls⟩

private structure Options where
  files : List String := []
  deps : List String := []
  output : Option String := none
  entry : Option String := none
  thin : Bool := false
  isa : ISA := .x64
  inDeps : Bool := false
  bundle : Option String := none
  partialOK : Bool := false

private def parse (link : Bool) : List String → Options → Option Options
  | [], o => some {o with files := o.files.reverse, deps := o.deps.reverse}
  | "-o" :: p :: xs, o =>
    if o.output.isSome || p.startsWith "-" then none else parse link xs {o with output := some p}
  | "--entry" :: n :: xs, o =>
    if n.startsWith "-" || o.entry.isSome then none else parse link xs {o with entry := some n}
  | "--bundle" :: p :: xs, o =>
    if link || p.startsWith "-" || o.bundle.isSome then none else parse link xs {o with bundle := some p}
  | "--allow-partial" :: xs, o =>
    if link then none else parse link xs {o with partialOK := true}
  | "--target" :: t :: xs, o => do
    guard (!link)
    let isa ← match t with
      | "x86_64" => some ISA.x64
      | "arm64" => some ISA.arm64
      | _ => none
    parse link xs {o with isa}
  | "--thinlto" :: xs, o => if link then none else parse link xs {o with thin := true}
  | "--deps" :: d :: xs, o =>
    if link || d.startsWith "-" then none
    else parse link xs {o with deps := d :: o.deps,inDeps := true}
  | p :: xs, o =>
    if p.startsWith "-" then none
    else if o.inDeps then parse link xs {o with deps := p :: o.deps}
    else parse link xs {o with files := p :: o.files}

-- Read only enough of an object to decode the independently sealed
-- prefix. A detached .rmeta needs no sibling file.
private def loadHeader (path : String) : IO Interface :=
  IO.FS.withFile path .read fun handle => do
    let bad := IO.userError s!"invalid SINTMOD1 interface {path}"
    let pre ← handle.read 24
    let some n := interfaceSize pre | throw bad
    unless pre.size ≤ n && n ≤ (← (System.FilePath.mk path).metadata).byteSize.toNat do throw bad
    let b := pre ++ (← handle.read (n - pre.size).toUSize)
    let some i := readInterface b | throw bad
    return i

private def compileFile (discover : List DecodedConstVal → List KName) (abi : EntryABI)
    (name : String → KName) (src output : String) (opts : Options) (quiet : Bool) : IO Unit := do
  unless output.endsWith ".sinter.o" do throw (IO.userError "expected -o <Mod.sinter.o>")
  let sidecar := (output.dropEnd 1).toString ++ "rmeta"
  if opts.deps.contains output || opts.deps.contains sidecar then
    throw (IO.userError "output would overwrite an input interface")
  if opts.bundle == some output || opts.bundle == some sidecar then
    throw (IO.userError "output would overwrite the bundle manifest")
  let deps ← opts.deps.mapM loadHeader
  let input ← cursorInput src false
  let .ok defs := Cursor.discover input | throw (IO.userError s!"cannot read module {src}")
  let entries := discover defs
  let o ← match opts.bundle, opts.entry with
    | some manifest, some entry => do
      let root := name entry
      unless entries.contains root do throw (IO.userError "entry not exported by source module")
      let libs := (← IO.FS.lines manifest).toList.filter (!·.isEmpty)
      unless libs.all (·.endsWith ".olean") && !libs.contains src do
        throw (IO.userError "expected upstream .olean paths")
      let (cone,tags) ← compileCone (← IO.mkRef {}) {enabled := some false,workers := 4}
        (libs ++ [src]) [] [root] #[] (some (src,input))
      unless tags.isEmpty do throw (IO.userError "bundle contains contracts requiring whole-program checks")
      IO.ofExcept (compileBundle opts.isa cone.kenv cone.operational root abi opts.partialOK)
    | _, _ => do
      if entries.isEmpty then throw (IO.userError "no exportable definitions")
      let (cone,tags) ← compileCone (← IO.mkRef {}) {} [src] [] entries #[] (some (src,input))
      unless tags.isEmpty do throw (IO.userError "module contains contracts requiring whole-program checks")
      IO.ofExcept (compileModule opts.isa opts.thin deps cone.kenv cone.operational entries abi)
  let bytes := if opts.bundle.isSome then encodeClosed o.interface o.procedures else encodeModuleObject o
  IO.FS.writeBinFile output bytes
  IO.FS.writeBinFile sidecar o.interface.encode
  unless quiet do IO.println s!"SINTMOD1 {output} ({o.interface.exports.length} exports, {o.procedures.length} procedures, {bytes.size} B)"

def cli (link : Bool) (args : List String) (discover : List DecodedConstVal → List KName)
    (abi : EntryABI) (name : String → KName) (save : String → ByteArray → IO Unit) (quiet := false) :
    IO UInt32 := do
  let usage := if link then "sinterc link-mods <files.sinter.o ...> --entry <Decl> -o <app>"
    else "sinterc compile-mod <Mod.olean> [--deps <interfaces ...> [--thinlto] | --bundle <manifest> --entry <Decl> [--allow-partial]] [--target x86_64|arm64] -o <Mod.sinter.o>"
  if !quiet && (args == ["--help"] || args == ["-h"]) then IO.println usage; return 0
  let some opts := parse link args {} | IO.eprintln usage; return 2
  let some out := opts.output | IO.eprintln usage; return 2
  if opts.files.isEmpty || opts.files.contains out then IO.eprintln usage; return 2
  try
    if link then
      let some entry := opts.entry | IO.eprintln usage; return 2
      let inputs ← opts.files.mapM fun (path : String) => IO.FS.readBinFile path
      let some i := linkMods abi inputs (name entry) | do
        IO.eprintln s!"sinterc: link failed for {entry} (invalid object, missing or incompatible symbol, stale unfolding, or failed native replay)"
        return 1
      save out i.elf
      unless quiet do IO.println s!"LINKED {out} ({i.elf.size} B, static x86-64, {i.ir.funcs.size} procedures, {i.calls.length} relocations)"
    else
      let [src] := opts.files | IO.eprintln usage; return 2
      if opts.bundle.isSome != opts.entry.isSome || (opts.partialOK && opts.bundle.isNone) ||
          (opts.bundle.isSome && (opts.thin || !opts.deps.isEmpty)) then
        IO.eprintln usage; return 2
      compileFile discover abi name src out opts quiet
    return 0
  catch e =>
    IO.eprintln s!"sinterc: {e}"
    return 1

end Sinter.Object.ThinLink
