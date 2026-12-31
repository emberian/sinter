/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.SelfHostCompiler
import Sinter.Backend.DeclCache
import Sinter.Foundry.GlassBox
import Sinter.Cert.ParallelProcess
import Sinter.Cert.ReplayPlans
import Sinter.Object.DarwinPort

/-! Single-process profiling with optional parallel certificate replay.
Cursor reads alternate with demand decisions. Keep their clocks disjoint.
Reconstruct each caller's edges with resolved headers and a fresh visited
set so a shared expression cannot hide a shorter path from another root. -/
set_option autoImplicit false
namespace Sinter.Foundry.ConeXray
open Sinter.Ir Sinter.Backend Sinter.Frontend Sinter.Frontend.OleanPlugin
open Sinter.Perceus Sinter.Runtime Sinter.Cert GlassBox.Json

private structure Stage where
  name : String
  ns : Nat
  decls : Nat
  funcs : Nat
  ops : Nat
  bytes : Nat
  rss : Option Nat := none
  peak : Option Nat := none

private def Stage.json (s : Stage) :=
  obj [("name",quote s.name),("ns",toString s.ns),("us",toString (s.ns / 1000)),
       ("declarations",toString s.decls),("functions",toString s.funcs),("ops",toString s.ops),
       ("bytes",toString s.bytes),("rssKiB",opt s.rss),("vmHwmKiB",opt s.peak)]

private def memory (s : Stage) : IO Stage := do
  if !System.Platform.isLinux then return s
  try
    let lines ← IO.FS.lines "/proc/self/status"
    let field := fun (key : String) => lines.findSome? fun line =>
      if line.startsWith key then
        ((line.drop key.length).toString.trimAscii.toString.takeWhile Char.isDigit).toString.toNat?
      else none
    return {s with rss := field "VmRSS:", peak := field "VmHWM:"}
  catch _ => return s

private abbrev Stages := IO.Ref (Array Stage)

private def record (out : Stages) (name : String) (ns decls : Nat)
    (funcs := 0) (ops := 0) (bytes := 0) : IO Unit := do
  let stage ← memory {name,ns,decls,funcs,ops,bytes}
  out.modify (·.push stage)

-- Force the result across an IO boundary, even if the consumer only
-- inspects a field after taking a memory sample.
@[noinline] private def measure {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let x := f ()
  let stop ← IO.monoNanosNow
  return (x,stop-start)

private structure ReadRow where
  slot : Cursor.Slot
  proofBody : Bool
  dc : DecodedConstant
  plans : List ConePrune.Plan
  ns : Nat

private structure Trace where
  last : Nat := 0
  readNs : Nat := 0
  pruneNs : Nat := 0
  rows : Array ReadRow := #[]
  headers : Std.HashMap KName ConePrune.Header := {}

private def observer (ref : IO.Ref Trace) : Cursor.Observer (ExceptT OleanDecodeError IO) where
  beforeRead := do
    let now ← IO.monoNanosNow
    ref.modify fun t => {t with pruneNs := t.pruneNs + (now - t.last), last := now}
  afterRead := fun slot _ proofBody dc plans => do
    let now ← IO.monoNanosNow
    ref.modify fun t =>
      let ns := now - t.last
      {t with readNs := t.readNs + ns, rows := t.rows.push ⟨slot,proofBody,dc,plans,ns⟩}
    let last ← IO.monoNanosNow
    ref.modify fun t => {t with last}
  complete := fun w => do
    let now ← IO.monoNanosNow
    ref.modify fun t => {t with headers := w.headers, pruneNs := t.pruneNs + (now-t.last), last := now}

private abbrev Names := Std.HashMap KName Unit
private abbrev Edges := Std.HashMap KName (List KName)

private structure Cluster where
  file : String
  count : Nat
  ns : Nat
  path : List KName

private def Cluster.json (c : Cluster) :=
  obj [("module",quote c.file),("declarations",toString c.count),("decodeUs",toString (c.ns/1000)),
       ("path",arr (c.path.map (quote ∘ KName.toString)))]

private structure Diagnosis where
  clusters : List Cluster := []
  polymorphic : Std.HashMap String Unit := {}
  prop : Nat := 0
  cold : Nat := 0
  edges : Nat := 0

private def moduleName (file : String) : String :=
  let path := ((file.splitOn "/lib/lean/").getLast?.getD file).dropSuffix ".olean"
  let parts := path.toString.splitOn "/"
  let tail := parts.dropWhile fun p => p != "Std" && p != "Init"
  if tail.isEmpty then parts.getLast?.getD file else String.intercalate "." tail

/-- BFS uses a reversed, shared list for each path. Mark on insertion,
including all roots before walking the first of them. -/
private def shortest (roots : List KName) (edges : Edges) (edgeCount : Nat) :
    Std.HashMap KName (Nat × List KName) := Id.run do
  let mut paths : Std.HashMap KName (Nat × List KName) := {}
  let mut queue := roots.toArray
  for r in roots do paths := paths.insert r (1,[r])
  for i in [:roots.length + edgeCount] do
    let some p := queue[i]? | break
    let (depth,path) := paths.getD p (0,[])
    for n in edges.getD p [] do
      unless paths.contains n do
        paths := paths.insert n (depth+1,n :: path)
        queue := queue.push n
  return paths

private def poly (d : DecodedConstVal) : Bool :=
  !d.levelParams.isEmpty || (binderTypes d.type).any fun t =>
    isTypeOrMotiveFormer t && !codomainIsAlwaysSortZero t

/-- Count distinct indexed names immediately behind closed gates. Exclude
names demanded elsewhere, including via proof audit. A reference under
both kinds of gate is attributed to the cold wrapper first. -/
private def diagnose (forest : OleanForest) (files : Array String) (roots : List KName)
    (t : Trace) : Diagnosis := Id.run do
  let mut graph : Edges := forest.edges
  let mut seen : Names := {}
  let mut prop : Names := {}
  let mut cold : Names := {}
  let mut polymorphic : Std.HashMap String Unit := {}
  let mut totals : Std.HashMap Nat (Nat × Nat) := {}
  let mut members : Std.HashMap (Nat × KName) Unit := {}
  for r in t.rows do
    let i := r.slot.fileIdx.toNat
    let some f := forest.files[i]? | continue
    let n := r.dc.name
    seen := seen.insert n ()
    let (count,ns) := totals.getD i (0,0)
    let fresh := !members.contains (i,n)
    if fresh then members := members.insert (i,n) ()
    totals := totals.insert i (if fresh then count+1 else count,ns + r.ns)
    match r.dc with
    | .defnInfo d .. | .opaqueInfo d .. =>
      if poly d then polymorphic := polymorphic.insert d.name.toString ()
    | _ => pure ()
    -- Registering the same header again here copies the entire shared
    -- map once per declaration. Only the caller's visit state is local.
    let initial : ConePrune.Walk := {headers := t.headers}
    let isCold := t.headers[n]?.any fun h => h.cold && h.mask.size > 3
    let refs := (r.dc.visitRefs r.plans i (fun _ => false) initial isCold).1
    let all := (r.plans.foldl (fun w p => ConePrune.audit i p w) ({} : ConePrune.Walk)).refs
    let uncold := if isCold then
      (r.dc.visitRefs r.plans i (fun _ => false) initial false).1 else refs
    for dep in all do prop := prop.insert dep ()
    if isCold then
      for dep in uncold do cold := cold.insert dep ()
    let audited := if r.proofBody then (r.dc.auditRefs r.plans i {}).1 else []
    let mut ds := refs ++ audited ++ blockMembers f.names.count r.dc
    if r.slot.ctorTag == 1 || r.slot.ctorTag == 3 then ds := .str n "_unsafe_rec" :: ds
    if let some impl := n.loweringDependency? then ds := impl :: ds
    graph := graph.insert n (ds ++ graph.getD n [])
  let removed := fun n => !seen.contains n && match forest.lookup n with
    | .ok (_::_) => true
    | _ => false
  let coldCount := cold.fold (fun k n _ => if removed n then k+1 else k) 0
  let propCount := prop.fold (fun k n _ => if !cold.contains n && removed n then k+1 else k) 0
  let edgeCount := graph.fold (fun k _ ds => k + ds.length) 0
  let paths := shortest roots graph edgeCount
  let mut best : Std.HashMap Nat (Nat × List KName) := {}
  for ((i,n),_) in members do
    let some (depth,path) := paths[n]? | continue
    if let some (d,prev) := best[i]? then
      if depth > d || (depth == d && n.toString ≥ (prev.headD n).toString) then continue
    best := best.insert i (depth,path)
  let mut clusters := []
  for (i,(count,ns)) in totals do
    let some (_,path) := best[i]? | continue
    clusters := Cluster.mk (moduleName files[i]!) count ns path.reverse :: clusters
  let sorted := clusters.mergeSort fun a b =>
    a.count > b.count || (a.count == b.count && a.file ≤ b.file)
  let libs := sorted.filter fun c => c.file.startsWith "Init." || c.file.startsWith "Std."
  return {
    clusters := (if libs.isEmpty then sorted else libs).take 15, polymorphic
    prop := propCount, cold := coldCount, edges := edgeCount}

private def readCone (out : Stages) (paths : List String) (entries : List (String × KName))
    (discover : List DecodedConstVal → List KName) :
    IO (DecodedCone × List (String × KName) × Diagnosis) := do
  let start ← IO.monoNanosNow
  let mut bins := #[]
  let mut bytes := 0
  for path in paths do
    let src ← cursorInput path false
    bytes := src.siblings.foldl (fun n b => n+b.size) (bytes+src.bin.size)
    bins := bins.push src
  let entries ← if entries.isEmpty then do
      let some last := bins.back? | throw (IO.userError "missing input")
      let defs ← IO.ofExcept ((Cursor.discover last).mapError (·.describe))
      pure ((discover defs).map fun n => (mangleLeanSymbol n,n))
    else pure entries
  let roots := entries.map Prod.snd
  let forest ← IO.ofExcept ((OleanForest.build bins true).mapError (·.describe))
  let ready ← IO.monoNanosNow
  record out "CursorIndex" (ready-start) forest.constDir.rows.size 0 paths.length bytes
  let trace ← IO.mkRef ({last := ← IO.monoNanosNow} : Trace)
  let result ← (pullObservedCone (observer trace) forest roots true).run
  let stop ← IO.monoNanosNow
  let cone ← IO.ofExcept (result.mapError (·.describe))
  let t ← trace.get
  record out "CursorDecode" t.readNs cone.decoded 0 t.rows.size
  record out "ConePrune" t.pruneNs cone.kenv.decls.length 0 t.headers.size
  record out "Merge" (stop-t.last) cone.kenv.decls.length
  let (details,ns) ← measure fun _ => diagnose forest paths.toArray roots t
  record out "DemandAnalysis" ns cone.decoded 0 details.edges
  return (cone,entries,details)

mutual
private def anfOps : AnfExp → Nat
  | .jp _ _ a b | .ifScalar _ a b => 1 + anfOps a + anfOps b
  | .letVal _ _ k _ | .dup _ k | .drop _ k | .dropReuse _ k | .reset _ _ _ _ k => 1 + anfOps k
  | .cases _ as d => 1 + altOps as + (match d with | none => 0 | some k => anfOps k)
  | _ => 1
private def altOps : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ _ e :: as => anfOps e + altOps as
end

private def anfCount (m : List AnfFunDecl) := m.foldl (fun n f => n + anfOps f.body) 0
private def slots (m : SinterModule) := m.funcs.foldl (fun n f => n + f.numOps.toNat) 0
private def slabBytes (m : SinterModule) :=
  m.funcs.foldl (fun n f => n + f.opsSlab.size + f.argsSlab.size + 8 * f.opExt.size) 0

private structure Workers where
  result : AnfModule × Frontend.Specialize.Exports
  sources : List String

/-- Capture the actual bundle keys before inlining. A declaration can
already have multiple erasure slots with the same kernel name. -/
private def workers (m : AnfModule) (es : Frontend.Specialize.Exports) : Workers :=
  let input := specConstr (upliftLists m)
  let (bundle,names) := Frontend.Specialize.selectBundle input es {}
  let output := inlineSmallFuncs (tailModMonoid (UnboxContify.unboxContify bundle.out))
  let sources := input.funcs.toArray
  let labels := if bundle.keys.isEmpty then input.funcs.map (·.name) else
    bundle.keys.filterMap fun k => sources[k.fn]?.map (·.name)
  ⟨(Frontend.Specialize.finish output {}, names), labels⟩

private theorem workers_eq (m : AnfModule) (es : Frontend.Specialize.Exports) :
    (workers m es).result = Frontend.Specialize.optimizeEntries m es := by rfl

private def fanout (d : Diagnosis) (ws : Workers) : List (String × Nat) := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  for source in ws.sources do
    let n := if source.startsWith "$sc_" && !d.polymorphic.contains source then
      (source.drop 4).toString else source
    if d.polymorphic.contains n then counts := counts.insert n (counts.getD n 0 + 1)
  return (counts.toList.mergeSort fun a b =>
    a.2 > b.2 || (a.2 == b.2 && a.1 ≤ b.1)).take 15

private structure Procedure where
  name : String
  index : Nat
  runtime : Bool
  ops : Nat
  xBytes : Nat
  aBytes : Nat
  allocNs : Nat
  xNs : Nat
  aNs : Nat

private def Procedure.bytes (p : Procedure) := p.xBytes + p.aBytes
private def Procedure.ns (p : Procedure) := p.allocNs + p.xNs + p.aNs

private def Procedure.json (p : Procedure) :=
  obj [("name",quote p.name),("index",toString p.index),("runtime",toString p.runtime),
       ("ops",toString p.ops),("x86_64Bytes",toString p.xBytes),("arm64Bytes",toString p.aBytes),
       ("bytes",toString p.bytes),("regAllocNs",toString p.allocNs),
       ("x86_64Ns",toString p.xNs),("arm64Ns",toString p.aNs),
       ("compileNs",toString p.ns),("compileUs",toString (p.ns/1000))]

private structure Native where
  xBytes : Nat
  aBytes : Nat
  largest : List Procedure
  slowest : List Procedure

private def spillBytes (p : AllocPlan) := 8 * p.numSpills.toNat + 16 * p.numSpill128.toNat

private structure Ports where
  index : Nat
  linux : List UInt8
  darwin : List UInt8

private def native (jobs : Nat) (out : Stages) (p : HeapProgram) (policy : FoldPolicy) (decls : Nat)
    (ports : Option Ports) : IO Native := do
  let m := p.ir
  let count := m.funcs.size
  let ops := slots m
  let start ← IO.monoNanosNow
  let data := prepareReplay m
  let .isTrue valid := (inferInstance : Decidable (data.wf = true))
    | throw (IO.userError "invalid SSA")
  have wf := data.wf_eq.symm.trans valid
  let some decoded := data.rows.mapM (fun row => row.2.native)
    | throw (IO.userError "unsupported native slot")
  record out "NativePrepare" ((← IO.monoNanosNow)-start) decls count ops (slabBytes m)
  let xPlans := Replay.forX64 m data wf 0 true
  let aPlans := Replay.forArm64 m data wf 0
  let mut plans := #[]
  let mut spills := 0
  let mut allocNs := 0
  for i in [:count] do
    let ((some x,some a),elapsed) ← measure (fun _ =>
      (Replay.supplied xPlans i,Replay.supplied aPlans i))
      | throw (IO.userError "missing native plan")
    spills := spills + spillBytes x + spillBytes a
    allocNs := allocNs + elapsed
    plans := plans.push (x,a,elapsed)
  record out "RegAlloc" allocNs decls count ops spills
  let mut xs := #[]
  let mut xt := #[]
  let mut xNs := 0
  for f in m.funcs, d in decoded, (x,_,_) in plans, i in [:count] do
    let (some t,elapsed) ← measure (fun _ =>
      match ports with
      | some port => if i == port.index then X64.portTemplate true m f d port.linux x
        else X64.plannedTemplate true m f d x
      | none => X64.plannedTemplate true m f d x)
      | throw (IO.userError s!"X64 emission failed for {f.name}")
    xs := xs.push t
    xt := xt.push elapsed
    xNs := xNs + elapsed
  let (some (xb,xw),xLink) ← measure fun _ => DeclCache.linkPlannedX64 m policy xs
    | throw (IO.userError "X64 link failed")
  record out "X64" (xNs+xLink) decls count ops xb.size
  let mut arms := #[]
  let mut atimes := #[]
  let mut aNs := 0
  for f in m.funcs, d in decoded, (_,a,_) in plans, i in [:count] do
    let (some t,elapsed) ← measure (fun _ =>
      match ports with
      | some port => if i == port.index then Arm64.portTemplate false m f d port.darwin a
        else Arm64.plannedTemplate false m f d a
      | none => Arm64.plannedTemplate true m f d a)
      | throw (IO.userError s!"Arm64 emission failed for {f.name}")
    arms := arms.push t
    atimes := atimes.push elapsed
    aNs := aNs + elapsed
  let (some (ab,aw),aLink) ← measure fun _ => DeclCache.linkPlannedArm64 m policy arms ports.isNone
    | throw (IO.userError "Arm64 link failed")
  record out "Arm64" (aNs+aLink) decls count ops ab.size
  let (ok,replayNs) ← measure fun _ =>
    match ports with
    | none =>
      checkHeapX64Rows p data wf xb xw (fun _ =>
        Replay.collectWith jobs count (Replay.plannedX64 m data true xw xPlans)) &&
      checkHeapArm64Rows p data wf ab aw (fun _ =>
        Replay.collectWith jobs count (Replay.plannedArm64 m data true aw aPlans))
    | some port => ParallelProcess.checkHeap jobs p wf port.index port.linux xb xw &&
        ParallelProcess.checkArm64 jobs m wf port.index port.darwin ab aw
  unless ok do throw (IO.userError "native certificate replay failed")
  record out "Replay" replayNs decls count ops (xb.size + ab.size)
  let xSizes := Object.DebugSym.procedures m (xw.funcs.map (·.entryOff)) xb.size
  let aSizes := Object.DebugSym.procedures m (aw.funcs.map (·.entryOff)) ab.size
  let mut rows : List Procedure := []
  for i in [:count] do
    let f := m.funcs[i]!
    rows := ⟨f.name,i,i < policy.fixed,f.numOps.toNat,xSizes[i]!.2.2.toNat,aSizes[i]!.2.2.toNat,
      plans[i]!.2.2, xt[i]!,atimes[i]!⟩ :: rows
  return ⟨xb.size, ab.size, (rows.mergeSort (fun x y => x.bytes ≥ y.bytes)).take 15,
    (rows.mergeSort (fun x y => x.ns ≥ y.ns)).take 15⟩

private theorem indexed {env : KEnv} {ops : OperationalBodies} {allowPartial auto process : Bool}
    {view : CompileEnv} {opIndex : OpLookup} {rules : List (KName × KName)}
    {entries : List (String × KName)} {fuel : Nat} {plan : Dictionary.UnitPlan}
    {anf : AnfModule} {names : Frontend.Specialize.Exports} {used : Bool}
    {next : EraseUnits} {rt : Array SinterFunc}
    (hi : Dictionary.compilerInputs env allowPartial true ops = .ok (view,opIndex,rules))
    (he : eraseRecording plan.begin view entries fuel (rt.size > runtimeTransferIdx.toNat)
      allowPartial opIndex rules process auto = .ok (anf,names,used,next)) :
    Dictionary.lowerIndexed env entries rt fuel allowPartial ops auto plan process =
      .ok (lowerUnits plan.lower plan.keep (workers anf names).result.1
        (workers anf names).result.2 used rt fuel process).1 := by
  simp only [workers_eq,Dictionary.lowerIndexed,hi,Bind.bind,Except.bind,he]
  rfl

private def frontend (out : Stages) (env : KEnv) (ops : OperationalBodies)
    (entries : List (String × KName)) (rt : Array SinterFunc) (plan : Dictionary.UnitPlan)
    (allowPartial auto process : Bool) (fuel : Nat) (details : Diagnosis) :
    IO ({a // Dictionary.lowerIndexed env entries rt fuel allowPartial ops auto plan process = .ok a} ×
      List (String × Nat) × Nat) := do
  let start ← IO.monoNanosNow
  match hi : Dictionary.compilerInputs env allowPartial true ops with
  | .error e => throw (IO.userError (reprStr e))
  | .ok (view,opIndex,rules) =>
    let n := env.decls.length
    record out "Index" ((← IO.monoNanosNow)-start) n
    let ready ← IO.monoNanosNow
    match he : eraseRecording plan.begin view entries fuel (rt.size > runtimeTransferIdx.toNat)
        allowPartial opIndex rules process auto with
    | .error e => throw (IO.userError (reprStr e))
    | .ok (anf,names,used,_next) =>
      let endErase ← IO.monoNanosNow
      record out "LeanExpr" (endErase-ready) n anf.funcs.length (anfCount anf.funcs)
      if names.isEmpty then throw (IO.userError "no computable entries in final module")
      let specStart ← IO.monoNanosNow
      let ws := workers anf names
      let specEnd ← IO.monoNanosNow
      let opt := ws.result
      record out "Specialize" (specEnd-specStart) n opt.1.funcs.length (anfCount opt.1.funcs)
      let lowerStart ← IO.monoNanosNow
      let lowered := lowerUnits plan.lower plan.keep opt.1 opt.2 used rt fuel process
      let artifact := lowered.1
      let lowerEnd ← IO.monoNanosNow
      record out "Perceus" (lowerEnd-lowerStart) n artifact.ssa.funcs.size
        (slots artifact.ssa) (slabBytes artifact.ssa)
      have compiled := indexed (plan := plan) (rt := rt) hi he
      return (⟨artifact,compiled⟩,fanout details ws,names.length)

private def backend (jobs : Nat) (out : Stages) (artifact : ExecutableArtifact) (n size : Nat)
    (roots : List Nat) (process : Bool)
    (origin : ∀ {p : Opt.RuntimeSlice}, Opt.pruneUnreachableRuntime size roots artifact.ssa = some p →
      HeapOrigin (checkedMiddleEndFrom p.rtCount p.ir)) : IO Native := do
  let linkStart ← IO.monoNanosNow
  let some linked := (Opt.pruneUnreachableRuntime size roots artifact.ssa).attach
    | throw (IO.userError "runtime link failed")
  let linkNs := (← IO.monoNanosNow) - linkStart
  let slice := linked.val
  record out "LinkRuntime" linkNs n slice.ir.funcs.size (slots slice.ir) (slabBytes slice.ir)
  let middleStart ← IO.monoNanosNow
  let m := checkedMiddleEndFrom slice.rtCount slice.ir
  let middleEnd ← IO.monoNanosNow
  record out "RegionMiddle" (middleEnd-middleStart) n m.funcs.size (slots m) (slabBytes m)
  let program : HeapProgram := ⟨m,origin linked.property⟩
  let some exported := artifact.exports.mapM (fun (e : String × Nat) => slice.relocate? e.2)
    | throw (IO.userError "missing export after runtime link")
  let ports ← if process then do
      let some i := slice.relocate? runtimeProcessIdx.toNat | throw (IO.userError "missing process port")
      let some linux := Object.NativePorts.X64Asm.linuxPortFor m i (exported.any fun e => m.funcs[e]!.arity != 0)
        | throw (IO.userError "missing Linux port")
      let some darwin := Object.NativePorts.Darwin.processPort | throw (IO.userError "missing Darwin port")
      pure (some (Ports.mk i linux darwin))
    else pure none
  native jobs out program ⟨slice.rtCount,exported⟩ n ports

private def compile (jobs : Nat) (out : Stages) (cone : DecodedCone) (entries : List (String × KName))
    (allowPartial auto process : Bool) (fuel : Nat) (details : Diagnosis) :
    IO (Native × List (String × Nat) × Nat × Nat) := do
  let n := cone.kenv.decls.length
  if process then
    let ops := if allowPartial then cone.operational else
      {cone.operational with implementedBy := [], bodies := cone.operational.bodies.filter (fun
        | .defn (.str _ "_unsafe_rec") .. => true
        | _ => false)}
    let (checked,rank,exports) ← frontend out cone.kenv ops entries processRuntime {} true false true fuel details
    let roots := [runtimeProcessIdx,ArrayLayout.alloc,ArrayLayout.prepare,procAllocIdx,
      procDropLazyIdx,procDrainDropsIdx].map UInt16.toNat
    let image ← backend jobs out checked.val n processRuntime.size roots true
      (fun h => .process (.indexed checked.property) h)
    return (image,rank,exports,anfCount checked.val.managed)
  let (checked,rank,exports) ← frontend out cone.kenv cone.operational entries runtimeFuncs {}
    allowPartial auto false fuel details
  let roots := [procAllocIdx,procDupIdx,procDropLazyIdx,procDrainDropsIdx].map UInt16.toNat
  let image ← backend jobs out checked.val n runtimeFuncs.size roots false (fun h => .indexed checked.property h)
  return (image,rank,exports,anfCount checked.val.managed)

private structure Args where
  inputs : List String := []
  entries : List (String × KName) := []
  manifest : Option String := none
  allowPartial : Bool := false
  json : Bool := false
  fuel : Nat := 512
  jobs : Option Nat := none

private def parse : List String → Args → Except String Args
  | [], a => if a.inputs.isEmpty then .error "expected at least one .olean file"
    else .ok {a with inputs := a.inputs.reverse, entries := a.entries.reverse}
  | "--json" :: xs, a => parse xs {a with json := true}
  | "--allow-partial" :: xs, a => parse xs {a with allowPartial := true}
  | "--entry" :: e :: xs, a =>
    let entry := Cli.parseEntrySpec e
    if e.startsWith "-" || entry.2 == .anonymous || entry.1.isEmpty then .error "invalid entry"
    else parse xs {a with entries := entry :: a.entries}
  | "--lib-list" :: p :: xs, a =>
    if p.startsWith "-" || a.manifest.isSome then .error "expected a single manifest"
    else parse xs {a with manifest := some p}
  | "--jobs" :: j :: xs, a =>
    if a.jobs.isSome then .error "duplicate --jobs" else
    match j.toNat? with
    | some (n+1) => parse xs {a with jobs := some (min 64 (n+1))}
    | _ => .error "expected a positive replay worker count"
  | "--fuel" :: f :: xs, a =>
    match f.toNat? with
    | none => .error "expected natural fuel"
    | some n => parse xs {a with fuel := n}
  | x :: xs, a => if x.startsWith "-" then .error s!"invalid option or missing argument {x}"
    else parse xs {a with inputs := x :: a.inputs}

private def showProcs (title : String) (rows : List Procedure) : IO Unit := do
  IO.println title
  for f in rows do
    IO.println s!"  {f.name} #{f.index}  x64={f.xBytes} B  arm64={f.aBytes} B  {f.ns/1000} µs  ops={f.ops}"

private def run (args : Args) (discover : List DecodedConstVal → List KName)
    (isProcess : KEnv → KName → Bool) : IO Unit := do
  let paths ← match args.manifest with
    | none => pure args.inputs
    | some path => do
      let libs := (← IO.FS.lines path).filter (!·.isEmpty)
      unless libs.all isToolchain do throw (IO.userError "expected absolute toolchain .olean paths")
      pure (libs.toList ++ args.inputs)
  let out ← IO.mkRef #[]
  let start ← IO.monoNanosNow
  let (cone,entries,d) ← readCone out paths args.entries discover
  let process := match entries with
    | [(_,name)] => isProcess cone.kenv name
    | _ => false
  let (image,rank,exported,rcOps) ← compile (args.jobs.getD 1) out cone entries args.allowPartial args.entries.isEmpty process args.fuel d
  let elapsed := (← IO.monoNanosNow) - start
  let stages := (← out.get).toList
  let roots := entries.map (fun e => e.2.toString)
  if args.json then
    IO.println (obj [
      ("schema",quote "sinter.cone-xray.v1"),("elapsedUs",toString (elapsed/1000)),
      ("replayJobs",toString (args.jobs.getD 1)),("process",toString process),("inputs",toString paths.length),("entries",arr (roots.map quote)),("exported",toString exported),
      ("indexed",toString cone.indexed),("demanded",toString cone.decoded),
      ("kernelDeclarations",toString cone.kenv.decls.length),("managedOps",toString rcOps),
      ("pruned",obj [("prop",toString d.prop),("coldPanic",toString d.cold),
        ("scope",quote "distinct indexed names at closed gates, excluding live names")]),
      ("stages",arr (stages.map Stage.json)),("whyDemanded",arr (d.clusters.map Cluster.json)),
      ("fanout",arr (rank.map fun (n,k) => obj [("source",quote n),("workers",toString k)])),
      ("x86_64Bytes",toString image.xBytes),("arm64Bytes",toString image.aBytes),
      ("largest",arr (image.largest.map Procedure.json)),("slowest",arr (image.slowest.map Procedure.json))])
  else
    IO.println s!"Cone X-ray   {paths.length} files   {cone.indexed} indexed   {cone.decoded} demanded   {exported} exports   {elapsed/1000} µs elapsed"
    IO.println s!"ConePrune   Prop={d.prop}   cold panic!={d.cold}   distinct excluded names at closed gates"
    IO.println "Phase  µs  declarations  functions  ops  bytes  RSS KiB  peak KiB"
    for s in stages do
      IO.println s!"{s.name}  {s.ns/1000}  {s.decls}  {s.funcs}  {s.ops}  {s.bytes}  {opt s.rss}  {opt s.peak}"
    IO.println s!"Managed ANF ops={rcOps}. Byte counts cover inputs, SSA slabs, spill slots or native text."
    IO.println "Polymorphic workers by source"
    for (n,k) in rank do IO.println s!"  {n}  1 → {k}"
    IO.println "Why demanded (shortest entry paths by module)"
    for c in d.clusters do
      IO.println s!"  {c.file}  {c.count} decls  {c.ns/1000} µs  {String.intercalate " → " (c.path.map KName.toString)}"
    showProcs "Largest procedures by combined native bytes" image.largest
    showProcs "Slowest procedures by allocation and emission time" image.slowest

def cli (args : List String) (discover : List DecodedConstVal → List KName)
    (isProcess : KEnv → KName → Bool := fun _ _ => false) : IO UInt32 := do
  match parse args {} with
  | .error msg => IO.eprintln s!"sinterc cone-xray: {msg}"; return 2
  | .ok opts =>
    try
      run opts discover isProcess
      return 0
    catch e =>
      IO.eprintln s!"sinterc cone-xray: {e}"
      return 1

end Sinter.Foundry.ConeXray
