/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.DeclCache
import Sinter.Bootstrap.SelfHostCompiler
import Sinter.Core.DeltaIndex
import Sinter.Core.ParallelScc

/-!
A resident graph has a fixed symbol table and calling convention. A unit can
read another unit's ABI, never its code. Consequently even a recursive call
can keep its original rel32 across edits. The mutable graph begins at the
separate-compilation boundary, before native region scheduling and emission.
-/
set_option autoImplicit false
namespace Sinter.Daemon
open Sinter.Backend Sinter.Ir Sinter.Frontend Sinter.Frontend.OleanPlugin
open Sinter.Perceus
open Sinter.Core.Delta (CamSummary64 hit localize write replay_row work_iff)

/-- Low bits are operation classes. High bits refine the selector by name.
A selector is a permission to run the region optimizer, never a cache key. -/
def summary (f : SinterFunc) : CamSummary64 := Id.run do
  let mut bits := hash f.name &&& 0xffffffffffff0000
  for sl in (f.decodeAllSlots.getD []) do
    bits := bits ||| match sl with
      | .const64 .. => 1
      | .alu .. | .aluImm .. => 2
      | .call .. | .tailCall .. => 4
      | .brCond .. | .brTable .. => 8
      | .sliceLoad .. => 16
      | .sliceStore .. => 32
      | .fpSimd .. => 64
      | _ => 0
  return bits

structure Layout where
  abi : SinterModule
  offsets : Array Nat
  limit : Nat

structure UnitRow where
  id : Nat
  fn : SinterFunc
  /-- A rule selects one of two native variants. Prepare the optimized
  SSA of the initial rows at load time. A replacement owns a fresh row
  and cannot inherit an optimization of the previous body. -/
  ready : Option {f : SinterFunc // f = Sinter.Core.prepareNative fn} := none

/-- Local fixups are already resolved by DeclCache. Only checked calls
and tail jumps cross slots. Unused space belongs to the allocator. -/
def link (l : Layout) (id : Nat) (buf : CodeBuf) : Option ByteArray := do
  let pc ← l.offsets[id]?
  let stop := l.offsets[id+1]?.getD l.limit
  guard (0 < buf.size && pc + buf.size ≤ stop)
  let mut out := buf
  for fix in buf.fixups do
    let .func j := fix.target | none
    let .rel32 := fix.kind | none
    guard (fix.offset + 4 ≤ buf.size)
    let d ← relative32 (pc + fix.offset + 4) (← l.offsets[j]?)
    out := out.patchU32LE fix.offset (Int32.ofInt d).toUInt32
  return out.bytes

/-- Retain the unresolved interprocedural relocations alongside the
actual bytes, so both representations are covered by cold equivalence. -/
structure NativeRow where
  stencil : CodeBuf
  bytes : ByteArray

abbrev Text := Option NativeRow
abbrev Update := Nat × Text

private def emitRow (l : Layout) (id : Nat) (f : SinterFunc) : Text := do
  let t ← DeclCache.residentX64 l.abi f
  return ⟨t,← link l id t⟩

/-- The cold compiler does not consult the prepared variant. -/
def render (l : Layout) (rules : List UInt64) (r : UnitRow) : Text :=
  emitRow l r.id (if rules.any (hit · (summary r.fn)) then Sinter.Core.prepareNative r.fn else r.fn)

private def renderReady (l : Layout) (rules : List UInt64) (r : UnitRow) : Text :=
  emitRow l r.id (if rules.any (hit · (summary r.fn)) then
    match r.ready with
    | some f => f.val
    | none => Sinter.Core.prepareNative r.fn
    else r.fn)

private theorem renderReady_eq (l : Layout) (rules : List UInt64) (r : UnitRow) :
    renderReady l rules r = render l rules r := by
  unfold renderReady render
  cases h : r.ready with
  | none => rfl
  | some f => simp only [f.property]

structure Graph where
  rows : Array UnitRow
  rules : List UInt64 := []

inductive Command where
  | patchDecl (index : Nat) (row : UnitRow)
  | addRule (mask : UInt64)

def edit (g : Graph) : Command → Graph
  | .patchDecl i r => {g with rows := g.rows.setIfInBounds i r}
  | .addRule m => {g with rules := m :: g.rules}

def compile (l : Layout) (g : Graph) := g.rows.map (render l g.rules)

structure State where
  graph : Graph
  cams : Array CamSummary64
  text : Array Text

def cold (l : Layout) (g : Graph) : State :=
  ⟨g,g.rows.map (summary ·.fn),compile l g⟩

def writes (l : Layout) (s : State) : Command → List Update
  | .patchDecl i r =>
    if i < s.graph.rows.size then [(i,render l s.graph.rules r)] else []
  | .addRule m =>
    (localize m s.cams).work.filterMap fun i =>
      s.graph.rows[i]?.map fun r => (i,renderReady l (m :: s.graph.rules) r)

/-- Return exactly the log handed to the executable publisher. -/
def step (l : Layout) (s : State) (d : Command) : State × List Update :=
  let ws := writes l s d
  let cams := match d with
    | .patchDecl i r => s.cams.setIfInBounds i (summary r.fn)
    | .addRule _ => s.cams
  (⟨edit s.graph d,cams,ws.foldl write s.text⟩,ws)

private theorem rule_mem (l : Layout) (g : Graph) (m : UInt64) (i : Nat)
    (hi : i < g.rows.size) (v : Text) :
    (i,v) ∈ writes l (cold l g) (.addRule m) ↔
      hit m (summary g.rows[i].fn) = true ∧ v = render l (m :: g.rules) g.rows[i] := by
  simp only [writes, cold, List.mem_filterMap, work_iff, renderReady_eq]
  constructor
  · rintro ⟨j,⟨hj,h⟩,eq⟩
    have hj' : j < g.rows.size := by simpa using hj
    simp only [Array.getElem?_eq_getElem hj', Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨by simpa using h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨i,⟨by simpa,by simpa using h⟩,by simp [hi]⟩

theorem step_cold (l : Layout) (g : Graph) (d : Command) :
    (step l (cold l g) d).1 = cold l (edit g d) := by
  cases d with
  | patchDecl i r =>
    by_cases hi : i < g.rows.size
    · simp [step,cold,writes,compile,edit,write,hi,Array.map_setIfInBounds]
    · simp [step,cold,writes,compile,edit,hi,Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hi)]
      exact Array.setIfInBounds_eq_of_size_le (by simpa using Nat.le_of_not_lt hi)
  | addRule m =>
    suffices h : (writes l (cold l g) (.addRule m)).foldl write (compile l g) =
        compile l (edit g (.addRule m)) by
      exact congrArg (State.mk _ (g.rows.map (summary ·.fn))) h
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < g.rows.size
    · rw [show (compile l (edit g (.addRule m)))[i]? =
        some (render l (m :: g.rules) g.rows[i]) by simp [compile,edit,hi]]
      apply replay_row _ _ _ (by simpa [compile])
      · exact fun v hv => ((rule_mem l g m i hi v).mp hv).2
      · by_cases yes : hit m (summary g.rows[i].fn) = true
        · exact Or.inr ((rule_mem l g m i hi _).mpr ⟨yes,rfl⟩)
        · left
          simp [compile,hi,render,Bool.eq_false_iff.mpr yes]
    · rw [Array.getElem?_eq_none (by simpa [compile] using Nat.le_of_not_lt hi),
          Array.getElem?_eq_none (by simpa [compile,edit] using Nat.le_of_not_lt hi)]

/-- Equality includes every relocated native byte and every CAM word.
The cold side has no mask index or cached stencils. Rejections leave the
old state untouched and therefore contribute no command to the list. -/
theorem liveDaemon_batch_equiv (l : Layout) (g : Graph) (ds : List Command) :
    ds.foldl (fun s d => (step l s d).1) (cold l g) = cold l (ds.foldl edit g) := by
  induction ds generalizing g with
  | nil => rfl
  | cons d ds ih => rw [List.foldl_cons,List.foldl_cons,step_cold,ih]

private def requireSome {α : Type} (v : Option α) (msg : String) : IO α :=
  match v with
  | some a => pure a
  | none => throw (IO.userError msg)

private def decode {α : Type} (v : Except OleanDecodeError α) : IO α :=
  match v with
  | .ok a => pure a
  | .error e => throw (IO.userError e.describe)

private def natType := KExpr.const (.mkSimple "Nat") []

private def scalarArity : KExpr → Option Nat
  | .forallE _ t b => if t == natType then (scalarArity b).map (·+1) else none
  | t => if t == natType then some 0 else none

private structure SavedEdit (l : Layout) where
  id : Nat
  fn : SinterFunc
  text : Text
  valid : text = emitRow l id fn

/-- Cache the actual rule-selected SSA. A matching selector by itself
    cannot justify reuse after another edit or rule insertion. -/
private def editText (l : Layout) (old : Option (SavedEdit l)) (id : Nat) (f : SinterFunc) :
    {t // t = emitRow l id f} := Id.run do
  if let some r := old then
    if hi : r.id = id then
      if hf : Sinter.Opt.Dce.exactFuncEq r.fn f then
        return ⟨r.text,by rw [← hi,← Sinter.Opt.Dce.exactFuncEq_eq hf]; exact r.valid⟩
  return ⟨_,rfl⟩

structure Project where
  forest : OleanForest
  view : CompileEnv
  ops : OpLookup
  rules : List (KName × KName)
  calls : LowerM.CallTable
  layout : Layout
  symbols : Std.HashMap String Nat
  components : Sinter.Core.ParallelScc.Condensation
  runtime : Nat
  traces : IO.Ref Sinter.Core.ModularSpec.DirectBank
  private edits : IO.Ref (Std.HashMap UInt64 (SavedEdit layout))

private def makeLayout (m : SinterModule) : Layout := Id.run do
  let mut pc := 0
  let mut offsets := #[]
  for f in m.funcs do
    offsets := offsets.push pc
    pc := pc + 4096 * (1 + f.numOps.toNat / 32)
  return ⟨m,offsets,pc⟩

private def edges (f : SinterFunc) : Array Nat :=
  (f.decodeAllSlots.getD []).foldl (fun a s => match s with
    | .call _ _ _ j .. | .tailCall j .. => a.push j.toNat
    | _ => a) #[]

/-- Fixed ownership and no cross-unit constant interning. The exact same
RC pass and SSA compiler run on the cold and incremental paths. -/
private def lower (calls : LowerM.CallTable) (i : Nat) (d : AnfFunDecl) : SinterFunc :=
  let c : LowerM.LowerContext :=
    ⟨false,[],Sinter.Runtime.runtimeFuncs.size,8192,none,i,none,none,none⟩
  (Sinter.Core.NatLoopUnswitch.lower calls c (UnitLower.rc calls 4096 d)).1

/-- Specialize a leaf in isolation. No ordinal in the mutable call table
    may be eliminated, captured, renumbered or replaced by an inline body. -/
private def leaf (bank : IO.Ref Sinter.Core.ModularSpec.DirectBank) (d : AnfFunDecl) :
    IO AnfFunDecl := do
  unless (Sinter.Core.ParallelScc.calls #[d])[0]!.isEmpty && !LowerM.expHasApplyN d.body do
    return d
  let some lib := Sinter.Core.ModularSpec.prepareLibrary #[d] | return d
  let s : Sinter.Core.ModularSpec.Session none lib := {direct := ← bank.get}
  let w := Sinter.Perceus.Specialize.plain 0 d.params.length
  let some t := s.resolveDirect d w | return d
  unless t.val.keys.isEmpty do return d
  let out := (t.val.out Sinter.Perceus.Specialize.Key.fn).closeSlots
  unless LowerM.CallABI.ofDecl out == LowerM.CallABI.ofDecl d do return d
  bank.set (s.publishDirect [⟨d,w,t⟩] false).1
  return out

private def load (paths : List String) (entries : List KName) (noCsimp : Bool) : IO (Project × State) := do
  let mut inputs := #[]
  for p in paths do inputs := inputs.push (← cursorInput p false)
  let last ← requireSome inputs.back? "expected one or more .olean inputs"
  let roots ← if !entries.isEmpty then pure entries else do
    let defs ← decode (Cursor.discover last)
    pure (defs.filterMap fun d => if (scalarArity d.type).any (· ≤ 5) then some d.name else none)
  if roots.isEmpty then throw (IO.userError "no entries, use --entry <name>")
  let forest ← decode (OleanForest.build inputs true)
  let cone ← decode (pullReachableCone forest roots true)
  let env := if noCsimp then {cone.kenv with csimpRules := []} else cone.kenv
  let .ok (view,ops,rules) := Dictionary.compilerInputs env true true cone.operational
    | throw (IO.userError "invalid kernel rewrite")
  let es := roots.map (fun n => (n.toString,n))
  let .ok (anf,exports,_) := eraseEntriesWith view es 4096 true true ops rules
    | throw (IO.userError "cannot erase entries in the resident environment")
  let calls := LowerM.CallTable.make anf.funcs
  let rt := Sinter.Runtime.runtimeFuncs.size
  -- Freeze any higher-order dispatcher and its targets at startup. The
  -- user slots precede those helpers and retain their original ordinals.
  let traces ← IO.mkRef {}
  let ds ← anf.funcs.mapM (leaf traces)
  let rc := {anf with funcs := ds.map (UnitLower.rc calls 4096)}
  let m := (LowerM.lowerModuleWith () (fun _ a c d =>
    ((),Sinter.Core.NatLoopUnswitch.lower a
      {c with enabled := false, table := [], drop := none} d)) rc Sinter.Runtime.runtimeFuncs 8192).2
  let layout := makeLayout m
  if layout.limit ≥ 2147483648 || m.funcs.size > 65535 || m.funcs.size ≤ rt then
    throw (IO.userError "project exceeds rel32 or symbol space")
  let components ← requireSome (Sinter.Core.ParallelScc.tarjan (m.funcs.map edges)) "bad call graph"
  let mut rows := #[]
  let mut symbols := {}
  for h : i in [rt:m.funcs.size] do
    let f := m.funcs[i]
    rows := rows.push ⟨i,f,some ⟨Sinter.Core.prepareNative f,rfl⟩⟩
  for (name,i) in exports do
    if i ≥ rows.size then throw (IO.userError "invalid export")
    symbols := Std.HashMap.insert symbols name i
  let project : Project := ⟨forest,view,ops,rules,calls,layout,symbols,components,rt,traces,← IO.mkRef {}⟩
  return (project,cold layout {rows})

private def definition (p : Project) (name : String) : IO (Nat × KName × KExpr) := do
  let i ← requireSome p.symbols[name]? "unknown entry"
  let n := Sinter.Cli.parseKName name
  let some (.defn _ [] ty _ none) := p.view.findDecl? n
    | throw (IO.userError "expected an ordinary monomorphic definition")
  unless p.layout.abi.funcs[p.runtime+i]!.name == name do
    throw (IO.userError "redirected entry")
  return (i,n,ty)

/-- Binary edits also admit fixed-width words and other first-order
machine scalars. Nat is the only public RUN calling convention. -/
private def scalarSignature : KExpr → Option (List KName)
  | .forallE _ (.const n []) t => do
    let result ← scalarSignature t
    guard (machineType n)
    return n :: result
  | .const n [] => if machineType n then some [n] else none
  | _ => none
where
  machineType (n : KName) :=
    ["Nat","Int","Bool","UInt8","UInt16","UInt32","UInt64","USize","Float"].any
      (fun t => n == .mkSimple t)

private def readFrame (input : IO.FS.Stream) (spec : String) : IO (Option ByteArray) := do
  unless spec.startsWith "@" do return none
  let count ← requireSome (spec.drop 1).toString.toNat? "bad binary frame length"
  if count > 64 * 1024 * 1024 then throw (IO.userError "binary frame exceeds 64 MiB")
  let mut data := ByteArray.emptyWithCapacity count
  while data.size < count do
    let part ← input.read (count-data.size).toUSize
    if part.isEmpty then throw (IO.userError "truncated binary frame")
    data := data ++ part
  return some data

private def readDelta (path : String) (n : KName) (frame : Option ByteArray) : IO KDecl := do
  let env ← if path.endsWith ".olean" then do
    let forest ← decode (OleanForest.build #[← cursorInput path false])
    decode (pullReachableKEnv forest [n])
  else do
    let payload ← match frame with
      | some bytes => pure bytes
      | none => IO.FS.readBinFile path
    match decodeKEnvBin payload with
    | .ok env => pure env
    | .error e => throw (IO.userError e)
  requireSome (env.findDecl? n) "declaration missing in delta"

-- Inline KExpr literal, addition or multiplication of the last argument.
-- A path instead supplies a binary MACHKENV slab or a compiled Lean delta.
private def replacement (n : KName) (ty : KExpr) (k : Nat) (spec : String) (frame : Option ByteArray) : IO KDecl := do
  let body ← match spec.splitOn "=" with
    | [op,value] => do
      let a ← requireSome value.toNat? "invalid Nat literal"
      let lit := KExpr.lit (.natVal a)
      if op == "nat" then pure lit
      else if k > 0 && (op == "add" || op == "mul") then
        pure (KExpr.mkApps (.const (.mkStr2 "Nat" op) []) [.bvar 0,lit])
      else throw (IO.userError "expected nat=N, add=N, mul=N or a delta path")
    | _ => return ← readDelta spec n frame
  return .defn n [] ty ((List.range k).foldl (fun b _ => .lam .anonymous natType b) body) none

private def patchDecl (p : Project) (name spec : String) : IO Command := do
  let frame ← readFrame (← IO.getStdin) spec
  let (i,n,ty) ← definition p name
  let sig ← requireSome (scalarSignature ty) "expected a scalar signature"
  let d ← match scalarArity ty with
    | some k => replacement n ty k spec frame
    | none => readDelta spec n frame
  let .defn _ [] t value none := d | throw (IO.userError "invalid replacement")
  unless scalarSignature t == some sig do throw (IO.userError "delta changes the ABI")
  -- Prebind calls by symbol ID. An edit sees the frozen signatures and
  -- cannot specialize a caller on a callee's old implementation.
  let mut imports := []
  for nm in exprUsedConsts value do
    if nm == n || Sinter.Cli.parseKName nm.toString != nm then continue
    let some j := p.symbols[nm.toString]? | continue
    let some (.defn _ [] sig _ none) := p.view.findDecl? nm | continue
    let some params := scalarSignature sig | continue
    let arity := params.length-1
    let callee := p.layout.abi.funcs[p.runtime+j]!
    if callee.name != nm.toString || callee.arity.toNat != arity then continue
    imports := ({ constName := nm, anfIdx := j, eraseMask := List.replicate arity false
                  compArity := arity, declTy := sig } : CompiledFnEntry) :: imports
  let st : EraseSt := {
    env := p.view, operational := p.ops, csimpMap := indexAliases p.rules
    outFuncs := p.calls.stubs.extract 0 i, fnTable := imports
    wideNames := some {}, world := true, allowPartial := true }
  let .ok (j,st) := (EraseM.ensureDefCompiled 4096 n [] t value none).run st
    | throw (IO.userError "cannot erase replacement")
  let some decl := st.outFuncs[i]? | throw (IO.userError "missing replacement")
  let decl := decl.closeSlots
  let id := p.runtime+i
  unless j == i && st.outFuncs.size == i+1 && !LowerM.modHasApplyN ⟨[decl],0⟩ &&
      LowerM.CallABI.ofDecl decl == LowerM.CallABI.ofDecl p.calls.stubs[i]! do
    throw (IO.userError "replacement requires a different call table or ABI")
  let f := lower p.calls i (← leaf p.traces decl)
  -- The initial SCCs remain a valid compilation order, even when an
  -- edit cuts an edge. New cycles must stay inside one component.
  unless (edges f).all (fun target => p.components.rank[target]?.any (· ≤ p.components.rank[id]!)) do
    throw (IO.userError "replacement crosses the frozen SCC order")
  return .patchDecl i ⟨id,f,none⟩

private structure Worker where
  input : IO.FS.Handle
  output : IO.FS.Handle

private abbrev Invoke := Nat × List Nat

/-- Send the fixed boundaries once. Subsequent frames identify a row
    by ordinal, and the child checks each write against that row's span. -/
private def sendLayout (w : Worker) (l : Layout) : IO Unit := do
  let mut b := (CodeBuf.empty 256).pushU32LE l.offsets.size.toUInt32
  for pc in l.offsets do b := b.pushU32LE pc.toUInt32
  w.input.write (b.pushU32LE l.limit.toUInt32).bytes
  w.input.flush

private def readResult (line : String) : IO String := do
  let s := line.trimAscii.toString
  if s.isEmpty then throw (IO.userError "native worker terminated")
  unless s.startsWith "B " do return s
  let mut n := 0
  for word in (s.drop 2).toString.splitOn " " do
    let limb ← requireSome word.toNat? "invalid native Nat limb"
    if limb ≥ 2^64 then throw (IO.userError "native Nat limb overflow")
    n := n * 2^64 + limb
  return toString n

private def publish (w : Worker) (p : Project) (updates : List Update)
    (invoke : Option Invoke := none) (check := false) : IO String := do
  let mut buf := ((CodeBuf.empty 256).pushU32LE (if check then 2 else 1)).pushU32LE updates.length.toUInt32
  let (id,args) := invoke.getD (0xffffffff,[])
  buf := buf.pushU32LE id.toUInt32
  for i in [:5] do buf := buf.pushU64LE (2 * (args[i]?.getD 0).toUInt64 + 1)
  for (i,text) in updates do
    let row ← requireSome text s!"native compilation failed for {p.layout.abi.funcs[i]!.name}"
    let bytes := row.bytes
    buf := ((buf.pushU32LE i.toUInt32).pushU32LE bytes.size.toUInt32).put bytes
  w.input.write buf.bytes
  w.input.flush
  readResult (← w.output.getLine)

private def fullImage (p : Project) (s : State) : List Update := Id.run do
  let mut out := #[]
  for i in [:p.runtime] do
    let t := DeclCache.residentX64 p.layout.abi p.layout.abi.funcs[i]!
    out := out.push (i,t.bind fun buf => (link p.layout i buf).map (NativeRow.mk buf))
  for h : i in [:s.text.size] do out := out.push (i+p.runtime,s.text[i])
  return out.toList

private def parseRun (p : Project) (words : List String) : IO (Option Invoke) := do
  if words.isEmpty then return none
  let "RUN" :: name :: args := words | throw (IO.userError "expected RUN <entry> [args...]")
  let (i,_,ty) ← definition p name
  let arity ← requireSome (scalarArity ty) "RUN expects Nat arguments and result"
  unless arity ≤ 5 && arity == p.layout.abi.funcs[p.runtime+i]!.arity.toNat do
    throw (IO.userError "unsupported RUN ABI")
  let xs ← requireSome (args.mapM String.toNat?) "invalid argument"
  unless xs.length == arity && xs.all (· < 2^63) do throw (IO.userError "invalid Nat arguments")
  return some (p.runtime+i,xs)

/-- The update log and the resulting graph satisfy the same equation
    as an uncached edit, including the relocated bytes. -/
private def residentStep (p : Project) (s : State) (cmd : Command) :
    IO {v // v = step p.layout s cmd} := do
  match hc : cmd with
  | .addRule _ => return ⟨_,rfl⟩
  | .patchDecl i r =>
    if h : i < s.graph.rows.size then
      let f := if s.graph.rules.any (hit · (summary r.fn)) then Sinter.Core.prepareNative r.fn else r.fn
      let key := mixHash (hash r.id) (hash f.opsSlab)
      let t := editText p.layout (← p.edits.get)[key]? r.id f
      p.edits.modify fun old =>
        (if old.size ≥ 4096 then {} else old).insert key ⟨r.id,f,t.val,t.property⟩
      let ws := [(i,t.val)]
      let next := State.mk (edit s.graph (.patchDecl i r)) (s.cams.setIfInBounds i (summary r.fn))
        (ws.foldl write s.text)
      return ⟨(next,ws),by simp only [hc,next,ws,step,writes,h,↓reduceIte,t.property,render,f]⟩
    else return ⟨_,rfl⟩

private def handle (w : Worker) (p : Project) (s : State) (words : List String) : IO (State × String) := do
  match words with
  | ["PING"] => return (s,"PONG")
  | ["INSPECT",name] =>
    let i ← requireSome p.symbols[name]? "unknown entry"
    let j := i+p.runtime
    let rank := p.components.rank[j]!
    return (s,s!"offset={p.layout.offsets[j]!} mask={s.cams[i]!} bytes={(s.text[i]!.map (·.bytes.size)).getD 0} scc={rank}")
  | ["CHECK"] =>
    let ref := cold p.layout s.graph
    let bytes := fun (a : State) => a.text.map (·.map NativeRow.bytes)
    unless ref.cams == s.cams && bytes ref == bytes s do throw (IO.userError "cold image differs")
    let _ ← publish w p (fullImage p ref) none true
    return (s,"equivalent")
  | "RUN" :: _ =>
    let result ← publish w p [] (← parseRun p words)
    return (s,s!"result={result}")
  | _ =>
    let (cmd,more) ← match words with
      | "PATCH_DECL" :: name :: spec :: rest => pure (← patchDecl p name spec,rest)
      | "ADD_RULE" :: mask :: rest => do
        let m ← requireSome mask.toNat? "expected a decimal UInt64 mask"
        if m ≥ 2^64 then throw (IO.userError "mask overflow")
        pure (Command.addRule m.toUInt64,rest)
      | _ => throw (IO.userError "unknown command")
    let run ← parseRun p more
    let (next,ws) := (← residentStep p s cmd).val
    let result ← publish w p (ws.map fun (i,t) => (p.runtime+i,t)) run
    return (next,s!"dirty={ws.length} result={result}")

private def serve (w : Worker) (p : Project) (initial : State) : IO Unit := do
  sendLayout w p.layout
  let _ ← publish w p (fullImage p initial)
  let input ← IO.getStdin
  let output ← IO.getStdout
  output.putStrLn s!"READY declarations={initial.text.size} exports={p.symbols.size} indexed={p.forest.constDir.rows.size}"
  output.flush
  let mut s := initial
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let words := (line.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
    if words == ["QUIT"] then break
    try
      let (next,msg) ← handle w p s words
      s := next
      output.putStrLn ("OK " ++ msg)
    catch err =>
      output.putStrLn ("ERR " ++ (toString err).replace "\n" " ")
    output.flush

private def arguments : List String → List String → List KName → IO (List String × List KName)
  | [],ps,ns => pure (ps.reverse,ns.reverse)
  | "--entry" :: n :: rest,ps,ns => arguments rest ps (Sinter.Cli.parseKName n :: ns)
  | path :: rest,ps,ns => do
    if path.startsWith "--" then throw (IO.userError s!"invalid option {path}")
    arguments rest (path :: ps) ns

def run (args : List String) : IO UInt32 := do
  try
    unless System.Platform.isLinux && System.Platform.target.startsWith "x86_64" do
      throw (IO.userError "live execution requires Linux x86-64")
    let (ps,ns) ← arguments (args.filter (· != "--no-csimp")) [] []
    let (p,s) ← load ps ns (args.contains "--no-csimp")
    let child ← IO.Process.spawn {
      cmd := (← IO.appPath).toString, args := #["--sinter-live-worker"]
      stdin := .piped, stdout := .piped }
    let (input,child) ← child.takeStdin
    serve ⟨input,child.stdout⟩ p s
    return ← child.wait
  catch err =>
    IO.eprintln s!"sinterc daemon: {err}"
    return 1

end Sinter.Daemon
