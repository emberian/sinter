/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean
import Sinter.Elab.ScheduleCore
import Sinter.Frontend.Dictionary

/-! Reflect the environment of the current command, including local definitions
that have never been written to an object file. Inspect only checked artifacts. -/
set_option autoImplicit false
namespace Sinter.Elab
open Lean Lean.Elab Command
open Sinter.Frontend Sinter.Perceus Sinter.Ir Sinter.Backend

def kernelName : Name → KName
  | .anonymous => .anonymous
  | .str p s => .str (kernelName p) s
  | .num p i => .num (kernelName p) i

namespace Cone

private def level : Level → Except String KLevel
  | .zero => pure .zero
  | .succ u => .succ <$> level u
  | .max a b => return .max (← level a) (← level b)
  | .imax a b => return .imax (← level a) (← level b)
  | .param n => pure (.param (kernelName n))
  | .mvar _ => throw "unresolved universe metavariable"

private structure Cursor where
  seen : NameSet := {}
  todo : List Name := []
  memo : Std.HashMap ExprStructEq KExpr := {}
  decls : List KDecl := []
  rules : List KCsimpRule := []
  deriving Inhabited

private abbrev M := StateT Cursor (Except String)

private def visit (n : Name) : M Unit :=
  modify fun s => if s.seen.contains n then s else
    { s with seen := s.seen.insert n, todo := n :: s.todo }

/-- Collect references during conversion. Memoization preserves kernel DAG
sharing, including shared subterms in proofs and generated recursor rules. -/
private def expr (e : Expr) : M KExpr := do
  if let some t := (← get).memo[ExprStructEq.mk e]? then return t
  let t ← match e with
    | .bvar i => pure (KExpr.bvar i)
    | .fvar _ | .mvar _ => throw "open expression in kernel declaration"
    | .sort u => return .sort (← level u)
    | .const n us => do
      visit n
      return .const (kernelName n) (← liftM (us.mapM level : Except String (List KLevel)))
    | .app f a => return .app (← expr f) (← expr a)
    | .lam n ty b _ => return .lam (kernelName n) (← expr ty) (← expr b)
    | .forallE n ty b _ => return .forallE (kernelName n) (← expr ty) (← expr b)
    | .letE n ty v b _ => return .letE (kernelName n) (← expr ty) (← expr v) (← expr b)
    | .lit (.natVal x) => pure (.lit (.natVal x))
    | .lit (.strVal x) => pure (.lit (.strVal x))
    | .mdata _ b => expr b
    | .proj n i b => do
      visit n
      return .proj (kernelName n) i (← expr b)
  modify fun s => { s with memo := s.memo.insert ⟨e⟩ t }
  return t

private def add (d : KDecl) : M Unit :=
  modify fun s => { s with decls := d :: s.decls }

private def recursor (r : RecursorVal) : M KRecVal := do
  r.all.forM visit
  let rules ← r.rules.mapM fun rule => do
    visit rule.ctor
    return KRecRule.mk (kernelName rule.ctor) rule.nfields (← expr rule.rhs)
  return ⟨kernelName r.name, r.levelParams.map kernelName, ← expr r.type,
    r.all.map kernelName, r.numParams, r.numIndices, r.numMotives, r.numMinors, rules, r.k⟩

/-- Group all members with their constructors. Auxiliary recursors reached
through reduction rules are also visited, once each. -/
private def inductives (env : Environment) (ind : InductiveVal) : M Unit := do
  let mut types := []
  let mut ctors := []
  for n in ind.all do
    visit n
    let some (.inductInfo i) := env.find? n | throw s!"missing inductive {n}"
    types := KIndTypeVal.mk (kernelName n) (i.levelParams.map kernelName) (← expr i.type)
      (i.all.map kernelName) (i.ctors.map kernelName) i.numParams i.numIndices i.isRec i.numNested :: types
    for c in i.ctors do
      visit c
      let some (.ctorInfo v) := env.find? c | throw s!"missing constructor {c}"
      ctors := KCtorVal.mk (kernelName c) (v.levelParams.map kernelName) (← expr v.type)
        (kernelName v.induct) v.cidx v.numParams v.numFields :: ctors
    visit (mkRecName n)
  add (.indBlock types.reverse ctors.reverse [])

private def one (env : Environment) (cs : Compiler.CSimp.State) (n : Name) : M Unit := do
  let some info := env.find? n | throw s!"missing declaration {n}"
  let k := kernelName n
  let ps := info.levelParams.map kernelName
  if let some r := cs.map.find? n then
    visit r.toDeclName
    visit r.thmName
    -- Retain proof and implementation declarations for primitive eliminators
    -- (notably Nat.rec). Sinter lowers these recursors directly, so do not
    -- install Lean's executable wrappers as replacement directives.
    unless info matches .recInfo _ do
      modify fun s => { s with rules := ⟨k,kernelName r.toDeclName,kernelName r.thmName⟩ :: s.rules }
  match info with
  | .defnInfo v =>
    if v.safety == .safe then
      let ext := if isExtern env n then some ((getExternNameFor env `c n).getD n.toString) else none
      add (.defn k ps (← expr v.type) (← expr v.value) ext)
    else
      add (.opaqueDecl k ps (← expr v.type) none)
  | .thmInfo v => add (.thm k ps (← expr v.type) (← expr v.value))
  | .opaqueInfo v =>
    if isExtern env n then
      let ext := some ((getExternNameFor env `c n).getD n.toString)
      add (.defn k ps (← expr v.type) (← expr v.value) ext)
    else if env.contains (.str n "_unsafe_rec") then
      add (.opaqueDecl k ps (← expr v.type) none)
    else
      add (.opaqueDecl k ps (← expr v.type) (some (← expr v.value)))
  | .axiomInfo v => add (.axiomDecl k ps (← expr v.type))
  | .quotInfo v => add (.quotDecl k ps (← expr v.type) (match v.kind with
    | .type => .type | .ctor => .ctor | .lift => .lift | .ind => .ind))
  | .inductInfo v =>
    if v.all.head? == some n then inductives env v
    else v.all.forM visit
  | .ctorInfo v => visit v.induct
  | .recInfo r => add (.auxRec (← recursor r))

private partial def drain (env : Environment) (cs : Compiler.CSimp.State) : M Unit := do
  let n :: todo := (← get).todo | return
  modify fun s => { s with todo }
  one env cs n
  drain env cs

def extract (env : Environment) (n : Name) : Except String (KEnv × Nat) := do
  let (_,s) ← (visit n *> drain env (Compiler.CSimp.ext.getState env)).run {}
  return (⟨s.decls,s.rules⟩,s.seen.size)

end Cone

def extractEnvConeToKEnv (env : Lean.Environment) (n : Lean.Name) : Except String KEnv :=
  Prod.fst <$> Cone.extract env n

structure Input where
  name : Name
  env : KEnv
  count : Nat
  micros : Nat
  raw : AnfModule
  table : List CompiledFnEntry

/-- Stop exactly before the frontend's default optimize/pack/RC sequence. -/
def eraseEntry (env : KEnv) (entry : KName) : Except EraseError (Nat × EraseSt) := do
  let csimpMap ← verifyAllCsimps env
  let target := (csimpMap.lookup entry).getD entry
  let act : EraseM Nat := do
    match env.findDecl? target with
    | some (.defn nm ps ty v ext) => EraseM.ensureDefCompiled 512 nm ps ty v ext
    | some (.opaqueDecl nm ps ty (some v)) => EraseM.ensureDefCompiled 512 nm ps ty v none
    | some (.opaqueDecl nm _ _ none) => throw (.bodylessOpaque nm)
    | some (.axiomDecl nm ..) =>
      if nm.toString == "Classical.choice" then throw (.noncomputableChoice nm)
      else throw (.customAxiom nm)
    | _ => throw (.unknownConstant target)
  let index := CompileEnv.indexed env
  let view := { index with prepareBody := Dictionary.prepare index, reduceApp? := Dictionary.reduce? index }
  act.run { env := view, csimpMap }

-- The existing SSA codec is backed by Trjitt's byte primitives. Load their
-- Lake facets once for the editor as well as for command-line elaboration.
initialize readerLoaded : IO.Ref Bool ← IO.mkRef false

private def ensureReader : IO Unit := do
  if ← readerLoaded.get then return
  let ext := if System.Platform.isOSX then "dylib" else "so"
  for dir in ← searchPathRef.get do
    let slab := dir / s!"trjitt_Trjitt_FastByteSlab.{ext}"
    let bounds := dir / s!"trjitt_Trjitt_ByteBounds.{ext}"
    if (← slab.pathExists) && (← bounds.pathExists) then
      loadDynlib (← IO.FS.realPath slab)
      loadDynlib (← IO.FS.realPath bounds)
      readerLoaded.set true
      return
  throw (IO.userError "Build the editor's byte primitives with lake build +Trjitt.ByteBounds:dynlib")

def reflectInput (id : Ident) : CommandElabM Input := do
  ensureReader
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let t ← IO.monoNanosNow
  let (kenv,count) ← match Cone.extract env name with
    | .ok pair => pure pair
    | .error e => throwErrorAt id "cannot reflect {name}: {e}"
  let micros := ((← IO.monoNanosNow) - t) / 1000
  match eraseEntry kenv (kernelName name) with
  | .error e => throwErrorAt id "Sinter erasure of {name} failed: {reprStr e}"
  | .ok (i,s) => return ⟨name,kenv,count,micros,⟨s.outFuncs.toList,i⟩,s.fnTable⟩


def defaultSteps : List ScheduleStep :=
  [.specialize {}, .unboxContify, .inferBorrows, .elabPerceus, .lowerSsa true,
    .aeGraph, .emitCertifiedDualIsa]

/-- Inspection can show an unoptimized baseline when strict replay declines a
candidate. Explicit schedules always fail at that instruction. -/
def baseline (i : Input) : Except ScheduleError (Output i.raw × String) :=
  match runCertifiedSchedule i.raw defaultSteps with
  | .ok p => .ok (p,"strict AeGraph accepted")
  | .error e =>
    if e.step == "aegraph" then
      let steps := defaultSteps.filter fun | .aeGraph => false | _ => true
      (runCertifiedSchedule i.raw steps).map (·,s!"AeGraph skipped: {e.reason}")
    else .error e

/-- Local to this command environment. Replay the selected schedule when the
user asks to execute it, so edits and attribute changes cannot reuse old code. -/
initialize schedules : EnvExtension (NameMap (List ScheduleStep)) ←
  registerEnvExtension (pure {}) (asyncMode := .sync)

private def currentSteps (i : Input) : CommandElabM (Option (List ScheduleStep)) := do
  return (schedules.getState (← getEnv)).find? i.name

private def inspectPipeline (i : Input) : CommandElabM (Except ScheduleError (Output i.raw × String)) := do
  if let some ops ← currentSteps i then
    return (runCertifiedSchedule i.raw ops).map (·,"explicit schedule")
  return baseline i

def selected (i : Input) : CommandElabM (Output i.raw) := do
  match ← inspectPipeline i with
  | .ok (out,_) => return out
  | .error e => throwError "{e.step}: {e.reason}"

private def header (i : Input) : String :=
  let directives := i.env.csimpRules.map fun r =>
    s!"  csimp {r.srcConst.toString} → {r.targetConst.toString} by {r.proofThm.toString}"
  let masks := (i.table.reverse.eraseDupsBy (fun a b => a.anfIdx == b.anfIdx)).map fun f =>
    let erased := f.eraseMask.zipIdx.filterMap fun (b,j) => if b then some j else none
    s!"  {f.constName.toString}  .zero {erased}  runtime arity {f.compArity}"
  String.intercalate "\n" <|
    s!"{i.name}  ·  {i.count} declarations  ·  {i.env.csimpRules.length} csimp  ·  reflection {i.micros} µs" :: directives ++ masks

-- The RC producer can precede a transfer with several balance operations.
-- Look through that prefix to identify the consumer of this particular copy.
private def blame (ds : List AnfFunDecl) (x : Nat) : AnfExp → String
  | .dup _ b | .drop _ b | .dropReuse _ b => blame ds x b
  | .letVal y rhs b =>
    let count := rhsOwnedUses ds x rhs
    let consumer := match rhs with
      | .ctorBox .. | .reuseCtor .. => s!"fields of v{y}"
      | .directCall f _ => s!"call f{f} at v{y}"
      | _ => s!"binding v{y}"
    if count > 1 then s!"{count} transfers to {consumer}"
    else if count == 1 && expMentionsVar x b then s!"transferred to {consumer} and live afterwards"
    else if count == 1 then s!"owned reference required by {consumer}"
    else "preserve a borrowed field beyond its owner"
  | .tailCall f as => s!"tail call f{f} consumes {callArgsConsumeVar ds x f as} copies"
  | .ret _ => "return transfers ownership to the caller"
  | .jmp j _ => s!"transfer to join point {j} and its captures"
  | _ => "promote a borrowed field before control flow splits"

private def describe (m : AnfModule) (d : AnfFunDecl) (explain managed : Bool) (s : Site) : String :=
  let (loc,why) := match s with
    | .box x t k =>
      (s!"v{x} = ctorBox tag={t} ({k} fields)",
       if managed then s!"no available reset token of size {k} on this path"
       else "constructor still present before RC, reuse undecided")
    | .pap x f a c =>
      (s!"v{x} = mkPap fn={f} ({c}/{a})",
       s!"surviving function value, captured {c} of {a} arguments")
    | .reset t x k => (s!"v{t} = reset v{x} ({k} fields)", "owned scrutinee dead in this arm")
    | .reuse x t tag k => (s!"v{x} = reuseCtor v{t} tag={tag} ({k} fields)",
       "matching shell, reused if unique")
    | .dup x b =>
      let why := (if d.params.contains (x,.borrowed) then "borrowed parameter, " else "") ++
        blame m.funcs x b
      (s!"dup v{x} (Unique → Shared if unique on entry)",why)
  if explain then s!"{loc} — {why}" else loc

def showMemory (m : AnfModule) (explain : Bool) (managed : Bool := true) : String := Id.run do
  let s := memory m
  let mut lines := #[s!"ANF  ctorBox {s.boxes}  mkPap {s.paps}  reset {s.resets}  reuseCtor {s.reuses}  dup {s.dups}"]
  for (d,j) in m.funcs.zipIdx do
    let args := d.params.map fun (x,b) =>
      s!"v{x} " ++ (if b == .borrowed then ".borrowed" else ".owned")
    lines := lines.push s!"  f{j} {d.name}({String.intercalate ", " args})"
    for (site,k) in (sites d.body).zipIdx do
      lines := lines.push s!"    #{k} {describe m d explain managed site}"
  return String.intercalate "\n" lines.toList

private def regName (x86 simd : Bool) (r : UInt8) : String :=
  if x86 then
    if simd then s!"xmm{X64.physSimdOf r}" else
    #["rax","rcx","rdx","rbx","rsp","rbp","rsi","rdi","r8","r9","r10","r11","r12","r13","r14","r15"][(X64.physGprOf r).toNat]!
  else if simd then s!"v{Arm64.physSimdOf r}" else s!"x{Arm64.physGprOf r}"

private def registerList (plans : Array AllocPlan) (x86 simd : Bool) : String :=
  let regs := (plans.toList.flatMap fun p => p.locs.toList.filterMap fun
    | .physGpr r => if simd then none else some r
    | .physSimd r => if simd then some r else none
    | _ => none).eraseDups
  s!"{regs.length} [{String.intercalate ", " (regs.map (regName x86 simd))}]"

private def showSpills (ir : SinterModule) (plans : Array AllocPlan) (x86 : Bool) : List String := Id.run do
  let mut lines := #[]
  for (p,i) in plans.toList.zipIdx do
    if spills p == 0 then continue
    let fn := ir.funcs[i]!
    let calls := computeCallLiveSets fn
    let intervals := (computeLiveIntervals fn).1
    for (loc,r) in p.locs.toList.zipIdx do
      let some (slot,simd) := (match loc with
        | .spill n => some (n,false) | .spill128 n => some (n,true) | _ => none) | continue
      let capacity := if x86 then (if simd then 12 else 10) else 16
      let some (lo,hi) := intervals[r]! | continue
      let live := calls.filterMap fun (tok,rs) =>
        if !rs.contains r.toUInt16 then none else
        let vals := rs.filter fun v => p.locOf v != .erased
        some s!"{vals.length} values live across call tok{tok}"
      let bank := if simd then "SIMD" else "GPR"
      lines := lines.push (String.intercalate " · "
        (s!"  module[{i}] {fn.name} v{r} → {bank} spill slot {slot}: ops {lo}..{hi}, pressure exceeds {capacity} {bank}s" :: live))
  return lines.toList

def showBackend {m : AnfModule} (p : Image m) (explain : Bool) : String := Id.run do
  let ir := p.ir
  let before := lowerChecked p.anf p.rc p.tmc
  let pre := slotCount before
  let rt := ir.funcs.size - p.rc.funcs.length
  let blocks := ir.funcs.foldl (fun n f => n + f.blocks.size) 0
  let mut lines := #[s!"SSA  {blocks} blocks  slots {pre} → {slotCount ir}  ObservePt {p.xw.observeTable.size}"]
  for (isa,x86,bytes,plans) in [("x86-64",true,p.x.size,p.xw.funcs.map (·.alloc)),
                                ("ARM64",false,p.a.size,p.aw.funcs.map (·.alloc))] do
    let n := plans.foldl (fun total a => total + spills a) 0
    lines := lines.push s!"{isa}  {bytes} B [CERTIFIED]  GPR {registerList plans x86 false}  SIMD {registerList plans x86 true}  spills {n}"
    let offsets := if x86 then p.xw.funcs.map (·.entryOff) else p.aw.funcs.map (·.entryOff)
    if ir.funcs.size == 1 then
      if explain then lines := lines.append (showSpills ir plans x86).toArray
      continue
    for j in [rt:ir.funcs.size] do
      let fn := ir.funcs[j]!
      let plan := plans[j]!
      let size := (offsets[j+1]?.getD bytes) - offsets[j]!
      lines := lines.push s!"  f{j-rt} {fn.name} · {size} B · {fn.blocks.size} blocks · slots {before.funcs[j]!.numOps} → {fn.numOps} · ObservePt {plan.liveAtObs.length} · spills {spills plan} ({plan.numSpills} word, {plan.numSpill128} vector)"
      lines := lines.push s!"    GPR {registerList #[plan] x86 false}  SIMD {registerList #[plan] x86 true}"
    if explain then lines := lines.append (showSpills ir plans x86).toArray
  return String.intercalate "\n" lines.toList

private def inspectDecl (id : Ident) (explain : Bool) : CommandElabM Unit := do
  let i ← reflectInput id
  match ← inspectPipeline i with
  | .ok (out,note) =>
    let p := out.image
    let rt := p.ir.funcs.size - p.rc.funcs.length
    let scope := if rt == 0 then "" else s!"\nModule totals include {rt} runtime functions."
    logInfo m!"{header i}\n{showMemory p.rc explain}\n{note}{scope}\n{showBackend p explain}"
  | .error e =>
    -- Still explain escaping closures outside CheckPerceusSim's domain.
    let mut st : Stage i.raw := .pureAnf (start i.raw)
    for step in ((← currentSteps i).getD defaultSteps).take e.index do
      match advance st step with
      | .ok next => st := next
      | .error _ => break
    let managed := match st with | .pureAnf _ => false | _ => true
    logInfo m!"{header i}\n{showMemory st.program explain managed}\nStopped before {e.step}: {e.reason}. No native certificate."

elab "#sinter_xray " id:ident : command => inspectDecl id false
elab "#sinter_why_alloc " id:ident : command => inspectDecl id true

private def hex (n width : Nat) : String :=
  String.ofList (OleanPlugin.Symbol.hex width n)

private def mnemonic (s : String) : String :=
  ((((s.splitOn " ").headD s).splitOn ".").getLast?.getD s).trimAscii.toString

-- Keep the upstream class for extensions we do not pretty-print.
private def armMnemonic (inst : ArmInst) : String :=
  let addSub := fun (op flags : BitVec 1) =>
    (if op == 1 then "sub" else "add") ++ (if flags == 1 then "s" else "")
  let pair := fun (load : BitVec 1) => if load == 1 then "ldp" else "stp"
  match inst with
  | .DPI (.Add_sub_imm d) => addSub d.op d.S
  | .DPI (.Move_wide_imm d) => #["movn","mov.wide","movz","movk"][d.opc.toNat]!
  | .DPR (.Add_sub_shifted_reg d) => addSub d.op d.S
  | .DPR (.Logical_shifted_reg d) =>
    if d.opc == 1 && d.N == 0 && d.Rn == 31 && d.shift == 0 && d.imm6 == 0 then "mov"
    else if d.N == 0 then #["and","orr","eor","ands"][d.opc.toNat]!
    else #["bic","orn","eon","bics"][d.opc.toNat]!
  | .DPR (.Data_processing_two_source d) =>
    match d.opcode.toNat with
    | 2 => "udiv" | 3 => "sdiv" | 8 => "lslv" | 9 => "lsrv" | 10 => "asrv"
    | 11 => "rorv" | _ => "Data_processing_two_source"
  | .BR (.Uncond_branch_imm d) => if d.op == 1 then "bl" else "b"
  | .BR (.Uncond_branch_reg d) =>
    match d.opc.toNat with
    | 0 => "br" | 1 => "blr" | 2 => "ret" | _ => "Uncond_branch_reg"
  | .BR (.Compare_branch d) => if d.op == 0 then "cbz" else "cbnz"
  | .BR (.Cond_branch_imm _) => "b.cond"
  | .LDST (.Reg_pair_pre_indexed d) => pair d.L
  | .LDST (.Reg_pair_post_indexed d) => pair d.L
  | .LDST (.Reg_pair_signed_offset d) => pair d.L
  | .LDST (.Reg_unsigned_imm d) =>
    if d.opc == 0 then "str" else if d.opc == 1 then "ldr" else "Reg_unsigned_imm"
  | _ => mnemonic (((reprStr inst).splitOn "(")[1]?.getD (reprStr inst))

private def decodeAt (code : ByteArray) (pc : Nat) (x86 : Bool) : Except String (Nat × String) := do
  if x86 then
    let getByte := fun k => code.data[pc+k]?.map UInt8.toBitVec
    let .ok inst := ZellicX86.Decode.decode default getByte
      | throw s!"x86-64 decode failed at +0x{hex pc 8}"
    return (inst.len,mnemonic (reprStr inst.mn))
  else
    if pc + 4 > code.size then
      throw s!"truncated ARM64 instruction at +0x{hex pc 8}"
    let word := (List.range 4).foldl (fun w i =>
      w ||| (code[pc+i]!.toUInt32 <<< (8*i).toUInt32)) (0 : UInt32)
    match decode_raw_inst word.toBitVec with
    | some inst => return (4,armMnemonic inst)
    | none => return (4,s!".inst 0x{hex word.toNat 8} (outside decoder)")

/-- Walk whole instructions, never guessing an x86 length from an opcode.
Offsets remain relative to the checked module, including any runtime prefix. -/
private def listing (ir : SinterModule) (rt : Nat) (code : ByteArray)
    (offsets : Array (Nat × Array Nat)) (x86 : Bool) : Except String String := do
  let isa := if x86 then "x86-64" else "ARM64"
  let width := if x86 then 32 else 13
  let mut rows := #[s!"{isa}  {code.size} B [CERTIFIED]  user functions at module offsets"]
  for i in [rt:ir.funcs.size] do
    let (entry,blocks) := offsets[i]!
    let stop := (offsets[i+1]?.map Prod.fst).getD code.size
    rows := rows.push s!"f{i-rt} {ir.funcs[i]!.name} +0x{hex entry 8} ({stop-entry} B)"
    let mut pc := entry
    for _ in [entry:stop] do
      if pc == stop then break
      if let some b := blocks.toList.idxOf? pc then rows := rows.push s!"  bb{b} +0x{hex pc 8}"
      let (len,op) ← decodeAt code pc x86
      if len == 0 || pc + len > stop || blocks.any (fun b => pc < b && b < pc+len) then
        throw s!"instruction crosses a certified boundary at +0x{hex pc 8}"
      let bytes := String.intercalate " " ((code.extract pc (pc+len)).data.toList.map fun b => hex b.toNat 2)
      let pad := String.ofList (List.replicate (width - bytes.length) ' ')
      rows := rows.push s!"  {hex pc 8}  {bytes}{pad}{op}"
      pc := pc + len
  return String.intercalate "\n" rows.toList

elab "#sinter_asm " id:ident : command => do
  let i ← reflectInput id
  match ← inspectPipeline i with
  | .error e => throwErrorAt id "{e.step}: {e.reason}"
  | .ok (out,note) =>
    let p := out.image
    let rt := p.ir.funcs.size - p.rc.funcs.length
    let x := listing p.ir rt p.x (p.xw.funcs.map fun f => (f.entryOff,f.blkOffs)) true
    let a := listing p.ir rt p.a (p.aw.funcs.map fun f => (f.entryOff,f.blkOffs)) false
    match x,a with
    | .ok xs,.ok as => logInfo m!"{i.name} · {note}\n{xs}\n{as}"
    | .error e,_ | _,.error e => throwErrorAt id "{e}"

end Sinter.Elab
