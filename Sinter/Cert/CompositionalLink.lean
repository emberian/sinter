/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative
import Sinter.Perceus.RcSound
import Sinter.Vat.MicroVat

/-!
# Separate compilation and a revocable foreign interface

A symbol is a stable UInt16 procedure number, shared by the compiler and loader.
Open images have typed trap stubs. Linking replaces stubs by definitions without
changing a single call operand. The open semantics also accepts host handlers.
Specifications describe observations at each export, including traps and timeout.

The native checkers establish structural certificates. See the two projections
example below for why transferring observations to CPU executions requires an
additional simulation. The foreign semantics concerns calls through the wrappers.
-/

set_option autoImplicit false
namespace Sinter.Cert.CompositionalLink
open Sinter.Ir Sinter.Perceus Sinter.Vat Sinter.Backend

/-! ## Typed symbols and linear view effects -/

structure ExternSig where
  slot : UInt16
  name : String
  params : List ValTy
  result : ValTy
  borrow : Option UInt16 := none
  quantity : WireQty := .one
  preservesPrivateHeap : Bool := true
  mayReenter : Bool := false
  deriving DecidableEq, Inhabited

abbrev ImportSig := ExternSig
abbrev ExportSig := ExternSig

structure OpenComponent where
  imports : List ImportSig
  defs : List (ExportSig × SinterFunc)
  privateArenas : List UInt16
  entry : UInt16

def OpenComponent.exports (c : OpenComponent) := c.defs.map Prod.fst

inductive LinkError where
  | duplicate | incompatible | arenaOverlap | malformed | unresolved
  deriving DecidableEq

private def stub (s : ExternSig) : SinterFunc :=
  let n := s.params.length
  SinterFunc.ofSlots s.name n.toUInt8 s.result (s.params ++ [ValTy.tok]).toArray
    #[⟨0, 1, 0, n.toUInt8, n.toUInt16⟩] #[.trap 255]
    ((List.range n).map Nat.toUInt16).toArray

def image (c : OpenComponent) : SinterModule :=
  let n := (c.exports ++ c.imports).foldl (fun k s => max k (s.slot.toNat + 1)) 0
  let fs := (List.range n).map fun i =>
    match c.defs.find? (fun d => d.1.slot.toNat == i) with
    | some d => d.2
    | none => stub ((c.imports.find? fun s => s.slot.toNat == i).getD
        { slot := i.toUInt16, name := "", params := [], result := .i64 })
  { funcs := fs.toArray, entryFunc := c.entry }

private def typesAt (f : SinterFunc) (off : UInt16) (n : UInt8) : Option (List ValTy) :=
  (f.getArgs off n).bind (fun rs => rs.mapM (regTy? f))

def hasABI (s : ExternSig) (f : SinterFunc) : Bool :=
  match f.blocks[0]? with
  | none => false
  | some b => f.name == s.name && f.arity.toNat == s.params.length &&
      typesAt f b.paramsOff b.paramsCnt == some s.params && f.retTy == s.result &&
      regTy? f b.tokParam == some .tok && s.quantity == .one

private def legalOp (c : OpenComponent) (s : ExternSig) (f : SinterFunc) (op : SinterSlot) : Bool :=
  let allowed := fun i => c.privateArenas.contains i || s.borrow == some i
  let callOK := fun id off n => (c.exports ++ c.imports).any fun t =>
    t.slot == id && typesAt f off n == some t.params &&
    (t.borrow.isNone || t.borrow == s.borrow) &&
    (!t.mayReenter || s.mayReenter) && (!s.preservesPrivateHeap || t.preservesPrivateHeap)
  match op with
  | .call _ _ _ id off n _ | .tailCall id off n _ => callOK id off n
  | .atomicLoad64 _ _ _ i .. | .sliceLoad _ _ _ i .. | .viewLen _ i _ => allowed i
  | .atomicStore64 _ _ i .. | .atomicCas64 _ _ _ i .. | .atomicRmw64 _ _ _ _ i ..
  | .atomicOr64 _ i .. | .sliceStore _ _ i .. => allowed i && (!s.preservesPrivateHeap || s.borrow == some i)
  | .shapeGuard .. | .shapeLoad .. | .shapeStore .. => false
  | _ => true

private def validDecls (c : OpenComponent) : Bool :=
  let all := c.exports ++ c.imports
  c.exports.any (fun s => s.slot == c.entry) &&
  all.all (fun s => s.params.length < 256 && s.quantity == .one &&
    s.result != .tok && s.result != .shapeGuard &&
    s.params.all (fun t => t != .tok && t != .shapeGuard) &&
    !(s.borrow.any c.privateArenas.contains) &&
    all.all (fun t => (t.slot != s.slot && t.name != s.name) || decide (t = s))) &&
  c.defs.all fun (s, f) =>
    hasABI s f && f.decodeAllSlots.any (·.all (legalOp c s f))

/-- Check the actual bytes, block headers and type tables at the assigned slot. -/
private def sameFn (f g : SinterFunc) : Bool :=
  decide (f.name = g.name ∧ f.arity = g.arity ∧ f.numRegs = g.numRegs ∧
    f.numOps = g.numOps ∧ f.retTy = g.retTy ∧ f.opsSlab.data = g.opsSlab.data ∧ f.opExt = g.opExt ∧
    f.argsSlab.data = g.argsSlab.data ∧ f.blocks = g.blocks ∧ f.regTypes = g.regTypes)

private def installed (m : SinterModule) (d : ExternSig × SinterFunc) : Bool :=
  (m.funcs[d.1.slot.toNat]?).any fun f => sameFn f d.2 && hasABI d.1 f

def wellFormed (c : OpenComponent) : Bool :=
  validDecls c && decide (c.exports.map ExternSig.slot).Nodup &&
  checkModuleWf (image c) && c.defs.all (installed (image c))

def merge (a b : OpenComponent) : OpenComponent :=
  let out := a.exports ++ b.exports
  { imports := (a.imports ++ b.imports).filter (fun s => !(out.contains s))
    defs := a.defs ++ b.defs
    privateArenas := a.privateArenas ++ b.privateArenas
    entry := a.entry }

def linkComponents (a b : OpenComponent) : Except LinkError OpenComponent :=
  let c := merge a b
  if a.privateArenas.any b.privateArenas.contains then .error .arenaOverlap
  else if !(decide (c.exports.map ExternSig.slot).Nodup) then .error .duplicate
  else if !validDecls c then .error .incompatible
  else if wellFormed a && wellFormed b && wellFormed c then .ok c
  else .error .malformed

def closeComponent (c : OpenComponent) : Except LinkError SinterModule :=
  if c.imports.isEmpty then
    if wellFormed c then .ok (image c) else .error .malformed
  else .error .unresolved

/-! ## A pair of mutually importing components

The entry forwards the packet offset to the plugin. The plugin loads one
byte and tail-calls the scalar validator. The latter is also a callback. -/

def validateSig : ExternSig := ⟨0, "validate", [.i64], .i64, none, .one, true, false⟩
def pluginSig : ExternSig := ⟨1, "packet", [.i64], .i64, some 0, .one, true, true⟩
def entrySig : ExternSig := { pluginSig with slot := 2, name := "dispatch" }

def validator : SinterFunc :=
  SinterFunc.ofSlots "validate" 1 .i64 #[.i64, .tok, .i64] #[⟨0, 2, 0, 1, 1⟩]
    #[.aluImm .and64 2 0 127, .ret .i64 2 1] #[0]

def packet : SinterFunc :=
  SinterFunc.ofSlots "packet" 1 .i64 #[.i64, .tok, .i64] #[⟨0, 2, 0, 1, 1⟩]
    #[.sliceLoad .w8 true 2 0 0 1 0, .tailCall 0 1 1 1] #[0, 2]

def dispatch : SinterFunc :=
  SinterFunc.ofSlots "dispatch" 1 .i64 #[.i64, .tok] #[⟨0, 1, 0, 1, 1⟩]
    #[.tailCall 1 0 1 1] #[0]

def library : OpenComponent := ⟨[pluginSig], [(entrySig, dispatch), (validateSig, validator)], [3], 2⟩
def plugin : OpenComponent := ⟨[validateSig], [(pluginSig, packet)], [4], 1⟩
def linked := merge library plugin
def binaryIR := image linked

set_option maxRecDepth 32768 in
theorem sampleLink :
    linkComponents library plugin = .ok linked ∧ closeComponent linked = .ok binaryIR ∧
    checkModuleWf binaryIR = true ∧
    evalModule 5 binaryIR [0] #[sampleArena0] = some (.returned 10 #[sampleArena0] []) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem tooth_link_refusals :
    closeComponent library = .error .unresolved ∧
    linkComponents library { plugin with privateArenas := [3] } = .error .arenaOverlap ∧
    linkComponents library { plugin with imports := [{ validateSig with mayReenter := true }] } =
      .error .incompatible ∧
    linkComponents library { plugin with imports := [{ validateSig with params := [.f64] }] } =
      .error .incompatible := ⟨rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms sampleLink
#trjitt_verify_axioms tooth_link_refusals

/-! ## What can be inferred from the native checkers?

Both projections have the same ABI. Treating both inputs as erased gives
the same prologue and return template. This is a functional correctness test
for the certificate interface, independent of the choice of CPU semantics. -/

private def projection (r : VReg) : SinterFunc :=
  SinterFunc.ofSlots "project" 2 .i64 #[.i64, .i64, .tok] #[⟨0, 1, 0, 2, 2⟩]
    #[.ret .i64 r 2] #[0, 1]

private def projectSig : ExternSig :=
  { name := "project", slot := 0, params := [.i64, .i64], result := .i64 }

private def forward : SinterFunc :=
  SinterFunc.ofSlots "forward" 2 .i64 #[.i64, .i64, .tok] #[⟨0, 1, 0, 2, 2⟩]
    #[.tailCall 0 0 2 2] #[0, 1]

private def client : OpenComponent :=
  ⟨[projectSig], [({ projectSig with slot := 1, name := "forward" }, forward)], [], 1⟩

private def provider (r : VReg) : OpenComponent := ⟨[], [(projectSig, projection r)], [], 0⟩
private def projIR (r : VReg) : SinterModule := image (merge client (provider r))

private def erasedPlan : AllocPlan :=
  { locs := #[.erased, .erased, .erased], numSpills := 0, numPhysUsed := 0, liveAtObs := [] }

private def projX : ByteArray × X64.X64ModWitness :=
  let pro := X64.emitPrologue (projection 0) erasedPlan
  let body := X64.emitTermSlot (projection 0) erasedPlan #[0] #[pro.length] pro.length
    false false (.ret .i64 0 2)
  let start := pro.length + body.length
  let next := X64.emitPrologue forward erasedPlan
  let pc := start + next.length
  let jump := X64.emitTermSlot forward erasedPlan #[0,start] #[pc] pc false false (.tailCall 0 0 2 2)
  (((pro ++ body ++ next ++ jump).write (CodeBuf.empty 64)).bytes,
    ⟨#[⟨erasedPlan, 0, #[pro.length], #[(false,false)]⟩,
       ⟨erasedPlan, start, #[pc], #[(false,false)]⟩], #[]⟩)

private def projA : ByteArray × Arm64.Arm64ModWitness :=
  let pro := Arm64.emitPrologue (projection 0) erasedPlan
  let body := Arm64.emitTermSlot (projection 0) erasedPlan #[0] #[pro.length] pro.length
    (.ret .i64 0 2)
  let start := pro.length + body.length
  let next := Arm64.emitPrologue forward erasedPlan
  let pc := start + next.length
  let jump := Arm64.emitTermSlot forward erasedPlan #[0,start] #[pc] pc (.tailCall 0 0 2 2)
  (((pro ++ body ++ next ++ jump).write (CodeBuf.empty 64)).bytes,
    ⟨#[⟨erasedPlan, 0, #[pro.length]⟩, ⟨erasedPlan, start, #[pc]⟩], #[]⟩)

set_option maxRecDepth 32768 in
theorem tooth_native_projection :
    linkComponents client (provider 0) = .ok (merge client (provider 0)) ∧
    linkComponents client (provider 1) = .ok (merge client (provider 1)) ∧
    closeComponent (merge client (provider 0)) = .ok (projIR 0) ∧
    closeComponent (merge client (provider 1)) = .ok (projIR 1) ∧
    checkNativeModuleX64 (projIR 0) projX.1 projX.2 = false ∧
    checkNativeModuleX64 (projIR 1) projX.1 projX.2 = false ∧
    checkNativeModuleArm64 (projIR 0) projA.1 projA.2 = false ∧
    checkNativeModuleArm64 (projIR 1) projA.1 projA.2 = false ∧
    evalModule 2 (projIR 0) [8,9] #[] = some (.returned 8 #[] []) ∧
    evalModule 2 (projIR 1) [8,9] #[] = some (.returned 9 #[] []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- With two valid procedures the same image can be entered at either
-- symbol. The bare byte array does not identify which one the caller chose.
private def projections (entry : UInt16) : SinterModule :=
  { funcs := #[projection 0, projection 1], entryFunc := entry }

private def bothX := X64.emitModuleX64 (projections 0)
private def bothA := Arm64.emitModuleArm64 (projections 0)

set_option maxRecDepth 65536 in
/-- Even at a fixed ABI input, execution requires an entry point. -/
theorem no_checker_only_execution (observe : ByteArray → UInt64) :
    (∃ m code w y, checkNativeModuleX64 m code w = true ∧
      evalModule 2 m [8,9] #[] = some (.returned y #[] []) ∧ observe code ≠ y) ∧
    (∃ m code w y, checkNativeModuleArm64 m code w = true ∧
      evalModule 2 m [8,9] #[] = some (.returned y #[] []) ∧ observe code ≠ y) := by
  have hx : (match bothX with
      | some (code, w) => checkNativeModuleX64 (projections 0) code w &&
          checkNativeModuleX64 (projections 1) code w
      | none => false) = true := by decide +kernel
  have ha : (match bothA with
      | some (code, w) => checkNativeModuleArm64 (projections 0) code w &&
          checkNativeModuleArm64 (projections 1) code w
      | none => false) = true := by decide +kernel
  have r : evalModule 2 (projections 0) [8,9] #[] = some (.returned 8 #[] []) := rfl
  have r' : evalModule 2 (projections 1) [8,9] #[] = some (.returned 9 #[] []) := rfl
  obtain ⟨⟨cx, wx⟩, ex⟩ := Option.isSome_iff_exists.mp (show bothX.isSome = true by decide +kernel)
  obtain ⟨⟨ca, wa⟩, ea⟩ := Option.isSome_iff_exists.mp (show bothA.isSome = true by decide +kernel)
  rw [ex] at hx
  rw [ea] at ha
  simp only [Bool.and_eq_true] at hx ha
  obtain ⟨x, x'⟩ := hx
  obtain ⟨a, a'⟩ := ha
  constructor
  · by_cases h : observe cx = 8
    · exact ⟨_, _, _, _, x', r', by rw [h]; decide⟩
    · exact ⟨_, _, _, _, x, r, h⟩
  · by_cases h : observe ca = 8
    · exact ⟨_, _, _, _, a', r', by rw [h]; decide⟩
    · exact ⟨_, _, _, _, a, r, h⟩

#trjitt_verify_axioms tooth_native_projection
#trjitt_verify_axioms no_checker_only_execution

/-- A supplementary check for the discrepancy above. Real SSA values
    must have storage. This condition alone is not a CPU simulation. -/
def storageOK (f : SinterFunc) (plan : AllocPlan) : Bool :=
  (List.range f.regTypes.size).all fun j =>
    f.regTypes[j]! == .tok || f.regTypes[j]! == .shapeGuard ||
      plan.locs[j]?.any (· != .erased)

def checkStorage (m : SinterModule) (plans : Array AllocPlan) : Bool :=
  (List.range m.funcs.size).all fun i => plans[i]?.any (storageOK m.funcs[i]!)

def checkLinkedX64 (m : SinterModule) (code : ByteArray) (w : X64.X64ModWitness) : Bool :=
  checkNativeModuleX64 m code w && checkStorage m (w.funcs.toList.map (·.alloc)).toArray

def checkLinkedArm64 (m : SinterModule) (code : ByteArray) (w : Arm64.Arm64ModWitness) : Bool :=
  checkNativeModuleArm64 m code w && checkStorage m (w.funcs.toList.map (·.alloc)).toArray

theorem checkStorage_sound {m : SinterModule} {plans : Array AllocPlan}
    (ok : checkStorage m plans = true) (i j : Nat) (hi : i < m.funcs.size)
    (hj : j < m.funcs[i]!.regTypes.size) (val : m.funcs[i]!.regTypes[j]! ≠ .tok)
    (real : m.funcs[i]!.regTypes[j]! ≠ .shapeGuard) :
    ∃ p loc, plans[i]? = some p ∧ p.locs[j]? = some loc ∧ loc ≠ RegLoc.erased := by
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  cases hp : plans[i]? with
  | none => simp [hp] at h
  | some p =>
    simp only [hp, Option.any] at h
    have atj := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    cases hl : p.locs[j]? with
    | none => simp [val, real, hl] at atj
    | some l =>
      simp [val, real, hl] at atj
      exact ⟨p, l, rfl, hl, atj⟩

set_option maxRecDepth 32768 in
theorem tooth_erased_parameters_refused :
    checkLinkedX64 (projIR 0) projX.1 projX.2 = false ∧
    checkLinkedArm64 (projIR 1) projA.1 projA.2 = false ∧
    (match X64.emitModuleX64 binaryIR with
     | some (code, w) => checkLinkedX64 binaryIR code w
     | none => false) = true ∧
    (match Arm64.emitModuleArm64 binaryIR with
     | some (code, w) => checkLinkedArm64 binaryIR code w
     | none => false) = true := by decide +kernel

#trjitt_verify_axioms checkStorage_sound
#trjitt_verify_axioms tooth_erased_parameters_refused

/-! ## Open semantics and horizontal substitution

The handler table has one optional host function per symbol. Host functions
here see the callee's argument registers and can supply arbitrary return words.
Mach definitions in the environment can themselves make calls and tail calls.
The stateful foreign protocol is developed separately below. -/

structure Environment where
  code : SinterModule
  handlers : UInt16 → Option (Array UInt64 → UInt64) := fun _ => none

def Environment.tick (e : Environment) (st : ExecState) : Option StepOutcome :=
  match e.handlers st.funcId with
  | none => stepState e.code st
  | some h =>
    let v := h st.regs
    match st.frames with
    | [] => some (.returned v st.arenas st.snaps)
    | f :: fs => some (.next { st with
        funcId := f.callerFunc, blkId := f.callerBlk, pc := f.resumePc, frames := fs
        regs := f.callerRegs.setIfInBounds f.retDst.toNat v
        regsHi := f.callerRegsHi.setIfInBounds f.retDst.toNat 0 })

def Environment.run (e : Environment) : Nat → ExecState → Option StepOutcome
  | 0, _ => none
  | k+1, st =>
    match e.tick st with
    | some (.next st') => e.run k st'
    | result => result

def Environment.eval (e : Environment) (i : UInt16) (k : Nat) (xs : List UInt64)
    (vs : Array ArenaView) : Option StepOutcome :=
  match e.code.funcs[i.toNat]? with
  | none => none
  | some f =>
    if hb : 0 < f.blocks.size then
      let b := f.blocks[0]
      match f.getArgs b.paramsOff b.paramsCnt with
      | some rs =>
        if rs.length == xs.length then
          let regs := (rs.zip xs).foldl (fun acc (r,x) =>
            if r.toNat < acc.size then acc.set! r.toNat x else acc)
            (Array.replicate f.numRegs.toNat 0)
          e.run k ⟨i, 0, b.startOp, regs, #[], [], vs, []⟩
        else none
      | none => none
    else none

def closedEnv (m : SinterModule) : Environment := { code := m }

private theorem run_closed (m : SinterModule) (k : Nat) (st : ExecState) :
    (closedEnv m).run k st = runSteps k m st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    rw [Environment.run, runSteps]
    simp only [Environment.tick, closedEnv]
    cases stepState m st with
    | none => rfl
    | some o => cases o <;> first | rfl | apply ih

#trjitt_verify_axioms run_closed

theorem eval_closed (m : SinterModule) (i : UInt16) (k : Nat) (xs : List UInt64)
    (vs : Array ArenaView) :
    (closedEnv m).eval i k xs vs = evalModule k { m with entryFunc := i } xs vs := by
  have steps (n : Nat) (st : ExecState) :
      runSteps n m st = runSteps n { m with entryFunc := i } st := by
    induction n generalizing st with
    | zero => rfl
    | succ n ih =>
      rw [runSteps, runSteps, show stepState { m with entryFunc := i } st = stepState m st from rfl]
      cases stepState m st with
      | none => rfl
      | some o => cases o <;> first | rfl | apply ih
  unfold Environment.eval evalModule
  simp only [run_closed, steps]
  simp only [closedEnv]
  by_cases hi : i.toNat < m.funcs.size
  · rw [getElem?_pos m.funcs i.toNat hi, dite_eq_left hi]
    rfl
  · rw [getElem?_neg m.funcs i.toNat hi, dite_eq_right hi]

#trjitt_verify_axioms eval_closed

def Provides (m : SinterModule) (s : ExternSig) : Prop :=
  ∃ f, m.funcs[s.slot.toNat]? = some f ∧ hasABI s f = true

structure Admissible (c : OpenComponent) (e : Environment) : Prop where
  wf : checkModuleWf e.code = true
  localCode : ∀ d ∈ c.defs, installed e.code d = true ∧ e.handlers d.1.slot = none
  imports : ∀ s ∈ c.imports, Provides e.code s

structure Contract where
  sig : ExternSig
  post : Nat → List UInt64 → Array ArenaView → Option StepOutcome → Prop

abbrev OpenSpec := List Contract
def composeSpec (a b : OpenSpec) : OpenSpec := a ++ b

def Satisfies (spec : OpenSpec) (e : Environment) : Prop :=
  ∀ p ∈ spec, ∀ fuel args views, p.post fuel args views (e.eval p.sig.slot fuel args views)

def OpenRefines (spec : OpenSpec) (c : OpenComponent) : Prop :=
  spec.map Contract.sig = c.exports ∧ ∀ e, Admissible c e → Satisfies spec e

def hostEnv (f : UInt64 → UInt64) : Environment :=
  { code := image library
    handlers := fun i => if i == pluginSig.slot then some (fun rs => f rs[0]!) else none }

set_option maxRecDepth 8192 in
/-- The imported handler actually receives the forwarded argument.
    Its return value determines the open program's result. -/
theorem sample_open_handler (f : UInt64 → UInt64) (x : UInt64) (vs : Array ArenaView) :
    Admissible library (hostEnv f) ∧
    (hostEnv f).eval 2 2 [x] vs = some (.returned (f x) vs []) := by
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · intro d hd
    simp only [library, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨stub pluginSig, rfl, rfl⟩
  · change (hostEnv f).run 2 ⟨2,0,0,#[x,0],#[],[],vs,[]⟩ = _
    have call : stepState (hostEnv f).code ⟨2,0,0,#[x,0],#[],[],vs,[]⟩ =
        some (.next ⟨1,0,0,#[x,0],#[0,0],[],vs,[]⟩) := by
      have h0 : (hostEnv f).code.funcs[(2 : UInt16).toNat]? = some dispatch := rfl
      have h1 : (hostEnv f).code.funcs[(1 : UInt16).toNat]? = some (stub pluginSig) := rfl
      obtain ⟨i0, f0⟩ := getElem?_eq_some_iff.mp h0
      obtain ⟨i1, f1⟩ := getElem?_eq_some_iff.mp h1
      have hd : (0 : UInt16).toNat < dispatch.blocks.size := by decide
      have hs : 0 < (stub pluginSig).blocks.size := by decide
      have op : dispatch.getSlot? (0 : UInt32).toNat = some (.tailCall 1 0 1 1) := rfl
      simp only [stepState, i0, i1, f0, f1, hd, hs, op, ↓reduceDIte]
      rfl
    rw [Environment.run, Environment.tick]
    have noneAt : (hostEnv f).handlers 2 = none := rfl
    simp only [noneAt, call]
    rfl

#trjitt_verify_axioms sample_open_handler

private theorem supplied {c : OpenComponent} {e : Environment} (h : Admissible c e)
    (s : ExternSig) (hs : s ∈ c.exports) : Provides e.code s := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
  have hi := (h.localCode d hd).1
  unfold installed at hi
  cases hf : e.code.funcs[d.1.slot.toNat]? with
  | none => simp [hf] at hi
  | some f =>
    simp [hf] at hi
    exact ⟨f, hf, hi.2⟩

#trjitt_verify_axioms supplied

private theorem restrictEnv {a b : OpenComponent} {e : Environment}
    (h : Admissible (merge a b) e) : Admissible a e ∧ Admissible b e := by
  have resolve (s : ExternSig) (hs : s ∈ a.imports ++ b.imports) : Provides e.code s := by
    by_cases hs' : s ∈ a.exports ++ b.exports
    · exact supplied h s (by simpa [merge, OpenComponent.exports] using hs')
    · apply h.imports
      exact List.mem_filter.mpr ⟨hs, by simp [hs']⟩
  exact ⟨⟨h.wf, fun d hd => h.localCode d (List.mem_append_left _ hd),
           fun s hs => resolve s (List.mem_append_left _ hs)⟩,
         ⟨h.wf, fun d hd => h.localCode d (List.mem_append_right _ hd),
           fun s hs => resolve s (List.mem_append_right _ hs)⟩⟩

#trjitt_verify_axioms restrictEnv

theorem link_sound {a b c : OpenComponent} (h : linkComponents a b = .ok c) :
    c = merge a b ∧ wellFormed a = true ∧ wellFormed b = true ∧
    checkModuleWf (image c) = true ∧ ∀ i ∈ a.privateArenas, i ∉ b.privateArenas := by
  unfold linkComponents at h
  dsimp only at h
  split at h
  · contradiction
  next dis =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    next hw =>
      injection h with eq
      subst c
      simp only [Bool.and_eq_true] at hw
      have hc := hw.2
      simp only [wellFormed, Bool.and_eq_true] at hc
      simpa using And.intro hw.1.1 (And.intro hw.1.2 (And.intro hc.1.2
        (show ∀ i ∈ a.privateArenas, i ∉ b.privateArenas from by simpa using dis)))

theorem horizontal {a b c : OpenComponent} {p q : OpenSpec}
    (ha : OpenRefines p a) (hb : OpenRefines q b) (h : linkComponents a b = .ok c) :
    OpenRefines (composeSpec p q) c := by
  rw [(link_sound h).1]
  constructor
  · rw [composeSpec, List.map_append, ha.1, hb.1]
    simp [merge, OpenComponent.exports]
  intro e he spec hs
  have hr := restrictEnv he
  rcases List.mem_append.mp hs with l | r
  · exact ha.2 e hr.1 spec l
  · exact hb.2 e hr.2 spec r

theorem seal_sound {c : OpenComponent} {m : SinterModule} (h : closeComponent c = .ok m) :
    c.imports = [] ∧ m.entryFunc = c.entry ∧ Admissible c (closedEnv m) := by
  unfold closeComponent at h
  split at h <;> try contradiction
  next hi =>
    split at h <;> try contradiction
    next hw =>
      injection h with eq
      subst m
      simp only [wellFormed, Bool.and_eq_true] at hw
      have emp := List.isEmpty_iff.mp hi
      exact ⟨emp, rfl, hw.1.2, fun d hd => ⟨List.all_eq_true.mp hw.2 d hd, rfl⟩,
        fun s hs => by simp [emp] at hs⟩

#trjitt_verify_axioms link_sound
#trjitt_verify_axioms horizontal
#trjitt_verify_axioms seal_sound

/-! ## Component proofs and vertical composition -/

private theorem body_at {c : OpenComponent} {e : Environment} (h : Admissible c e)
    (s : ExternSig) (f : SinterFunc) (hd : (s, f) ∈ c.defs) :
    e.code.funcs[s.slot.toNat]? = some f ∧ e.handlers s.slot = none := by
  obtain ⟨hi, hn⟩ := h.localCode (s, f) hd
  refine ⟨?_, hn⟩
  unfold installed at hi
  dsimp only at hi
  cases hg : e.code.funcs[s.slot.toNat]? with
  | none => simp [hg] at hi
  | some g =>
    simp [hg, sameFn] at hi
    have heq : g = f := by
      rcases g with ⟨_, _, _, _, _, ⟨_⟩, _, ⟨_⟩, _, _⟩
      rcases f with ⟨_, _, _, _, _, ⟨_⟩, _, ⟨_⟩, _, _⟩
      simp only at hi
      simp [hi.1]
    rw [heq]

#trjitt_verify_axioms body_at

def validateContract : Contract :=
  ⟨validateSig, fun k xs vs result =>
    ∀ x n, xs = [x] → k = n + 2 → result = some (.returned (x &&& 127) vs [])⟩

def dispatchContract : Contract :=
  ⟨entrySig, fun _ xs _ result => xs.length ≠ 1 → result = none⟩

def packetContract : Contract :=
  ⟨pluginSig, fun k xs vs result =>
    ∀ x n, xs = [x] → k = n + 1 → vs = #[] → result = some (.trapped 2 #[] [])⟩

theorem library_refines : OpenRefines [dispatchContract, validateContract] library := by
  refine ⟨rfl, ?_⟩
  intro e h p hp k xs vs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have hd := (body_at h entrySig dispatch (by simp [library])).1
    intro hx
    unfold Environment.eval
    simp only [dispatchContract, hd]
    change (if (1 : Nat) == xs.length then _ else none) = none
    simp [Ne.symm hx]
  · obtain ⟨hf, hn⟩ := body_at h validateSig validator (by simp [library])
    intro x n hxs hk
    subst xs k
    unfold Environment.eval
    simp only [validateContract, hf]
    change e.run (n+2) ⟨validateSig.slot, 0, 0, #[x,0,0], #[], [], vs, []⟩ = _
    obtain ⟨hi, he⟩ := getElem?_eq_some_iff.mp hf
    rw [Environment.run, Environment.tick]
    simp only [hn, stepState, hi, ↓reduceDIte, he]
    change e.run (n+1) ⟨validateSig.slot, 0, 1, #[x,0,x &&& 127], #[], [], vs, []⟩ = _
    rw [Environment.run, Environment.tick]
    simp only [hn, stepState, hi, ↓reduceDIte, he]
    rfl

theorem plugin_refines : OpenRefines [packetContract] plugin := by
  refine ⟨rfl, ?_⟩
  intro e h p hp k xs vs
  obtain rfl := List.mem_singleton.mp hp
  obtain ⟨hf, hn⟩ := body_at h pluginSig packet (by simp [plugin])
  intro x n hx hk hv
  subst xs k vs
  unfold Environment.eval
  simp only [packetContract, hf]
  change e.run (n+1) ⟨pluginSig.slot, 0, 0, #[x,0,0], #[], [], #[], []⟩ = _
  obtain ⟨hi, he⟩ := getElem?_eq_some_iff.mp hf
  rw [Environment.run, Environment.tick]
  simp only [hn, stepState, hi, ↓reduceDIte, he]
  rfl

#trjitt_verify_axioms library_refines
#trjitt_verify_axioms plugin_refines

def ClosedRefines (p : OpenSpec) (m : SinterModule) : Prop :=
  ∀ t ∈ p, ∀ k xs vs, t.post k xs vs (evalModule k { m with entryFunc := t.sig.slot } xs vs)

/-- A return observation includes the public memory. No correspondence between
    machine instruction counts and SSA steps is required. -/
abbrev NativeReturns :=
  ByteArray → UInt16 → List UInt64 → Array ArenaView → UInt64 → Array ArenaView → Prop

def Simulates (run : NativeReturns) (code : ByteArray) (m : SinterModule) : Prop :=
  ∀ i xs vs y ws, run code i xs vs y ws →
    ∃ k snaps, evalModule k { m with entryFunc := i } xs vs = some (.returned y ws snaps)

def NativeRefines (run : NativeReturns) (code : ByteArray) (m : SinterModule) (spec : OpenSpec) : Prop :=
  ∀ t ∈ spec, ∀ xs vs y ws, run code t.sig.slot xs vs y ws →
    ∃ k snaps, evalModule k { m with entryFunc := t.sig.slot } xs vs = some (.returned y ws snaps) ∧
      t.post k xs vs (some (.returned y ws snaps))

theorem transfer_returns {m : SinterModule} {p : OpenSpec} (h : ClosedRefines p m)
    (run : NativeReturns) (code : ByteArray) (sim : Simulates run code m) :
    NativeRefines run code m p := by
  intro t ht xs vs y ws ret
  obtain ⟨k, snaps, hr⟩ := sim _ _ _ _ _ ret
  exact ⟨k, snaps, hr, hr ▸ h t ht k xs vs⟩

def CertifiedX64 (p : OpenSpec) (m : SinterModule) (code : ByteArray) (w : X64.X64ModWitness) : Prop :=
  ClosedRefines p m ∧ w.funcs.size = m.funcs.size ∧
  (∀ i, i < m.funcs.size → checkAllocNonAliasing m.funcs[i]! w.funcs[i]!.alloc 10 = true) ∧
  (∀ o ∈ w.observeTable.toList, o.nativeOff.toNat ≤ code.size) ∧
  ∀ run, Simulates run code m → NativeRefines run code m p

def CertifiedArm64 (p : OpenSpec) (m : SinterModule) (code : ByteArray) (w : Arm64.Arm64ModWitness) : Prop :=
  ClosedRefines p m ∧ w.funcs.size = m.funcs.size ∧ code.size % 4 = 0 ∧
  (∀ o ∈ w.observeTable.toList, o.nativeOff.toNat ≤ code.size ∧ o.nativeOff.toNat % 4 = 0) ∧
  ∀ run, Simulates run code m → NativeRefines run code m p

set_option maxRecDepth 32768 in
theorem linked_certificates :
    (match X64.emitModuleX64 binaryIR with
     | some (code, w) => checkNativeModuleX64 binaryIR code w
     | none => false) = true ∧
    (match Arm64.emitModuleArm64 binaryIR with
     | some (code, w) => checkNativeModuleArm64 binaryIR code w
     | none => false) = true := by decide +kernel

/-- The two certificate implications are independent. Both use the same
    horizontal proof and the same elimination of the empty handler table. -/
theorem ccc_horizontal_vertical_link_sound {a b c : OpenComponent} {p q : OpenSpec}
    (ha : OpenRefines p a) (hb : OpenRefines q b) (h : linkComponents a b = .ok c) :
    OpenRefines (composeSpec p q) c ∧
    ∀ m, closeComponent c = .ok m →
      checkModuleWf m = true ∧ ClosedRefines (composeSpec p q) m ∧
      (∀ code w, checkNativeModuleX64 m code w = true → CertifiedX64 (composeSpec p q) m code w) ∧
      (∀ code w, checkNativeModuleArm64 m code w = true → CertifiedArm64 (composeSpec p q) m code w) := by
  have ho := horizontal ha hb h
  refine ⟨ho, ?_⟩
  intro m hc
  have adm := (seal_sound hc).2.2
  have closed : ClosedRefines (composeSpec p q) m := by
    intro t ht k xs vs
    rw [← eval_closed]
    exact ho.2 _ adm t ht k xs vs
  refine ⟨adm.wf, closed, ?_, ?_⟩
  · intro code w hx
    obtain ⟨_, sz, alloc, obs, _⟩ := checkNativeModuleX64_sound _ _ _ hx
    exact ⟨closed, sz, alloc, obs, fun run => transfer_returns closed run code⟩
  · intro code w hx
    obtain ⟨_, sz, align, _, obs, _⟩ := checkNativeModuleArm64_sound _ _ _ hx
    exact ⟨closed, sz, align, obs, fun run => transfer_returns closed run code⟩

theorem linked_validator (x : UInt64) (vs : Array ArenaView) :
    evalModule 2 { binaryIR with entryFunc := 0 } [x] vs =
      some (.returned (x &&& 127) vs []) := by
  have h := (ccc_horizontal_vertical_link_sound library_refines plugin_refines sampleLink.1).2
    binaryIR sampleLink.2.1
  exact h.2.1 validateContract (by simp [composeSpec]) 2 [x] vs x 0 rfl rfl

#trjitt_verify_axioms transfer_returns
#trjitt_verify_axioms linked_certificates
#trjitt_verify_axioms ccc_horizontal_vertical_link_sound
#trjitt_verify_axioms linked_validator

/-! ## Private objects and scalar conversions

Each compartment has one membrane and a stack of outstanding object roots.
Only the trusted owner releases roots, in reverse acquisition order. Revoking
the compartment unwinds the whole stack. The monotonically increasing serial
is independent of the address, and exhaustion fails closed. -/

inductive Scalar where
  | i64 (x : UInt64)
  | f64 (bits : UInt64)
  | v128 (lo hi : UInt64)

def Scalar.lower : Scalar → ValTy × List UInt64
  | .i64 x => (.i64, [x])
  | .f64 x => (.f64, [x])
  | .v128 x y => (.v128, [x, y])

def raiseScalar : ValTy × List UInt64 → Option Scalar
  | (.i64, [x]) => some (.i64 x)
  | (.f64, [x]) => some (.f64 x)
  | (.v128, [x, y]) => some (.v128 x y)
  | _ => none

theorem scalar_roundtrip (v : Scalar) : raiseScalar v.lower = some v := by cases v <;> rfl
#trjitt_verify_axioms scalar_roundtrip

structure Seal where
  key : CapHandle
  addr : HeapAddr

structure CapSealTable where
  rows : List Seal := []
  serial : Nat := 0

structure BorrowedSlice where
  index : UInt32
  generation : UInt16
  deriving DecidableEq

structure LFBoundary where
  leanHeap : RcHeap
  sealTable : CapSealTable
  sharedViews : Array ArenaView
  membrane : MembraneBank
  domain : UInt8
  epoch : Nat := 0
  lent : Option BorrowedSlice := none
  depth : Nat := 0
  state : UInt64 × UInt64 := (0, 0)

def live (b : LFBoundary) : Bool :=
  b.domain.toNat < 64 &&
  b.membrane.ancMask[b.domain.toNat]?.any fun mask =>
    (mask &&& (1 <<< b.domain.toUInt64)) != 0 &&
    (mask &&& b.membrane.revokedMask) == 0

private def objectKey (n : Nat) : CapHandle :=
  ⟨1, rightRead ||| rightInvoke, n.toUInt16, n.toUInt32⟩

/-- Only the L side may supply an RcVal. The output contains no address field. -/
def lowerOwned (b : LFBoundary) (v : RcVal) : Option (UInt64 × LFBoundary) :=
  match v with
  | .scalar x => some (x, b)
  | .ptr a =>
    let n := b.sealTable.serial
    if live b && n < 65536 then
      match b.leanHeap.dupVal (.ptr a) with
      | .error _ => none
      | .ok heap =>
        let key := objectKey n
        some (key.pack, { b with
          leanHeap := heap
          sealTable := ⟨⟨key, a⟩ :: b.sealTable.rows, n+1⟩ })
    else none

def resolve (b : LFBoundary) (raw : UInt64) (need : UInt8) : Option Seal :=
  if live b then
    b.sealTable.rows.find? fun s =>
      decide (s.key = CapHandle.unpack raw) && (s.key.rights &&& need) == need
  else none

def releaseSeal (b : LFBoundary) (raw : UInt64) : Option LFBoundary := do
  let s :: rest := b.sealTable.rows | none
  if s.key.pack != raw then none else
    let h ← (RcHeap.dropVal 1 b.leanHeap (.ptr s.addr)).toOption
    some { b with leanHeap := h, sealTable := { b.sealTable with rows := rest } }

private def unpinAll (h : RcHeap) : List Seal → Option RcHeap
  | [] => some h
  | s :: ss => (RcHeap.dropVal 1 h (.ptr s.addr)).toOption.bind (fun h' => unpinAll h' ss)

/-- Revocation is a management action, never a foreign operation on a raw address. -/
def revoke (b : LFBoundary) (ancestor : UInt8) : LFBoundary :=
  let r := { b with membrane := b.membrane.revoke ancestor }
  if live r then r else
    match unpinAll b.leanHeap b.sealTable.rows with
    | some h => { r with leanHeap := h, sealTable := { b.sealTable with rows := [] } }
    | none => r

def pins : List Seal → HeapAddr → Nat
  | [], _ => 0
  | s :: ss, p => valPtrRefs p (.ptr s.addr) + pins ss p

/-- A history of actual successful retains, starting from a closed Perceus heap. -/
inductive Retained (env : RcEnv) : RcHeap → List Seal → Prop where
  | initial {h} : ClosedRcInv h env → Retained env h []
  | push {h h' rows} (s : Seal) : Retained env h rows →
      h.dupVal (.ptr s.addr) = .ok h' → Retained env h' (s :: rows)

def seed : LFBoundary :=
  { leanHeap := (({} : RcHeap).allocFresh (.ctor 7 [])).2
    sealTable := {}, sharedViews := #[sampleArena0], membrane := MembraneBank.init64, domain := 0 }

def roots : RcEnv := ({} : RcEnv).bindOwned 0 (.ptr 0)
def pinned : LFBoundary :=
  { seed with leanHeap := { seed.leanHeap with cells := #[.live 2 (.ctor 7 [])] }
              sealTable := ⟨[⟨objectKey 0, 0⟩], 1⟩ }

set_option maxRecDepth 8192 in
theorem samplePin :
    lowerOwned seed (.ptr 0) = some ((objectKey 0).pack, pinned) ∧
    resolve pinned (objectKey 0).pack rightInvoke = some ⟨objectKey 0, 0⟩ ∧
    (releaseSeal pinned (objectKey 0).pack).map LFBoundary.leanHeap = some seed.leanHeap ∧
    (revoke pinned 0).leanHeap = seed.leanHeap ∧
    resolve (revoke pinned 0) (objectKey 0).pack rightRead = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem seed_owned : ClosedRcInv seed.leanHeap roots := by
  apply allocFresh_ctor_preserves_inv (h := {}) (env2 := {}) 7 [] 0
  · intro p
    simp [RcHeap.getCell, heapRefs, sumUpTo, listPtrRefs, envRefs, reuseRefs]
  · intro _ _ _ hm
    nomatch hm
  · intro _ _ hm
    nomatch hm

#trjitt_verify_axioms samplePin
#trjitt_verify_axioms seed_owned

private theorem dup_info {h h' : RcHeap} {a : HeapAddr}
    (dup : h.dupVal (.ptr a) = .ok h') :
    ∃ rc pl, rc ≥ 1 ∧ h.getCell a = .live rc pl ∧
      h' = h.setCell a (.live (rc+1) pl) := by
  simp only [RcHeap.dupVal] at dup
  split at dup <;> try contradiction
  next rc pl hc =>
    split at dup <;> try contradiction
    next pos =>
      injection dup with he
      exact ⟨rc, pl, by simp at pos; omega, hc, he.symm⟩

#trjitt_verify_axioms dup_info

theorem Retained.ownership {env : RcEnv} {h : RcHeap} {ss : List Seal}
    (hr : Retained env h ss) : RcOwnershipInv h (pins ss) env := by
  induction hr with
  | initial h => exact h
  | @push h h' ss s _ dup ih =>
    obtain ⟨rc, pl, pos, hc, _⟩ := dup_info dup
    obtain ⟨g, hg, _, refs, _, cells⟩ := dupVal_sound (h := h) (.ptr s.addr)
      (by intro a ha; injection ha with he; subst a; exact ⟨rc, pl, pos, hc⟩)
    rw [dup] at hg
    injection hg with eq
    subst g
    constructor
    · intro p
      have old := ih.cells_ok p
      have atp := cells p
      unfold CellRcOk at old ⊢
      rw [refs, pins]
      cases hp : h.getCell p <;> rw [hp] at old atp <;> rw [atp]
      · have ne : s.addr ≠ p := by intro e; rw [← e, hc] at hp; contradiction
        simpa [valPtrRefs, ne] using old
      · have ne : s.addr ≠ p := by intro e; rw [← e, hc] at hp; contradiction
        simpa [valPtrRefs, ne] using old
      · simp only
        omega
    · intro r a k hm
      have ha := cells a
      rw [ih.reuses_ok _ _ _ hm] at ha
      exact ha
    · intro x q hm
      rw [pins]
      have := ih.borrowed_ok x q hm
      omega

private theorem undo_dup {h h' : RcHeap} {a : HeapAddr}
    (hd : h.dupVal (.ptr a) = .ok h') : RcHeap.dropVal 1 h' (.ptr a) = .ok h := by
  obtain ⟨rc, pl, pos, hc, rfl⟩ := dup_info hd
  have lt := live_implies_lt_size h hc
  have ne : rc + 1 ≠ 1 := by omega
  simp only [RcHeap.dropVal, getCell_setCell_self h lt, beq_iff_eq,
    Nat.succ_ne_zero, ne, ↓reduceIte, Nat.add_sub_cancel]
  rw [← hc]
  simp [RcHeap.setCell, lt, RcHeap.getCell, Array.set!, Array.setIfInBounds]

#trjitt_verify_axioms undo_dup

theorem Retained.unwind {env : RcEnv} {h : RcHeap} {ss : List Seal}
    (hr : Retained env h ss) : ∃ g, unpinAll h ss = some g ∧ ClosedRcInv g env := by
  induction hr with
  | initial h => exact ⟨_, rfl, h⟩
  | push s _ hd ih =>
    rw [unpinAll, undo_dup hd]
    exact ih

theorem resolved_only_minted {b : LFBoundary} {raw : UInt64} {need : UInt8} {s : Seal}
    (hr : resolve b raw need = some s) :
    live b = true ∧ s ∈ b.sealTable.rows ∧ s.key = CapHandle.unpack raw ∧
      s.key.rights &&& need = need := by
  unfold resolve at hr
  split at hr <;> try contradiction
  next hl =>
    have hp := List.find?_some hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    exact ⟨hl, List.mem_of_find?_eq_some hr, hp⟩

#trjitt_verify_axioms Retained.ownership
#trjitt_verify_axioms Retained.unwind
#trjitt_verify_axioms resolved_only_minted

def Unsealed (b : LFBoundary) (p : HeapAddr) : Prop :=
  ∀ s ∈ b.sealTable.rows, s.addr ≠ p

private theorem unwind_frame {env : RcEnv} {h g : RcHeap} {ss : List Seal}
    (hr : Retained env h ss) (all : unpinAll h ss = some g) (p : HeapAddr)
    (unsealed : ∀ s ∈ ss, s.addr ≠ p) : g.getCell p = h.getCell p := by
  induction hr with
  | initial =>
    cases all
    rfl
  | push s _ hd ih =>
    rw [unpinAll, undo_dup hd] at all
    have eq := ih all (fun t ht => unsealed t (List.mem_cons_of_mem s ht))
    obtain ⟨_, _, _, _, he⟩ := dup_info hd
    rw [he, getCell_setCell_ne _ (unsealed s (by simp)), eq]

#trjitt_verify_axioms unwind_frame

theorem revoke_frame {env : RcEnv} {b : LFBoundary}
    (h : Retained env b.leanHeap b.sealTable.rows) (a : UInt8)
    (p : HeapAddr) (outside : Unsealed b p) :
    (revoke b a).leanHeap.getCell p = b.leanHeap.getCell p ∧ Unsealed (revoke b a) p := by
  obtain ⟨g, hg, _⟩ := h.unwind
  unfold revoke
  rw [hg]
  dsimp only
  split
  · exact ⟨rfl, outside⟩
  · exact ⟨unwind_frame h hg p outside, fun _ hm => nomatch hm⟩

#trjitt_verify_axioms revoke_frame

theorem revoke_preserves {env : RcEnv} {b : LFBoundary}
    (h : Retained env b.leanHeap b.sealTable.rows) (a : UInt8) :
    Retained env (revoke b a).leanHeap (revoke b a).sealTable.rows ∧
    (revoke b a).membrane = b.membrane.revoke a ∧
    (live (revoke b a) = false → (revoke b a).sealTable.rows = []) := by
  obtain ⟨g, hg, hg'⟩ := h.unwind
  unfold revoke
  rw [hg]
  dsimp only
  split
  · next hl => exact ⟨h, rfl, fun bad => by rw [hl] at bad; contradiction⟩
  · exact ⟨.initial hg', rfl, fun _ => rfl⟩

theorem ancestor_revocation {b : LFBoundary} {a : UInt8} {mask : UInt64}
    (ha : a.toNat < 64) (hm : b.membrane.ancMask[b.domain.toNat]? = some mask)
    (anc : mask &&& (1 <<< a.toUInt64) ≠ 0) : live (revoke b a) = false := by
  have nz : mask &&& (b.membrane.revokedMask ||| (1 <<< a.toUInt64)) ≠ 0 := by
    intro hz
    have h := congrArg UInt64.toNat hz
    rw [UInt64.toNat_and, UInt64.toNat_or, Nat.and_or_distrib_left] at h
    apply anc
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and]
    exact (Nat.or_eq_zero_iff.mp h).2
  have dead : live { b with membrane := b.membrane.revoke a } = false := by
    simp [live, MembraneBank.revoke, ha, hm, nz]
  simp only [revoke, dead, Bool.false_eq_true, ↓reduceIte]
  split <;> exact dead

#trjitt_verify_axioms revoke_preserves
#trjitt_verify_axioms ancestor_revocation

def BorrowedSlice.key (t : BorrowedSlice) : CapHandle :=
  ⟨2, rightRead ||| rightWriteLayout, t.generation, t.index⟩

/-- There is one linear token per compartment. Only the active loan holds it.
    The backing store is the view itself, including its inaccessible guard tail. -/
def leanToken (b : LFBoundary) : Bool := b.lent.isNone

def Accepts (b : LFBoundary) (raw : UInt64) (need : UInt8) (t : BorrowedSlice) : Prop :=
  b.lent = some t ∧ live b = true ∧ t.key = CapHandle.unpack raw ∧
  (CapHandle.unpack raw).gen.toNat = b.epoch ∧ t.key.rights &&& need = need

def window (b : LFBoundary) (raw : UInt64) (need : UInt8) : Option (BorrowedSlice × ArenaView) :=
  match b.lent with
  | none => none
  | some t =>
    if live b && decide (t.key = CapHandle.unpack raw) &&
        (CapHandle.unpack raw).gen.toNat == b.epoch && (t.key.rights &&& need) == need then
      match b.sharedViews[t.index.toNat]? with
      | some v => if v.wf && v.basePtr.toNat + v.maskPow2Minus1.toNat < 2^64 then some (t, v) else none
      | none => none
    else none

def endLoan (b : LFBoundary) : LFBoundary :=
  { b with lent := none, epoch := b.epoch + 1, depth := 0 }

theorem window_sound {b : LFBoundary} {raw : UInt64} {need : UInt8} {t : BorrowedSlice}
    {v : ArenaView} (h : window b raw need = some (t, v)) :
    Accepts b raw need t ∧ leanToken b = false ∧ b.sharedViews[t.index.toNat]? = some v ∧
      v.wf = true ∧ v.basePtr.toNat + v.maskPow2Minus1.toNat < 2^64 := by
  unfold window at h
  split at h <;> try contradiction
  next t' ht =>
    split at h <;> try contradiction
    next valid =>
      split at h <;> try contradiction
      next v' hv =>
        split at h <;> try contradiction
        next bounds =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid bounds
          exact ⟨⟨ht, valid.1.1.1, valid.1.1.2, valid.1.2, valid.2⟩,
            by simp [leanToken, ht], hv, bounds⟩

theorem expired_forever {b : LFBoundary} {raw : UInt64} (old : (CapHandle.unpack raw).gen.toNat < b.epoch)
    (need : UInt8) : window b raw need = none := by
  cases hw : window b raw need with
  | none => rfl
  | some p =>
    obtain ⟨t, v⟩ := p
    have := (window_sound hw).1.2.2.2.1
    omega

/-- Unforgeability means table membership. A bearer word may be guessed.
    A retain preserves every value denotation and makes the cell non-unique.
    Returning the root restores the exact heap including allocation counters. -/
theorem boundary_seal_unforgeable_and_rc_preserving {env : RcEnv} {b b' : LFBoundary}
    {a : HeapAddr} {key : UInt64} (hr : Retained env b.leanHeap b.sealTable.rows)
    (hm : lowerOwned b (.ptr a) = some (key, b')) :
    (∃ s, resolve b' key rightInvoke = some s ∧ s.addr = a) ∧
    Retained env b'.leanHeap b'.sealTable.rows ∧
    RcOwnershipInv b'.leanHeap (pins b'.sealTable.rows) env ∧
    (∃ n pl, n ≥ 1 ∧ b.leanHeap.getCell a = .live n pl ∧ b'.leanHeap.getCell a = .live (n+1) pl) ∧
    (∀ v pv, ValRel b.leanHeap v pv → ValRel b'.leanHeap v pv) ∧
    (∀ p, a ≠ p → b'.leanHeap.getCell p = b.leanHeap.getCell p) ∧
    (releaseSeal b' key).map LFBoundary.leanHeap = some b.leanHeap ∧
    (∀ raw need s, resolve b' raw need = some s →
      s ∈ b'.sealTable.rows ∧ s.key = CapHandle.unpack raw) ∧
    (∀ raw need t v, window b' raw need = some (t, v) →
      ∀ future : LFBoundary, (endLoan b').epoch ≤ future.epoch → ∀ r, window future raw r = none) := by
  simp only [lowerOwned] at hm
  split at hm <;> try contradiction
  next ok =>
    simp only [Bool.and_eq_true] at ok
    have hl := ok.1
    split at hm <;> try contradiction
    next g hd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      let s : Seal := ⟨objectKey b.sealTable.serial, a⟩
      have hnew := Retained.push s hr hd
      obtain ⟨rc, pl, pos, hc, he⟩ := dup_info hd
      obtain ⟨g', hg, _, _, vr, _⟩ := dupVal_sound (h := b.leanHeap) (.ptr a)
        (by intro j hj; injection hj with eq; subst j; exact ⟨rc, pl, pos, hc⟩)
      rw [hd] at hg
      injection hg with eq
      subst g'
      refine ⟨⟨s, ?_, rfl⟩, hnew, hnew.ownership, ⟨rc, pl, pos, hc, ?_⟩, vr, ?_, ?_, ?_, ?_⟩
      · unfold resolve
        simp only [live] at hl ⊢
        simp only [hl, ↓reduceIte, List.find?_cons, CapHandle.unpack_pack]
        have hi : (((objectKey b.sealTable.serial).rights &&& rightInvoke) == rightInvoke) = true :=
          show (((33 : UInt8) &&& 32) == 32) = true from rfl
        rw [decide_eq_true trivial, hi]
        rfl
      · dsimp only
        rw [he, getCell_setCell_self _ (live_implies_lt_size _ hc)]
      · intro p hp
        dsimp only
        rw [he, getCell_setCell_ne _ hp]
      · simp [releaseSeal, undo_dup hd, Except.toOption]
      · intro raw need row h
        have m := resolved_only_minted h
        exact ⟨m.2.1, m.2.2.1⟩
      · intro raw need t v hw future later r
        have eqg := (window_sound hw).1.2.2.2.1
        apply expired_forever
        rw [eqg]
        exact Nat.lt_of_succ_le later

#trjitt_verify_axioms window_sound
#trjitt_verify_axioms expired_forever
#trjitt_verify_axioms boundary_seal_unforgeable_and_rc_preserving

/-! ## Foreign turns and re-entrant callbacks

An outer call takes the token. A callback may finish synchronously or make a
nested foreign call after committing its update. Nested frames have no local
data other than a return point, so a depth counter represents the stack.
They cannot issue a second loan. Only the outer return restores the token.

The callback ABI exposes unary word procedures. During the loan they get no
arena arguments. A sealed constructor contributes its tag to the trusted
state transition. The address and fields never become handler arguments. -/

structure LeanComponent where
  unit : OpenComponent
  view : UInt32
  limit : Nat
  fuel : Nat
  bound : UInt64
  Inv : UInt64 × UInt64 → Bool
  update : UInt64 × UInt64 → UInt16 → UInt64 → UInt64 × UInt64

def CommitBeforeCall (c : LeanComponent) (b : LFBoundary) : Bool :=
  c.Inv b.state && live b && leanToken b && b.depth == 0 && b.epoch < 65536

def wrapImportFromForeign (c : LeanComponent) (b : LFBoundary) : Option (LFBoundary × UInt64) :=
  if CommitBeforeCall c b && (b.sharedViews[c.view.toNat]?).any ArenaView.wf then
    let t := BorrowedSlice.mk c.view b.epoch.toUInt16
    some ({ b with lent := some t }, t.key.pack)
  else none

def exportOK (c : LeanComponent) (slot : UInt16) : Bool :=
  c.unit.exports.any fun s =>
    s.slot == slot && s.params == [ValTy.i64] && s.result == .i64 && s.borrow.isNone

def invoke (c : LeanComponent) (slot : UInt16) (x : UInt64) : Option UInt64 :=
  match closeComponent c.unit with
  | .ok m =>
    match evalModule c.fuel { m with entryFunc := slot } [x] #[] with
    | some (.returned y _ _) => some y
    | _ => none
  | _ => none

def wrapExportToForeign (c : LeanComponent) (b : LFBoundary)
    (key : UInt64) (slot : UInt16) (x : UInt64) (nested : Bool) : Option (LFBoundary × UInt64) :=
  if b.lent.isSome && c.Inv b.state && exportOK c slot && x ≤ c.bound && b.depth < c.limit then
    match resolve b key rightInvoke with
    | none => none
    | some s =>
      match b.leanHeap.getCell s.addr with
      | .live (_+1) (.ctor tag _) =>
        match invoke c slot x with
        | none => none
        | some y =>
          let next := c.update b.state tag y
          if c.Inv next then
            some ({ b with state := next, depth := if nested then b.depth+1 else b.depth }, y)
          else none
      | _ => none
  else none

inductive Action where
  | enter
  | probe (key : UInt64)
  | read (key idx : UInt64)
  | write (key idx value : UInt64)
  | callback (key : UInt64) (slot : UInt16) (arg : UInt64) (nested : Bool)
  | returnWord (x : UInt64)
  | revokeDomain (ancestor : UInt8)

def attempt (c : LeanComponent) (b : LFBoundary) : Action → Option (LFBoundary × UInt64)
  | .enter => wrapImportFromForeign c b
  | .probe raw =>
    match resolve b raw rightRead with
    | some _ => some (b, 1)
    | none => none
  | .read raw i =>
    match window b raw rightRead with
    | some (_, v) => some (b, v.readMasked .w8 true i 0)
    | none => none
  | .write raw i x =>
    match window b raw rightWriteLayout with
    | some (t, v) =>
      let views := b.sharedViews.setIfInBounds t.index.toNat (v.writeMasked .w8 i 0 x)
      some ({ b with sharedViews := views }, 0)
    | none => none
  | .callback raw slot x nested => wrapExportToForeign c b raw slot x nested
  | .returnWord x =>
    if b.lent.isSome then
      let next := if b.depth == 0 then endLoan b else { b with depth := b.depth - 1 }
      some (next, x)
    else none
  | .revokeDomain a => some (revoke b a, 0)

/-- Strategies receive only prior public answers, newest first. No hypotheses
    restrict the values they choose, their history dependence or their length. -/
abbrev ForeignOpponent := List (Option UInt64) → Action

structure Session where
  boundary : LFBoundary
  history : List (Option UInt64) := []

def turn (c : LeanComponent) (opponent : ForeignOpponent) (s : Session) : Session :=
  match attempt c s.boundary (opponent s.history) with
  | some (b', y) => ⟨b', some y :: s.history⟩
  | none => ⟨s.boundary, none :: s.history⟩

def execute (c : LeanComponent) (opponent : ForeignOpponent) (b : LFBoundary) : Nat → Session
  | 0 => ⟨b, []⟩
  | k+1 => turn c opponent (execute c opponent b k)

/-- Two callback invocations with the second inside a nested foreign call.
    The offset 65 masks to byte 1. The caller chooses both raw return words. -/
def demo : LeanComponent :=
  { unit := linked, view := 0, limit := 3, fuel := 2, bound := 255
    Inv := fun p => p.1 == p.2
    update := fun p tag y =>
      let z := p.1 + tag.toUInt64 + y
      (z, z) }

/-- Instantiate the composed contract at the exact entry used by the wrapper. -/
theorem invoke_validator (x : UInt64) : invoke demo 0 x = some (x &&& 127) := by
  simp only [invoke, demo, sampleLink.2.1, linked_validator]

#trjitt_verify_axioms invoke_validator

def loanKey (n : UInt16) := (BorrowedSlice.mk 0 n).key.pack

def wasmHost : ForeignOpponent := fun hist =>
  match hist.length with
  | 0 => .enter
  | 1 => .write (hist.head?.join.getD 0) 65 170
  | 2 => .read (loanKey 0) 1
  | 3 => .callback (objectKey 0).pack 0 (hist.head?.join.getD 0) true
  | 4 => .callback (objectKey 0).pack 0 135 false
  | 5 => .returnWord 291
  | 6 => .returnWord 99
  | 7 => .enter
  | 8 => .write (loanKey 0) 1 0
  | 9 => .revokeDomain 0
  | 10 => .callback (objectKey 0).pack 0 3 false
  | 11 => .read (loanKey 1) 1
  | _ => .returnWord 0

def demoSession := execute demo wasmHost pinned

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem sampleTurns :
    (demoSession 7).history =
      [some 99, some 291, some 7, some 42, some 170, some 0, some (loanKey 0)] ∧
    (demoSession 4).boundary.depth = 1 ∧ (demoSession 7).boundary.state = (63,63) ∧
    (demoSession 7).boundary.epoch = 1 ∧
    (demoSession 7).boundary.leanHeap = pinned.leanHeap ∧
    (demoSession 12).history.take 4 = [none, none, some 0, none] ∧
    (demoSession 12).boundary.leanHeap = seed.leanHeap ∧
    (match evalModule 5 binaryIR [1] (demoSession 7).boundary.sharedViews with
     | some (.returned y _ _) => y == 42
     | _ => false) = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms sampleTurns

/-! ## Invariants of all finite prefixes -/

def ViewsOK (vs : Array ArenaView) := ∀ (i : Nat) (v : ArenaView), vs[i]? = some v → v.wf = true

structure Ready (c : LeanComponent) (env : RcEnv) (b : LFBoundary) : Prop where
  retained : Retained env b.leanHeap b.sealTable.rows
  committed : c.Inv b.state = true
  bounded : b.depth ≤ c.limit
  views : ViewsOK b.sharedViews
  current : ∀ t, b.lent = some t → t.index = c.view ∧ t.generation.toNat = b.epoch

def Minted (b : LFBoundary) (raw : UInt64) (need : UInt8) (s : Seal) : Prop :=
  live b = true ∧ s ∈ b.sealTable.rows ∧ s.key = CapHandle.unpack raw ∧
    s.key.rights &&& need = need

/-- The interval is inclusive and does not wrap. Besides the numerical bound,
    state exactly which bytes and which other views are left unchanged. -/
def Confined (b b' : LFBoundary) (raw i x : UInt64) : Prop :=
  ∃ t v w, Accepts b raw rightWriteLayout t ∧ leanToken b = false ∧
    b.sharedViews[t.index.toNat]? = some v ∧ b'.sharedViews[t.index.toNat]? = some w ∧
    (∀ j, t.index.toNat ≠ j → b'.sharedViews[j]? = b.sharedViews[j]?) ∧
    w.basePtr = v.basePtr ∧ w.maskPow2Minus1 = v.maskPow2Minus1 ∧ w.byteLen = v.byteLen ∧
    w.bytes.size = v.bytes.size ∧
    let off := v.maskedOff i 0
    let addr := v.basePtr.toNat + off
    v.basePtr.toNat ≤ addr ∧ addr ≤ v.basePtr.toNat + v.maskPow2Minus1.toNat ∧
    addr < 2^64 ∧ off < v.bytes.size ∧ w.bytes[off]! = x.toUInt8 ∧
    ∀ k, off ≠ k → w.bytes[k]! = v.bytes[k]!

/-- The only heap maintenance operation is trusted unwinding on revocation. -/
def PrivateFrame (b b' : LFBoundary) : Prop :=
  b'.leanHeap = b.leanHeap ∧ b'.sealTable = b.sealTable ∧ b'.membrane = b.membrane

def Authorized (c : LeanComponent) (b b' : LFBoundary) (y : UInt64) : Action → Prop
  | .enter => PrivateFrame b b' ∧ b'.sharedViews = b.sharedViews ∧
      c.Inv b.state = true ∧ live b = true ∧ leanToken b = true ∧ leanToken b' = false
  | .probe raw => b' = b ∧ ∃ s, Minted b raw rightRead s
  | .read raw i => b' = b ∧ ∃ t v, Accepts b raw rightRead t ∧
      b.sharedViews[t.index.toNat]? = some v ∧ y = v.readMasked .w8 true i 0
  | .write raw i x => PrivateFrame b b' ∧ Confined b b' raw i x
  | .callback raw slot x _ => PrivateFrame b b' ∧ b'.sharedViews = b.sharedViews ∧
      leanToken b = false ∧ leanToken b' = false ∧ c.Inv b.state = true ∧
      c.Inv b'.state = true ∧ exportOK c slot = true ∧ x ≤ c.bound ∧ b.depth < c.limit ∧
      invoke c slot x = some y ∧ ∃ s rc tag fs, Minted b raw rightInvoke s ∧
        b.leanHeap.getCell s.addr = .live (rc+1) (.ctor tag fs) ∧
        b'.state = c.update b.state tag y
  | .returnWord x => PrivateFrame b b' ∧ b'.sharedViews = b.sharedViews ∧ y = x ∧
      (b.depth = 0 → b'.epoch = b.epoch+1 ∧ leanToken b' = true)
  | .revokeDomain a => b' = revoke b a ∧ b'.sharedViews = b.sharedViews ∧
      b'.membrane = b.membrane.revoke a ∧ (live b' = false → b'.sealTable.rows = [])

private theorem write_frame {b : LFBoundary} {raw : UInt64} {t : BorrowedSlice}
    {v : ArenaView} (hw : window b raw rightWriteLayout = some (t,v)) (i x : UInt64)
    (hv : ViewsOK b.sharedViews) :
    let vs := b.sharedViews.setIfInBounds t.index.toNat (v.writeMasked .w8 i 0 x)
    ViewsOK vs ∧ Confined b { b with sharedViews := vs } raw i x := by
  obtain ⟨allowed, frozen, atv, wf, nowrap⟩ := window_sound hw
  have lt := (Array.getElem?_eq_some_iff.mp atv).1
  have off : v.maskedOff i 0 < v.bytes.size := v.maskedOff_in_bounds wf i 0 .w8
  have mask : v.maskedOff i 0 ≤ v.maskPow2Minus1.toNat := by
    unfold ArenaView.maskedOff
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  dsimp only
  constructor
  · intro j w hj
    by_cases eq : t.index.toNat = j
    · subst j
      rw [Array.getElem?_setIfInBounds_self_of_lt lt] at hj
      cases hj
      exact v.writeMasked_preserves_wf wf .w8 i 0 x
    · rw [Array.getElem?_setIfInBounds_ne eq] at hj
      exact hv _ _ hj
  · refine ⟨t, v, v.writeMasked .w8 i 0 x, allowed, frozen, atv,
      Array.getElem?_setIfInBounds_self_of_lt lt,
      fun j hj => Array.getElem?_setIfInBounds_ne hj, rfl, rfl, rfl, ?_, ?_⟩
    · simp [ArenaView.writeMasked, off]
    · dsimp only
      refine ⟨by omega, by omega, by omega, off, ?_, ?_⟩
      · simp only [ArenaView.writeMasked, off, ↓reduceIte, ByteArray.getElem!_set!_self]
      · intro k hk
        simp only [ArenaView.writeMasked, off, ↓reduceIte, ByteArray.getElem!_set!_ne _ _ _ _ hk]

#trjitt_verify_axioms write_frame

private theorem callback_safe {c : LeanComponent} {env : RcEnv} {b b' : LFBoundary}
    {raw x y : UInt64} {slot : UInt16} {nested : Bool} (h : Ready c env b)
    (run : wrapExportToForeign c b raw slot x nested = some (b',y)) :
    Ready c env b' ∧ b.epoch ≤ b'.epoch ∧ Authorized c b b' y (.callback raw slot x nested) := by
  unfold wrapExportToForeign at run
  split at run <;> try contradiction
  next checks =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
    obtain ⟨⟨⟨⟨loan, inv⟩, abi⟩, bound⟩, depth⟩ := checks
    have frozen : leanToken b = false := by
      unfold leanToken
      cases ht : b.lent <;> simp [ht] at loan ⊢
    split at run <;> try contradiction
    next s hs =>
      split at run <;> try contradiction
      next rc tag fields cell =>
        split at run <;> try contradiction
        next z hz =>
          dsimp only at run
          split at run <;> try contradiction
          next committed =>
            simp only [Option.some.injEq, Prod.mk.injEq] at run
            obtain ⟨rfl, rfl⟩ := run
            refine ⟨⟨h.retained, committed, ?_, h.views, h.current⟩, Nat.le_refl _,
              ⟨rfl, rfl, rfl⟩, rfl, frozen, frozen, inv, committed, abi, bound,
              depth, hz, s, rc, tag, fields, resolved_only_minted hs, cell, rfl⟩
            dsimp only
            split <;> omega

#trjitt_verify_axioms callback_safe

theorem attempt_safe {c : LeanComponent} {env : RcEnv} {b b' : LFBoundary}
    {a : Action} {y : UInt64} (h : Ready c env b) (run : attempt c b a = some (b',y)) :
    Ready c env b' ∧ b.epoch ≤ b'.epoch ∧ Authorized c b b' y a := by
  cases a <;> simp only [attempt] at run
  case enter =>
    unfold wrapImportFromForeign at run
    split at run <;> try contradiction
    next ok =>
      simp only [CommitBeforeCall, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨inv, hl⟩, free⟩, _⟩, lt⟩, _⟩ := ok
      simp only [Option.some.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      refine ⟨⟨h.retained, h.committed, h.bounded, h.views, ?_⟩, Nat.le_refl _,
        ⟨rfl, rfl, rfl⟩, rfl, inv, hl, free, rfl⟩
      intro t ht
      cases ht
      exact ⟨rfl, by simp [Nat.toUInt16, Nat.mod_eq_of_lt lt]⟩
  case probe raw =>
    split at run <;> try contradiction
    next s hs =>
      cases run
      exact ⟨h, Nat.le_refl _, rfl, s, resolved_only_minted hs⟩
  case read raw i =>
    split at run <;> try contradiction
    next t v hw =>
      cases run
      have w := window_sound hw
      exact ⟨h, Nat.le_refl _, rfl, t, v, w.1, w.2.2.1, rfl⟩
  case write raw i x =>
    split at run <;> try contradiction
    next t v hw =>
      cases run
      have safe := write_frame hw i x h.views
      exact ⟨⟨h.retained, h.committed, h.bounded, safe.1, h.current⟩, Nat.le_refl _,
        ⟨rfl, rfl, rfl⟩, safe.2⟩
  case callback => exact callback_safe h run
  case returnWord x =>
    split at run <;> try contradiction
    cases run
    by_cases d : b.depth = 0
    · simp only [d, BEq.rfl, ↓reduceIte]
      exact ⟨⟨h.retained, h.committed, Nat.zero_le _, h.views, fun _ ht => nomatch ht⟩,
        Nat.le_succ _, ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    · simp only [beq_eq_false_iff_ne.mpr d, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨h.retained, h.committed, Nat.le_trans (Nat.sub_le ..) h.bounded, h.views,
         h.current⟩, Nat.le_refl _, ⟨rfl, rfl, rfl⟩, rfl, rfl, fun e => (d e).elim⟩
  case revokeDomain a =>
    cases run
    obtain ⟨keep, bank, cleared⟩ := revoke_preserves h.retained a
    refine ⟨⟨keep, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_, bank, cleared⟩
    all_goals
      unfold revoke
      dsimp only
      split
      · first | rfl | exact h.committed | exact h.bounded | exact h.views | exact h.current | exact Nat.le_refl _
      · split <;> first | rfl | exact h.committed | exact h.bounded | exact h.views | exact h.current | exact Nat.le_refl _

#trjitt_verify_axioms attempt_safe

/-- A refusal changes only the public history. Every successful reply has
    evidence about this action, the actual old and new heaps and the bytes. -/
def SafeTurn (c : LeanComponent) (a : Action) (s s' : Session) : Prop :=
  (s'.history = none :: s.history ∧ s'.boundary = s.boundary) ∨
  ∃ y, s'.history = some y :: s.history ∧ Authorized c s.boundary s'.boundary y a

private theorem turn_safe {c : LeanComponent} {env : RcEnv} {s : Session}
    (h : Ready c env s.boundary) (opponent : ForeignOpponent) :
    Ready c env (turn c opponent s).boundary ∧
    s.boundary.epoch ≤ (turn c opponent s).boundary.epoch ∧
    SafeTurn c (opponent s.history) s (turn c opponent s) := by
  unfold turn
  split
  · next b y run =>
      obtain ⟨h', later, effect⟩ := attempt_safe h run
      exact ⟨h', later, .inr ⟨y, rfl, effect⟩⟩
  · exact ⟨h, Nat.le_refl _, .inl ⟨rfl, rfl⟩⟩

#trjitt_verify_axioms turn_safe

private theorem turn_private {c : LeanComponent} {env : RcEnv} {s : Session}
    (h : Ready c env s.boundary) (opponent : ForeignOpponent)
    (p : HeapAddr) (free : Unsealed s.boundary p) :
    (turn c opponent s).boundary.leanHeap.getCell p = s.boundary.leanHeap.getCell p ∧
      Unsealed (turn c opponent s).boundary p := by
  rcases (turn_safe h opponent).2.2 with ⟨_, eq⟩ | ⟨y, _, ok⟩
  · rw [eq]
    exact ⟨rfl, free⟩
  have frame (pf : PrivateFrame s.boundary (turn c opponent s).boundary) :
      (turn c opponent s).boundary.leanHeap.getCell p = s.boundary.leanHeap.getCell p ∧
        Unsealed (turn c opponent s).boundary p := by
    unfold Unsealed
    rw [pf.1, pf.2.1]
    exact ⟨rfl, free⟩
  cases ha : opponent s.history <;> rw [ha] at ok
  case probe | read =>
    rw [ok.1]
    exact ⟨rfl, free⟩
  case revokeDomain a =>
    rw [ok.1]
    exact revoke_frame h.retained a p free
  all_goals exact frame ok.1

#trjitt_verify_axioms turn_private

theorem unsealed_private_frame (c : LeanComponent) (opponent : ForeignOpponent)
    {env : RcEnv} {b : LFBoundary} (init : Ready c env b) (n : Nat)
    (p : HeapAddr) (free : Unsealed b p) :
    let s := (execute c opponent b n).boundary
    s.leanHeap.getCell p = b.leanHeap.getCell p ∧ Unsealed s p := by
  have aux (k : Nat) :
      let s := (execute c opponent b k).boundary
      Ready c env s ∧ s.leanHeap.getCell p = b.leanHeap.getCell p ∧ Unsealed s p := by
    induction k with
    | zero => exact ⟨init, rfl, free⟩
    | succ k ih =>
      obtain ⟨h, eq, out⟩ := ih
      have keep := turn_private h opponent p out
      exact ⟨(turn_safe h opponent).1, keep.1.trans eq, keep.2⟩
  exact (aux n).2

#trjitt_verify_axioms unsealed_private_frame

/-- Universal prefix safety, including nested callbacks. A key older than
    the current epoch is unusable at every later prefix, even on a new loan. -/
theorem robust_reentrant_foreign_context_safety (c : LeanComponent) (opponent : ForeignOpponent)
    {env : RcEnv} {b : LFBoundary} (init : Ready c env b) (n : Nat) :
    let s := execute c opponent b n
    let next := execute c opponent b (n+1)
    RcOwnershipInv s.boundary.leanHeap (pins s.boundary.sealTable.rows) env ∧
    c.Inv s.boundary.state = true ∧ s.boundary.depth ≤ c.limit ∧
    ViewsOK s.boundary.sharedViews ∧
    SafeTurn c (opponent s.history) s next ∧
    ∀ raw, (CapHandle.unpack raw).gen.toNat < s.boundary.epoch →
      ∀ m, n ≤ m → ∀ need, window (execute c opponent b m).boundary raw need = none := by
  have all (k : Nat) : Ready c env (execute c opponent b k).boundary := by
    induction k with
    | zero => exact init
    | succ k ih => exact (turn_safe ih opponent).1
  have h := all n
  refine ⟨h.retained.ownership, h.committed, h.bounded, h.views,
    (turn_safe h opponent).2.2, ?_⟩
  intro raw old m later need
  apply expired_forever
  apply Nat.lt_of_lt_of_le old
  induction later with
  | refl => exact Nat.le_refl _
  | step hle ih => exact Nat.le_trans ih (turn_safe (all _) opponent).2.1

#trjitt_verify_axioms robust_reentrant_foreign_context_safety

theorem demo_ready : Ready demo roots pinned := by
  have hr : Retained roots pinned.leanHeap pinned.sealTable.rows :=
    Retained.push (h := seed.leanHeap) ⟨objectKey 0,0⟩ (.initial seed_owned) rfl
  refine ⟨hr, rfl, by decide, ?_, fun _ ht => nomatch ht⟩
  intro i v hi
  change (#[sampleArena0] : Array ArenaView)[i]? = some v at hi
  obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.mp hi
  simp at lt
  have : i = 0 := by omega
  subst i
  exact sampleArena0_wf

/-- End-to-end: typed linkage, closed execution on the same modified window,
    two callback results, subsequent refusal and exact ownership at every turn. -/
theorem sampleLeanRustWasmReentrantEmbed_ok :
    linkComponents library plugin = .ok linked ∧ closeComponent linked = .ok binaryIR ∧
    checkModuleWf binaryIR = true ∧
    (demoSession 7).history =
      [some 99, some 291, some 7, some 42, some 170, some 0, some (loanKey 0)] ∧
    (demoSession 7).boundary.state = (63,63) ∧
    (∀ x, invoke demo 0 x = some (x &&& 127)) ∧
    (match evalModule 5 binaryIR [1] (demoSession 7).boundary.sharedViews with
     | some (.returned y _ _) => y == 42
     | _ => false) = true ∧
    (demoSession 12).history.take 4 = [none, none, some 0, none] ∧
    ∀ n, let b := (demoSession n).boundary
         demo.Inv b.state = true ∧ RcOwnershipInv b.leanHeap (pins b.sealTable.rows) roots := by
  obtain ⟨hist, _, state, _, _, refused, _, res⟩ := sampleTurns
  refine ⟨sampleLink.1, sampleLink.2.1, sampleLink.2.2.1, hist, state, invoke_validator, res, refused, ?_⟩
  intro n
  have safe := robust_reentrant_foreign_context_safety demo wasmHost demo_ready n
  exact ⟨safe.2.1, safe.1⟩

#trjitt_verify_axioms demo_ready
#trjitt_verify_axioms sampleLeanRustWasmReentrantEmbed_ok

/-! ## #tooth — removing one boundary rule at a time -/

/-- The deliberately invalid interface gives out an uncounted address. The
    saved word then refers to a different constructor after in-place reuse. -/
private def rawAlias (raw : UInt64) : Option (HeapAddr × HeapCell × HeapCell × Nat) := do
  let (tok, _, h) ← (seed.leanHeap.resetCtor (.ptr 0) 0).toOption
  let (addr, reused) ← (h.reuseOrAllocCtor tok 8 []).toOption
  let changed := reused.setCell raw.toNat (.live 1 (.ctor 99 []))
  some (addr, reused.getCell addr, changed.getCell addr, changed.reuseHits)

theorem tooth_raw_rcheap_export_breaks_perceus_uniqueness :
    seed.leanHeap.getCell 0 = .live 1 (.ctor 7 []) ∧
    rawAlias 0 = some (0, .live 1 (.ctor 8 []), .live 1 (.ctor 99 []), 1) ∧
    (match pinned.leanHeap.resetCtor (.ptr 0) 0 with
     | .ok (.none, [], h) => decide (h.getCell 0 = .live 1 (.ctor 7 []))
     | _ => false) = true ∧
    resolve pinned 0 rightInvoke = none := ⟨rfl, rfl, rfl, rfl⟩

private def half := { pinned with state := (1,0) }

/-- Mutant: lend and call the same exported procedure with the commit checks
    disabled. The readback of the temporary discrepancy is observable. -/
private def observeHalf (b : LFBoundary) : Option UInt64 := do
  let _ ← resolve b (objectKey 0).pack rightInvoke
  invoke demo 0 (b.state.1 - b.state.2)

set_option maxRecDepth 8192 in
theorem tooth_reentrant_callback_before_commit_breaks_invariant :
    demo.Inv half.state = false ∧ observeHalf half = some 1 ∧ observeHalf pinned = some 0 ∧
    wrapImportFromForeign demo half = none ∧
    wrapExportToForeign demo { half with lent := some ⟨0,0⟩ } (objectKey 0).pack 0 1 false = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def replay (finish : LFBoundary → LFBoundary) : Option UInt64 := do
  let (b, raw) ← wrapImportFromForeign demo pinned
  let (next, _) ← wrapImportFromForeign demo (finish b)
  let (written, _) ← attempt demo next (.write raw 0 253)
  let (_, y) ← attempt demo written (.read raw 0)
  some y

set_option maxRecDepth 8192 in
theorem tooth_unbumped_temporal_borrow_leaks_across_return :
    replay (fun b => { b with lent := none }) = some 253 ∧ replay endLoan = none :=
  ⟨rfl, rfl⟩

#trjitt_verify_axioms tooth_raw_rcheap_export_breaks_perceus_uniqueness
#trjitt_verify_axioms tooth_reentrant_callback_before_commit_breaks_invariant
#trjitt_verify_axioms tooth_unbumped_temporal_borrow_leaks_across_return

set_option maxRecDepth 16384 in
theorem tooth_boundary_refusals :
    let b := (demoSession 1).boundary
    let cap := (objectKey 0).pack
    wrapImportFromForeign demo b = none ∧
    wrapImportFromForeign demo { pinned with epoch := 65536 } = none ∧
    lowerOwned { seed with sealTable := { serial := 65536 } } (.ptr 0) = none ∧
    attempt demo b (.probe (objectKey 1).pack) = none ∧
    attempt demo b (.callback { objectKey 0 with rights := rightAll }.pack 0 8 false) = none ∧
    attempt demo b (.callback cap 0 256 false) = none ∧
    attempt demo b (.callback cap 3 8 false) = none ∧
    attempt demo { b with depth := demo.limit } (.callback cap 0 1 true) = none ∧
    attempt demo b (.read cap 0) = none ∧
    attempt demo b (.probe (loanKey 0)) = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms tooth_boundary_refusals

end Sinter.Cert.CompositionalLink

