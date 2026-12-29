/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.OleanPlugin
import Sinter.Perceus.CheckPerceusSim
import Sinter.Perceus.LowerSsaSim
import Sinter.Runtime.Allocator

/-! A closed instruction set for interactive compilation. All passes consume the actual
output of the preceding pass. The witnesses here cover ANF behavior, RC simulation,
SSA rewrite semantics and native layout. A general CFG simulation still requires
the invariant of `LowerSsaSim.Certified`. -/

set_option autoImplicit false
namespace Sinter.Elab
open Sinter.Ir Sinter.Perceus Sinter.Frontend Sinter.Backend Sinter.Cert
open Sinter.Opt.AeGraph Sinter.Perceus.CheckPerceusSim

/-- Two-way, fuel-independent agreement, including functions returned as values. -/
def Equivalent (a b : AnfModule) : Prop :=
  ∀ xs v, (∃ n, evalPureModule n a xs = some v) ↔ ∃ k, evalPureModule k b xs = some v

private theorem modeMap (ds : List AnfFunDecl) (f : AnfFunDecl → AnfFunDecl)
    (params : ∀ d, (f d).params.map Prod.fst = d.params.map Prod.fst)
    (body : ∀ d, (f d).body = d.body) (n : Nat) :
    evalPureExp n (ds.map f) = evalPureExp n ds ∧
    evalPureRhs n (ds.map f) = evalPureRhs n ds ∧
    evalPureApply n (ds.map f) = evalPureApply n ds := by
  have len (d : AnfFunDecl) : (f d).params.length = d.params.length := by
    simpa using congrArg List.length (params d)
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨exp,rhs,app⟩ := ih
    refine ⟨?_,?_,?_⟩
    · funext env js e
      cases e <;> simp only [evalPureExp, exp, rhs, List.getElem?_map] <;> try rfl
      rename_i i as
      cases ds[i]? <;> cases evalPureAtoms env as <;> simp [len, params, body]
    · funext env r
      cases r <;> simp only [evalPureRhs, exp, app, List.getElem?_map] <;> try rfl
      rename_i i as
      cases ds[i]? <;> cases evalPureAtoms env as <;> simp [len, params, body]
    · funext v vs
      cases v <;> simp only [evalPureApply, exp, app, List.getElem?_map] <;> try rfl
      rename_i i ar xs
      cases ds[i]? <;> simp [len, params, body]

private theorem changeModes (ds : List AnfFunDecl) (i n : Nat) (xs : List PureVal)
    (f : AnfFunDecl → AnfFunDecl)
    (params : ∀ d, (f d).params.map Prod.fst = d.params.map Prod.fst)
    (body : ∀ d, (f d).body = d.body) :
    evalPureModule n ⟨ds.map f,i⟩ xs = evalPureModule n ⟨ds,i⟩ xs := by
  have len (d : AnfFunDecl) : (f d).params.length = d.params.length := by
    simpa using congrArg List.length (params d)
  simp only [evalPureModule, List.getElem?_map, (modeMap ds f params body n).1]
  cases ds[i]? <;> simp [len, params, body]

theorem inferBorrows_preserves (m : AnfModule) (n : Nat) (xs : List PureVal) :
    evalPureModule n (inferBorrowsModule m) xs = evalPureModule n m xs := by
  have loop (k : Nat) (ds : List AnfFunDecl) :
      evalPureModule n ⟨inferBorrowsModule.loop k ds,m.entryFunc⟩ xs =
      evalPureModule n ⟨ds,m.entryFunc⟩ xs := by
    induction k generalizing ds with
    | zero => rfl
    | succ k ih =>
      rw [inferBorrowsModule.loop]
      dsimp only
      split
      · rfl
      · rw [ih]
        apply changeModes
        · intro d; simp [List.map_map, Function.comp_def]
        · exact fun _ => rfl
  unfold inferBorrowsModule
  dsimp only
  rw [loop]
  apply changeModes
  · intro d; simp [List.map_map, Function.comp_def]
  · exact fun _ => rfl

#trjitt_verify_axioms modeMap
#trjitt_verify_axioms changeModes
#trjitt_verify_axioms inferBorrows_preserves

inductive ScheduleStep where
  | specialize (limits : Perceus.Specialize.Limits := {})
  | unboxContify
  | inferBorrows
  | elabPerceus
  | lowerSsa (enableTmc : Bool := true)
  | aeGraph
  | assertZeroFreshAlloc
  | assertMinReuses (k : Nat)
  | assertMaxPap (k : Nat)
  | assertMaxSpills (k : Nat)
  | assertMaxCodeBytes (n : Nat)
  | emitCertifiedDualIsa

def ScheduleStep.label : ScheduleStep → String
  | .specialize _ => "specialize"
  | .unboxContify => "unbox_contify"
  | .inferBorrows => "infer_borrows"
  | .elabPerceus => "elab_perceus"
  | .lowerSsa t => s!"lower_ssa (tmc := {t})"
  | .aeGraph => "aegraph"
  | .assertZeroFreshAlloc => "assert_zero_alloc"
  | .assertMinReuses k => s!"assert_min_reuses {k}"
  | .assertMaxPap k => s!"assert_max_pap {k}"
  | .assertMaxSpills k => s!"assert_spills_le {k}"
  | .assertMaxCodeBytes n => s!"assert_code_bytes_le {n}"
  | .emitCertifiedDualIsa => "emit_certified"

structure ScheduleError where
  index : Nat
  step : String
  reason : String
  deriving Repr, DecidableEq

/-- Static sites, including both arms, default alternatives and join-point bodies.
A reuse is a *candidate*. A shared shell can still require allocation at runtime. -/
inductive Site where
  | box (dst : Nat) (tag : UInt16) (fields : Nat)
  | pap (dst fn arity captured : Nat)
  | reset (token scrut fields : Nat)
  | reuse (dst token : Nat) (tag : UInt16) (fields : Nat)
  | dup (v : Nat) (continuation : AnfExp)

mutual
def sites : AnfExp → List Site
  | .letVal x r b =>
    let tail := sites b
    match r with
    | .ctorBox t fs => .box x t fs.length :: tail
    | .mkPap f a xs => .pap x f a xs.length :: tail
    | .reuseCtor y t fs => .reuse x y t fs.length :: tail
    | _ => tail
  | .reset t x k _ b => .reset t x k :: sites b
  | .dup x b => .dup x b :: sites b
  | .drop _ b | .dropReuse _ b => sites b
  | .ifScalar _ l r | .jp _ _ l r => sites l ++ sites r
  | .cases _ as d => altSites as ++ (match d with | some b => sites b | none => [])
  | _ => []

def altSites : List AnfAlt → List Site
  | [] => []
  | .mk _ _ _ b :: rest => sites b ++ altSites rest
end

structure Memory where
  boxes : Nat := 0
  paps : Nat := 0
  resets : Nat := 0
  reuses : Nat := 0
  dups : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def memory (m : AnfModule) : Memory :=
  m.funcs.foldl (init := {}) fun a d => (sites d.body).foldl (init := a) fun s site =>
    match site with
    | .box .. => { s with boxes := s.boxes + 1 }
    | .pap .. => { s with paps := s.paps + 1 }
    | .reset .. => { s with resets := s.resets + 1 }
    | .reuse .. => { s with reuses := s.reuses + 1 }
    | .dup .. => { s with dups := s.dups + 1 }

def spills (a : AllocPlan) := a.numSpills.toNat + a.numSpill128.toNat

structure Usage where
  slots : Nat
  xSpills : Nat
  aSpills : Nat
  xBytes : Nat
  aBytes : Nat
  deriving Inhabited, Repr, DecidableEq

def slotCount (m : SinterModule) := m.funcs.foldl (fun n f => n + f.numOps.toNat) 0

structure Row where
  label : String
  mem : Memory
  slots : Option Nat := none
  usage : Option Usage := none

/-- Lowering is fixed by the RC output and one flag. Never use the arena-free
lowerer when an operation needs the runtime. The RC checker only accepts the
constructor fragment, so the seven-function heap interface suffices. -/
def lowerChecked (p rc : AnfModule) (tmc : Bool) : SinterModule :=
  let rt := if p.funcs.all (fun d => d.layout.isEmpty && OleanPlugin.scalarBody d.body) then #[]
            else Runtime.coreRuntimeFuncs
  if tmc then Tmc.lower rc rt else Scalar.lower rc rt


structure Prepared (src : AnfModule) where
  anf : AnfModule
  same : Equivalent src anf

structure Managed (src : AnfModule) extends Prepared src where
  rc : AnfModule
  checked : checkPerceusModule anf rc = true

structure Lowered (src : AnfModule) extends Managed src where
  tmc : Bool
  ir : SinterModule
  wf : checkModuleWf ir = true
  preserves : ∀ n xs mem, evalModule n ir xs mem = evalModule n (lowerChecked anf rc tmc) xs mem

structure Image (src : AnfModule) extends Lowered src where
  x : ByteArray
  xw : X64.X64ModWitness
  a : ByteArray
  aw : Arm64.Arm64ModWitness
  xok : checkNativeModuleX64 ir x xw = true
  aok : checkNativeModuleArm64 ir a aw = true

variable {src : AnfModule}

def Image.usage (p : Image src) : Usage :=
  ⟨slotCount p.ir,
   p.xw.funcs.foldl (fun n f => n + spills f.alloc) 0,
   p.aw.funcs.foldl (fun n f => n + spills f.alloc) 0,
   p.x.size, p.a.size⟩

/-- Counts refer to the entire linked image on each target, not a sum
across architectures. The allocation ratchet counts static fresh sites. -/
def memoryOK (m : Memory) : ScheduleStep → Bool
  | .assertZeroFreshAlloc => m.boxes + m.paps == 0
  | .assertMinReuses k => m.reuses >= k
  | .assertMaxPap k => m.paps <= k
  | _ => true

def meets (m : Memory) (u : Usage) (step : ScheduleStep) : Bool :=
  memoryOK m step && match step with
    | .assertMaxSpills k => max u.xSpills u.aSpills <= k
    | .assertMaxCodeBytes k => max u.xBytes u.aBytes <= k
    | _ => true

def start (m : AnfModule) : Prepared m := ⟨m, fun _ _ => Iff.rfl⟩

def prepare (s : Prepared src) : ScheduleStep → Except String (Prepared src)
  | .specialize l =>
    match Perceus.Specialize.specialize? s.anf l with
    | none => .ok s  -- no candidate within the given limits
    | some (out,ws) =>
      if h : Perceus.Specialize.checkAnfSpecialize s.anf out ws l then
        .ok ⟨out, fun xs v => (s.same xs v).trans
          (Perceus.Specialize.checkAnfSpecialize_sound _ _ _ _ h xs v)⟩
      else .error "specialization trace rejected"
  | .unboxContify =>
    .ok ⟨UnboxContify.unboxContify s.anf, fun xs v =>
      (s.same xs v).trans (UnboxContify.unboxContify_sound _ _ _)⟩
  | .inferBorrows =>
    .ok ⟨inferBorrowsModule s.anf, fun xs v =>
      (s.same xs v).trans (by simp only [inferBorrows_preserves])⟩
  | _ => .error "expected an ANF step"

def manage (s : Prepared src) : Except String (Managed src) :=
  let rc := elabPerceusSafe s.anf
  if h : checkPerceusModule s.anf rc then .ok ⟨s,rc,h⟩
  else .error "Perceus replay rejected (check for residual PAP, dynamic apply, array or projection)"

-- The lowerer uses reserved traps for exhaustion and unknown joins.
-- These are syntactically well formed. Never certify a truncated procedure.
private def complete (fn : SinterFunc) : Bool :=
  fn.decodeAllSlots.any fun slots => slots.all fun
    | .trap code => code != 97 && code != 98 && code != 99
    | _ => true

def lower (s : Managed src) (tmc : Bool) : Except String (Lowered src) := do
  if s.rc.funcs.length + Runtime.coreRuntimeFuncs.size > 65536 ||
      s.rc.funcs.any (fun d => d.params.length > 255) then
    throw "procedure table or arity exceeds the SSA representation"
  let ir := lowerChecked s.anf s.rc tmc
  unless (ir.funcs.toList.drop (ir.funcs.size - s.rc.funcs.length)).all complete do
    throw "incomplete lowering (bad join, exhausted fuel or malformed slots)"
  if h : checkModuleWf ir then return ⟨s,tmc,ir,h,fun _ _ _ => rfl⟩
  else throw "lowered module failed checkModuleWf"

def rewrite (s : Lowered src) : Except String (Lowered src) :=
  let (ir,tr) := optimizeAeGraph s.ir
  if h : checkAeRewriteStrict s.ir ir tr then
    if hw : checkModuleWf ir then
      .ok ⟨s.toManaged,s.tmc,ir,hw,fun n xs mem =>
        (checkAeRewrite_evalModule_sound _ _ _ n xs mem h).trans (s.preserves n xs mem)⟩
    else .error "rewritten module failed checkModuleWf"
  else .error "strict AeGraph replay rejected (entry calls are outside the strict fragment)"

def certify (s : Lowered src) : Except String (Image src) := do
  let some (x,xw) := X64.emitModuleX64OfWf s.ir s.wf | throw "x86-64 emission failed"
  let some (a,aw) := Arm64.emitModuleArm64OfWf s.ir s.wf | throw "ARM64 emission failed"
  if hx : checkNativeModuleX64OfWf s.ir x xw s.wf then
    if ha : checkNativeModuleArm64OfWf s.ir a aw s.wf then
      return ⟨s,x,xw,a,aw,(checkNativeModuleX64OfWf_eq _ _ _ s.wf).symm.trans hx,
        (checkNativeModuleArm64OfWf_eq _ _ _ s.wf).symm.trans ha⟩
    else throw "ARM64 native replay rejected"
  else throw "x86-64 native replay rejected"

inductive Stage (m : AnfModule) where
  | pureAnf (s : Prepared m)
  | managed (s : Managed m)
  | lowered (s : Lowered m)
  | measured (s : Image m)

def Stage.program : Stage src → AnfModule
  | .pureAnf s => s.anf
  | .managed s => s.rc
  | .lowered s => s.rc
  | .measured s => s.rc

def Stage.row (label : String) (stage : Stage src) : Row :=
  let m := memory stage.program
  match stage with
  | .lowered s => ⟨label,m,some (slotCount s.ir),none⟩
  | .measured s => ⟨label,m,some (slotCount s.ir),some s.usage⟩
  | _ => { label, mem := m }

def Stage.image : Stage src → Except String (Image src)
  | .measured s => .ok s
  | .lowered s => certify s
  | _ => .error "requires lower_ssa"

/-- An allocation assertion freezes ANF. A native assertion freezes the exact
images, so subsequent emission cannot change the register allocation. -/
def advance (s : Stage src) (step : ScheduleStep) : Except String (Stage src) := do
  match step with
  | .specialize _ | .unboxContify | .inferBorrows =>
    let .pureAnf p := s | throw "ANF already elaborated"
    return .pureAnf (← prepare p step)
  | .elabPerceus =>
    let .pureAnf p := s | throw "RC already elaborated"
    return .managed (← manage p)
  | .lowerSsa t =>
    let .managed p := s | throw "requires elab_perceus immediately before SSA (apart from assertions)"
    return .lowered (← lower p t)
  | .aeGraph =>
    let .lowered p := s | throw "requires SSA before any native assertions"
    return .lowered (← rewrite p)
  | .assertZeroFreshAlloc | .assertMinReuses _ | .assertMaxPap _ =>
    if let .pureAnf _ := s then throw "requires elab_perceus"
    let m := memory s.program
    unless memoryOK m step do
      throw s!"observed {m.boxes} fresh ctorBox, {m.paps} mkPap, {m.reuses} reuseCtor"
    return s
  | .assertMaxSpills _ | .assertMaxCodeBytes _ =>
    let p ← s.image
    let u := p.usage
    unless meets (memory p.rc) u step do
      throw s!"x64 {u.xSpills} spills, {u.xBytes} B | ARM64 {u.aSpills} spills, {u.aBytes} B"
    return .measured p
  | .emitCertifiedDualIsa => return .measured (← s.image)

structure Output (m : AnfModule) where
  image : Image m
  rows : List Row

private def execute (st : Stage src) (rows : List Row) (i : Nat) :
    List ScheduleStep → Except ScheduleError (Output src)
  | [] => .error ⟨i,"end","missing emit_certified"⟩
  | op :: ops =>
    match advance st op with
    | .error why => .error ⟨i,op.label,why⟩
    | .ok next =>
      let rs := next.row op.label :: rows
      match op, next with
      | .emitCertifiedDualIsa, .measured p =>
        if ops.isEmpty then .ok ⟨p,rs.reverse⟩
        else .error ⟨i,op.label,"emit_certified must be last"⟩
      | _, _ => execute next rs (i+1) ops

/-- Recheck all user ratchets on the final pair, in addition to stopping
at the first failing instruction with its source index. -/
def runCertifiedSchedule (m : AnfModule) (ops : List ScheduleStep) :
    Except ScheduleError (Output m) :=
  match execute (.pureAnf (start m)) [{ label := "erasure", mem := memory m }] 0 ops with
  | .error e => .error e
  | .ok out =>
    if ops.all (meets (memory out.image.rc) out.image.usage) then .ok out
    else .error ⟨ops.length,"emit_certified","final ratchet mismatch"⟩

/-- From a successful trace derive simulation of every terminating ANF call
by RC with an exact heap, semantic preservation of every SSA rewrite, and
partition of both actual byte streams, together with all user budgets. -/
theorem runCertifiedSchedule_sound {ops : List ScheduleStep} {out : Output src}
    (ok : runCertifiedSchedule src ops = .ok out) :
    let p := out.image
    (∀ step ∈ ops, meets (memory p.rc) p.usage step = true) ∧
    (∀ n xs v, evalPureModule n src xs = some v →
      ∃ rv h bound, (∀ k ≥ bound, evalRcModule k p.rc xs = .ok (rv,h)) ∧
        ValRel h rv v ∧ Exact h rv) ∧
    checkModuleWf p.ir = true ∧
    (∀ n xs mem, evalModule n p.ir xs mem =
      evalModule n (lowerChecked p.anf p.rc p.tmc) xs mem) ∧
    NativePartition (layoutX64 p.ir p.xw) p.x p.xw.observeTable ∧
    NativePartition (layoutArm64 p.ir p.aw) p.a p.aw.observeTable := by
  unfold runCertifiedSchedule at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i passed
  cases ok
  refine ⟨List.all_eq_true.mp passed,?_,out.image.wf,out.image.preserves,
    checkNativeModuleX64_partition out.image.xok,
    (checkNativeModuleArm64_sound _ _ _ out.image.aok).2.2.2.2.2.2.1⟩
  intro n xs v run
  obtain ⟨_,ev⟩ := (out.image.same xs v).mp ⟨n,run⟩
  exact checkPerceusModule_sound out.image.checked ev

#trjitt_verify_axioms runCertifiedSchedule_sound

/-- A CFG invariant for the actual lowering discharges the remaining
ANF-to-SSA obligation, once for every scheduled AeGraph rewrite. -/
theorem runCertifiedSchedule_scalar {ops : List ScheduleStep} {out : Output src}
    (ok : runCertifiedSchedule src ops = .ok out)
    {I : LowerSsaSim.Invariant} {budget fuel : Nat} {v : UInt64}
    (cfg : LowerSsaSim.Certified out.image.anf
      (lowerChecked out.image.anf out.image.rc out.image.tmc) I budget)
    (xs : List UInt64) (small : ∀ x ∈ xs, x.toNat < 2^63)
    (ev : evalPureModule fuel src (xs.map PureVal.scalar) = some (.scalar v)) :
    ∃ bound, ∀ k ≥ bound, ∃ sn, evalModule k out.image.ir (xs.map tagScalar) #[] =
      some (.returned (tagScalar v) #[] sn) := by
  obtain ⟨n,run⟩ := (out.image.same _ _).mp ⟨fuel,ev⟩
  refine ⟨n * budget, ?_⟩
  intro k hk
  rw [(runCertifiedSchedule_sound ok).2.2.2.1]
  exact LowerSsaSim.anf_to_machssa_cfg_simulates cfg xs small run hk

#trjitt_verify_axioms runCertifiedSchedule_scalar

def scalarExample : AnfModule :=
  ⟨[{name := "twice", params := [(0,.owned)],
     body := .letVal 1 (.prim .add (.var 0) (.var 0)) (.ret (.var 1))}],0⟩

def scalarSchedule : List ScheduleStep :=
  [.specialize {},.unboxContify,.inferBorrows,.elabPerceus,.lowerSsa true,.aeGraph,
   .assertZeroFreshAlloc,.assertMaxSpills 0,.assertMaxCodeBytes 256,.emitCertifiedDualIsa]

set_option maxRecDepth 65536 in
theorem runCertifiedSchedule_inhabited :
    (match runCertifiedSchedule scalarExample scalarSchedule with
     | .ok p =>
       p.image.x.size > 0 && p.image.a.size > 0 &&
       evalPureModule 16 scalarExample [.scalar 21] == some (.scalar 42) &&
       LowerSsaSim.returnedWord (evalModule 32 p.image.ir [tagScalar 21] #[]) == some (tagScalar 42)
     | .error _ => false) = true := by decide +kernel

#trjitt_verify_axioms runCertifiedSchedule_inhabited

/-! #tooth. Same one-field update, with an extra live outer box in the mutant. -/
def updateExample (extra : Bool) : AnfModule :=
  let tail := if extra then AnfExp.letVal 3 (.ctorBox 1 [.var 2]) (.ret (.var 3))
              else .ret (.var 2)
  ⟨[{ name := "update", params := [(0,.owned)],
      body := .cases 0 [.mk 0 false [1] (.letVal 2 (.ctorBox 0 [.var 1]) tail)] none }],0⟩

def updateSteps : List ScheduleStep :=
  [.elabPerceus,.assertMinReuses 1,.assertZeroFreshAlloc,.lowerSsa true,.emitCertifiedDualIsa]

set_option maxRecDepth 8192 in
theorem tooth_schedule_alloc_regression_refused :
    (match runCertifiedSchedule (updateExample true) updateSteps with
     | .error e => e.index == 2 && e.step == "assert_zero_alloc"
     | .ok _ => false) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem update_reuses :
    (match manage (start (updateExample false)) with
     | .ok p => memoryOK (memory p.rc) .assertZeroFreshAlloc &&
         memoryOK (memory p.rc) (.assertMinReuses 1)
     | .error _ => false) = true := by decide +kernel

#trjitt_verify_axioms tooth_schedule_alloc_regression_refused
#trjitt_verify_axioms update_reuses

theorem tooth_schedule_out_of_order :
    (match runCertifiedSchedule scalarExample [.lowerSsa false,.emitCertifiedDualIsa] with
     | .error e => e.index == 0 && e.step == "lower_ssa (tmc := false)"
     | .ok _ => false) = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem tooth_schedule_size_refused :
    (match runCertifiedSchedule scalarExample
      [.elabPerceus,.lowerSsa true,.assertMaxCodeBytes 0,.emitCertifiedDualIsa] with
     | .error e => e.index == 2 && e.step == "assert_code_bytes_le 0"
     | .ok _ => false) = true := by decide +kernel

#trjitt_verify_axioms tooth_schedule_out_of_order
#trjitt_verify_axioms tooth_schedule_size_refused

end Sinter.Elab
