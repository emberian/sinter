/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.DeclCache
import Sinter.Core.RegionLower
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Exe
import Std.Sync.Mutex

/-! Demand compilation for a fixed set of procedure ordinals.

The reference machine fetches from a partially populated SSA image. A call
needs the callee's block header to bind its arguments, even at the fuel
boundary. Reading this header forces one lowering thunk but does not issue
a native compile request until control reaches the procedure. The Linux
driver below resolves the same ordinals from actual native calls.
-/
set_option autoImplicit false
namespace Sinter.Jit.LazyStubJit
open Ir Backend Perceus

structure Program where
  abi : SinterModule
  bodies : Array (Thunk SinterFunc)
  size_eq : bodies.size = abi.funcs.size

namespace Program

def size (p : Program) := p.abi.funcs.size

def ofModule (m : SinterModule) : Program :=
  ⟨m, m.funcs.map fun f => Thunk.mk fun _ => f, by simp⟩

private def header (d : AnfFunDecl) : SinterFunc :=
  {name := d.name, arity := d.params.length.toUInt8, retTy := .i64
   numRegs := 0, numOps := 0, regTypes := #[], blocks := #[], opsSlab := .empty, argsSlab := .empty}

/-- Bare ANF uses the ordinary tagged word calling convention. Only
signatures are needed by the per-declaration WF checker. -/
def ofAnf (m : AnfModule) (fuel := 512) : Option Program := do
  let ds := m.funcs.toArray
  guard (ds.size ≤ 65535 && m.entryFunc < ds.size)
  let headers := ds.map header
  let bodies := ds.mapIdx fun i d => Thunk.mk fun _ => lowerAnfDecl #[] d fuel (self := some i)
  return ⟨{funcs := headers, entryFunc := m.entryFunc.toUInt16},bodies,by simp [bodies,headers]⟩

/-- Runtime-backed ANF before RC insertion. Reuse the module planner for
the exact PAP, apply and release ordinals. It sees only headers for user
procedures. RC insertion and SSA generation are suspended together.
Closed-object interning is disabled because it depends on source order. -/
def ofRuntimeAnf (m : AnfModule) (fuel := 512) : Option Program := do
  guard (m.entryFunc < m.funcs.length)
  -- Specialization can leave a let's raw representation on the signature.
  -- The runtime lowerer reads the binder itself when choosing word coercions.
  let m := freshenModule {m with funcs := m.funcs.map AnfFunDecl.closeSlots}
  let rt := Runtime.runtimeFuncs
  let (users,abi) := LowerM.lowerModuleWith (#[] : Array (Thunk SinterFunc))
    (fun acc calls c d =>
      let body := Thunk.mk fun _ =>
        let rc := Frontend.UnitLower.rc calls (max fuel (Inline.depth d.body + 1)) d
        (Core.NatLoopUnswitch.lower calls {c with enabled := false, table := []} rc).1
      (acc.push body,header d,[])) m rt fuel
  guard (abi.entryFunc.toNat < abi.funcs.size && users.size == m.funcs.length)
  let bodies := abi.funcs.mapIdx fun i f =>
    if i < rt.size then Thunk.mk fun _ => f
    else users[i-rt.size]?.getD (Thunk.mk fun _ => f)
  return ⟨abi,bodies,by simp [bodies]⟩

/-- Kernel erasure and specialization establish the callable ordinals.
Only a requested procedure goes through per-declaration lowering. -/
def ofKEnv (env : Frontend.KEnv) (entry : Frontend.KName) (fuel := 512) :
    Except String Program := do
  let (m,exports,_) ← (Frontend.prepareExecutableEntries env [(entry.toString,entry)]
    Runtime.runtimeFuncs fuel).mapError reprStr
  let [(_,i)] := exports | throw "missing JIT export"
  let some p := ofRuntimeAnf {m with entryFunc := i} fuel | throw "invalid JIT module layout"
  return p

def body (p : Program) (i : Nat) : SinterFunc :=
  if h : i < p.bodies.size then p.bodies[i].get else default

def eager (p : Program) : SinterModule :=
  {p.abi with funcs := p.bodies.map Thunk.get}

@[simp] theorem eager_size (p : Program) : p.eager.funcs.size = p.size := by
  simp [eager,size,p.size_eq]

theorem eager_at (p : Program) (i : Nat) (h : i < p.eager.funcs.size) :
    p.eager.funcs[i] = p.body i := by
  have b : i < p.bodies.size := by simpa [eager] using h
  simp [body,b,eager]

@[simp] theorem eager_ofModule (m : SinterModule) : (ofModule m).eager = m := by
  simp [eager,ofModule,Array.map_map,Function.comp_def,Thunk.get]

private def row (fuel : Nat) (x : AnfFunDecl × Nat) :=
  lowerAnfDecl #[] x.1 fuel (self := some x.2)

private def collect (fuel : Nat) (a : Unit × Array SinterFunc) (x : AnfFunDecl × Nat) :=
  (a.1,a.2.push (row fuel x))

private theorem collect_eq (fuel : Nat) (xs : List (AnfFunDecl × Nat)) (a : Array SinterFunc) :
    xs.foldl (collect fuel) ((),a) = ((),a ++ (xs.map (row fuel)).toArray) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,collect,ih]
    simp

set_option maxHeartbeats 1000000 in
/-- For bare ANF the eager side is exactly the project's whole-module
lowerer, including its self-tail-loop decision and entry ordinal. -/
theorem eager_ofAnf {m : AnfModule} {fuel : Nat} {p : Program}
    (h : ofAnf m fuel = some p) :
    p.eager = lowerAnfToSinterModule m #[] fuel := by
  unfold ofAnf at h
  simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  obtain ⟨_,ok,rfl⟩ := h
  have bound : m.funcs.length ≤ 65535 ∧ m.entryFunc < m.funcs.length := by
    simpa [guard] using ok
  let fs := m.funcs.zipIdx.foldl (collect fuel) ((),#[])
  have cold : lowerAnfToSinterModule m #[] fuel =
      (if 0 + fs.2.size + (#[] : Array SinterFunc).size > 65535 then
        (((),{funcs := #[], entryFunc := noReg}) : Unit × SinterModule)
       else ((),{funcs := #[] ++ fs.2 ++ #[], entryFunc := (0 + m.entryFunc).toUInt16})).2 := by
    -- The bare planner maps the lowerer before accumulating its rows.
    -- Fuse that traversal to compare the suspended and eager procedures.
    simp only [lowerAnfToSinterModule, LowerM.lowerModuleWith, List.foldl_map]
    rfl
  rw [cold]
  simp [fs,collect_eq,Nat.not_lt.mpr bound.1,eager,List.mapIdx_toArray,List.mapIdx_eq_zipIdx_map,
    List.map_map,Function.comp_def,Thunk.get,row]

structure Stencil where
  ssa : SinterFunc
  native : RuntimeTemplate X64.X64FuncWitness

/-- Preserve the allocation and block witness discarded by residentX64.
This lets publication replay the *linked* body without reallocating. -/
def stencil (m : SinterModule) (f : SinterFunc) : Option Stencil := do
  let data := replayData f
  guard (WfFast.replay m.funcs f data.slices)
  let t ← X64.declTemplate false m f (← data.native)
  guard (t.target == 0)
  return ⟨f,t⟩

def emit (p : Program) (f : SinterFunc) : Option Stencil :=
  stencil p.abi (Core.prepareNative f)

private abbrev CachePiece := RuntimeTemplate (AllocPlan × Array (Bool × Bool))

/-- The witness-preserving producer emits exactly the resident DeclCache
buffer, even on rejection. No second compilation is performed. -/
theorem stencil_eq (m : SinterModule) (f : SinterFunc) :
    (stencil m f).map (·.native.buf) = DeclCache.residentX64 m f := by
  let data := replayData f
  let gen : Option CachePiece := do
    let d ← data.native
    let t ← X64.declTemplate false m f d
    return ⟨t.buf,(t.witness.alloc,t.witness.shortFlags),t.target,t.blocks⟩
  have cache : DeclCache.residentX64 m f = (do
      guard (WfFast.replay m.funcs f data.slices)
      let t ← gen
      guard (t.target == 0)
      return t.buf) := by rfl
  rw [cache]
  unfold stencil
  dsimp only [gen,data]
  cases hw : WfFast.replay m.funcs f (replayData f).slices <;> simp [guard] <;> try rfl
  cases hn : (replayData f).native with
  | none => rfl
  | some d =>
    simp only [Option.bind_some,Function.comp_apply]
    cases X64.declTemplate false m f d with
    | none => rfl
    | some t => simp only [Option.bind_some]; split <;> rfl

theorem stencil_spec {m : SinterModule} {f : SinterFunc} {s : Stencil}
    (h : stencil m f = some s) :
    s.ssa = f ∧ checkFuncWf m.funcs s.ssa = true ∧
      DeclCache.residentX64 m s.ssa = some s.native.buf := by
  have saved := h
  simp only [stencil,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_,wf,_,_,_,_,_,_,rfl⟩ := h
  refine ⟨rfl,?_,?_⟩
  · unfold checkFuncWf
    rw [WfFast.checkFuncSlices_eq_replay]
    simp [guard] at wf
    exact wf
  · dsimp only
    rw [← stencil_eq,saved]
    rfl

end Program

/-- A closed Boolean export and its monotonically numbered source table.
The synthetic root is never visible to library definitions. The generic
array layout is fixed for the life of the program, since a future caller
cannot undo an already published packed layout. -/
structure KernelProgram where
  private state : Frontend.EraseSt
  private entry : Nat
  private fuel : Nat

def KernelProgram.size (p : KernelProgram) := p.state.outFuncs.size

private def reserveRoot (s : Frontend.EraseSt) (name : Frontend.KName)
    (body : Frontend.KExpr) (fuel : Nat) : Except String KernelProgram := do
  let (i,s) ← ((Frontend.EraseM.decisionRoot fuel name body).run s).mapError reprStr
  return ⟨s,i,fuel⟩

/-- Prepare just the closed root. Only the telescopes of direct callees
are opened. Their bodies stay suspended until the child's first call. -/
def Program.ofKEnvLazy (env : Frontend.KEnv) (entry : Frontend.KName) (fuel := 512) :
    Except String KernelProgram := do
  let .defn n [] (.const (.str .anonymous "Bool") []) body none :: ds := env.decls
    | throw "expected a closed Boolean root"
  unless n == entry && env.csimpRules.isEmpty do throw "invalid lazy decision envelope"
  let view := Frontend.CompileEnv.indexed ⟨ds,[]⟩
  reserveRoot {env := view, world := true, wideNames := some {}, units := {pending := some {}}}
    n body fuel

/-- A negative native result is cached too. SSA evaluation remains total
on malformed and non-native inputs, and native publication fails closed. -/
structure Entry (p : Program) where
  index : Nat
  fn : SinterFunc
  code : Option Program.Stencil
  origin : fn = p.body index
  generated : code = p.emit fn

def compile (p : Program) (i : Nat) : Entry p :=
  let f := p.body i
  ⟨i,f,p.emit f,rfl,rfl⟩

theorem Entry.canonical {p : Program} (e : Entry p) : e = compile p e.index := by
  rcases e with ⟨i,f,b,rfl,rfl⟩
  rfl

/-- The SSA view is updated alongside the slot. Both arrays are indexed
by the source module, so a hit can never cross recompilations of a module. -/
structure JitTable (p : Program) where
  slots : Array (Option (Entry p))
  view : SinterModule
  compiled : List Nat
  capacity : slots.size = p.size
  extent : view.funcs.size = p.size
  unique : compiled.Nodup
  log_ok : ∀ i, i ∈ compiled ↔ (slots[i]?.join).isSome
  exactHit : ∀ i (h : i < view.funcs.size), i ∈ compiled →
    slots[i]?.join = some (compile p i) ∧ view.funcs[i] = p.body i

namespace JitTable
variable {p : Program}

def empty (p : Program) : JitTable p :=
  ⟨Array.replicate p.size none, p.abi, [], by simp, rfl, by simp,
    by intro i; simp [Array.getElem?_replicate]; split <;> simp,
    by simp⟩

@[simp] theorem unresolved (p : Program) (i : Nat) :
    (empty p).slots[i]?.join = none := by
  simp [empty, Array.getElem?_replicate]; split <;> rfl

private def put (t : JitTable p) (i : Nat) (e : Entry p) (same : e.index = i)
    (ok : i < p.size) (miss : (t.slots[i]?.join).isSome = false) : JitTable p :=
  let slots := t.slots.set i (some e) (t.capacity.symm ▸ ok)
  let fs := t.view.funcs.set i e.fn (t.extent.symm ▸ ok)
  { slots, view := {t.view with funcs := fs}, compiled := i :: t.compiled
    capacity := by simp [slots,t.capacity]
    extent := by simp [fs,t.extent]
    unique := List.nodup_cons.mpr ⟨by rw [t.log_ok,miss]; decide,t.unique⟩
    log_ok := by
      intro j
      by_cases eq : i = j
      · subst j; simp [slots]
      · simp [slots,eq,Ne.symm eq,t.log_ok]
    exactHit := by
      intro j h mem
      by_cases eq : i = j
      · subst j
        have can := e.canonical
        rw [same] at can
        simp [slots,fs,can,compile]
      · have old := t.exactHit j (by simpa [fs] using h)
          ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
        simpa [slots,fs,Array.getElem_set,Array.getElem?_set,eq,Ne.symm eq] using old }

/-- Publication is single assignment, including when a caller presents
an otherwise well-formed entry under a different index. -/
def install (t : JitTable p) (i : Nat) (e : Entry p) : Option (JitTable p) :=
  if same : e.index = i then
    if ok : i < p.size then
      if miss : (t.slots[i]?.join).isSome = false then some (t.put i e same ok miss)
      else none
    else none
  else none

theorem refuse {i : Nat} (t : JitTable p) (e : Entry p) (h : e.index ≠ i) :
    t.install i e = none := by simp [install,h]

def resolve (t : JitTable p) (i : Nat) : JitTable p :=
  if ok : i < p.size then
    if miss : (t.slots[i]?.join).isSome = false then
      t.put i (compile p i) rfl ok miss
    else t
  else t

theorem hit (t : JitTable p) {i : Nat} (h : i ∈ t.compiled) : t.resolve i = t := by
  simp [resolve,(t.log_ok i).mp h]

theorem resolved (t : JitTable p) {i : Nat} (h : i < p.size) :
    i ∈ (t.resolve i).compiled := by
  rw [resolve,dite_eq_left h]
  split
  · exact List.mem_cons_self
  · rename_i h
    rw [t.log_ok]
    cases e : t.slots[i]?.join.isSome
    · exact False.elim (h e)
    · rfl

theorem cached (t : JitTable p) {i : Nat} (h : i < p.size) :
    (t.resolve i).slots[i]?.join = some (compile p i) ∧
    (t.resolve i).resolve i = t.resolve i := by
  have mem := t.resolved h
  exact ⟨((t.resolve i).exactHit i (by rwa [(t.resolve i).extent]) mem).1,hit _ mem⟩

theorem resolve_subset (t : JitTable p) (i j : Nat)
    (h : j ∈ (t.resolve i).compiled) : j = i ∨ j ∈ t.compiled := by
  unfold resolve at h
  split at h
  · split at h
    · exact List.mem_cons.mp h
    · exact .inr h
  · exact .inr h

end JitTable

/-- Exactly the other procedure read by a single SSA transition. -/
private def target (s : ExecState) (f : SinterFunc) : Nat :=
  match f.getSlot? s.pc.toNat with
  | some (.call _ _ _ i ..) | some (.tailCall i ..) => i.toNat
  | _ => s.funcId.toNat

namespace JitTable
variable {p : Program}

/-- Argument binding reads the callee's headers. The transient image is
needed only on a first call, and shares the memoized lowering with compile. -/
private def supply (t : JitTable p) (j : Nat) : SinterModule :=
  if (t.slots[j]?.join).isSome then t.view
  else {t.view with funcs := t.view.funcs.setIfInBounds j (p.body j)}

private theorem supply_size (t : JitTable p) (j : Nat) :
    (t.supply j).funcs.size = p.size := by
  unfold supply; split <;> simp [t.extent]

private theorem supply_at (t : JitTable p) (i j : Nat)
    (h : i < (t.supply j).funcs.size) (read : i = j ∨ i ∈ t.compiled) :
    (t.supply j).funcs[i] = p.body i := by
  have hi : i < t.view.funcs.size := by rwa [t.extent, ← t.supply_size j]
  unfold supply at h ⊢
  split at *
  · apply (t.exactHit i hi _).2
    rcases read with rfl|mem
    · exact (t.log_ok _).mpr (by assumption)
    · exact mem
  · by_cases eq : i = j
    · subst j; simp
    · exact (Array.getElem_setIfInBounds_ne hi (Ne.symm eq)).trans
        (t.exactHit i hi (read.resolve_left eq)).2

def step (t : JitTable p) (s : ExecState) : Option StepOutcome :=
  if hi : s.funcId.toNat < t.view.funcs.size then
    stepState (t.supply (target s t.view.funcs[s.funcId.toNat])) s
  else none

set_option maxHeartbeats 2000000 in
theorem step_eq (t : JitTable p) (s : ExecState)
    (ready : s.funcId.toNat < p.size → s.funcId.toNat ∈ t.compiled) :
    t.step s = stepState p.eager s := by
  unfold step
  split
  next hi =>
    have ok := ready (by rwa [← t.extent])
    rw [(t.exactHit _ hi ok).2]
    let j := target s (p.body s.funcId.toNat)
    let m := t.supply j
    have hm : s.funcId.toNat < m.funcs.size := by rwa [supply_size, ← t.extent]
    have he : s.funcId.toNat < p.eager.funcs.size := by rwa [Program.eager_size, ← t.extent]
    have here : m.funcs[s.funcId.toNat] = p.body s.funcId.toNat :=
      t.supply_at _ j hm (.inr ok)
    change stepState m s = _
    simp only [stepState,stepWith,hm,he,↓reduceDIte,
      here,p.eager_at _ he]
    split
    · cases ins : (p.body s.funcId.toNat).getSlot? s.pc.toNat with
      | none => rfl
      | some op =>
        cases op <;> try rfl
        case call _ _ _ c _ _ _ | tailCall c _ _ _ =>
          have tgt : c.toNat = j := by simp [j,target,ins]
          by_cases hc : c.toNat < p.size
          · have a : c.toNat < m.funcs.size := by rwa [supply_size]
            have b : c.toNat < p.eager.funcs.size := by rwa [Program.eager_size]
            have there : m.funcs[c.toNat] = p.body c.toNat := t.supply_at _ j a (.inl tgt)
            simp only [a,b,↓reduceDIte,there,p.eager_at _ b]
          · have a : ¬ c.toNat < m.funcs.size := by rwa [supply_size]
            have b : ¬ c.toNat < p.eager.funcs.size := by rwa [Program.eager_size]
            simp only [a,b,↓reduceDIte]
    · rfl
  next hi =>
    have bad : ¬ s.funcId.toNat < p.eager.funcs.size := by rwa [Program.eager_size, ← t.extent]
    simp only [stepState,stepWith,bad,↓reduceDIte]

end JitTable

variable {p : Program}

structure Result (p : Program) where
  outcome : Option StepOutcome
  table : JitTable p

def run (t : JitTable p) (s : ExecState) : Nat → Result p
  | 0 => ⟨none,t⟩
  | n+1 =>
    let u := t.resolve s.funcId.toNat
    match u.step s with
    | some (.next s') => run u s' n
    | done => ⟨done,u⟩

/-- Independent dynamic footprint of the *reference* machine, including
the last instruction before a trap or a fuel cutoff. -/
def entered (m : SinterModule) (s : ExecState) : Nat → List Nat
  | 0 => []
  | n+1 => s.funcId.toNat :: match stepState m s with
    | some (.next s') => entered m s' n
    | _ => []

theorem run_spec (t : JitTable p) (s : ExecState) (fuel : Nat) :
    (run t s fuel).outcome = runSteps fuel p.eager s ∧
    ∀ i ∈ (run t s fuel).table.compiled, i ∈ t.compiled ∨ i ∈ entered p.eager s fuel := by
  induction fuel generalizing t s with
  | zero => exact ⟨rfl,fun _ h => .inl h⟩
  | succ n ih =>
    rw [run,runSteps,entered]
    dsimp only
    rw [JitTable.step_eq _ _ (fun h => t.resolved h)]
    have now (i) (mem : i ∈ (t.resolve s.funcId.toNat).compiled) :
        i ∈ t.compiled ∨ i = s.funcId.toNat := (t.resolve_subset _ _ mem).symm
    cases stepState p.eager s with
    | none => exact ⟨rfl, fun i h => (now i h).imp_right fun e => List.mem_cons.mpr (.inl e)⟩
    | some out =>
      cases out
      case next s' =>
        have recStep := ih (t.resolve s.funcId.toNat) s'
        refine ⟨recStep.1,?_⟩
        intro i hi
        rcases recStep.2 i hi with prev | later
        · exact (now i prev).imp_right fun e => List.mem_cons.mpr (.inl e)
        · exact .inr (List.mem_cons.mpr (.inr later))
      all_goals exact ⟨rfl, fun i h => (now i h).imp_right fun e => List.mem_cons.mpr (.inl e)⟩

private def start (id : UInt16) (f : SinterFunc) (args : List UInt64) (a : Array ArenaView) :
    Option ExecState :=
  if hb : 0 < f.blocks.size then
    let b := f.blocks[0]
    match f.getArgs b.paramsOff b.paramsCnt with
    | some xs =>
      if xs.length == args.length then some {
        funcId := id, blkId := 0, pc := b.startOp, frames := [], arenas := a, snaps := []
        regs := bindParams (Array.replicate f.numRegs.toNat 0) xs args }
      else none
    | none => none
  else none

def initial (p : Program) (args : List UInt64) (a : Array ArenaView) : Option ExecState :=
  if p.abi.entryFunc.toNat < p.size then
    start p.abi.entryFunc (p.body p.abi.entryFunc.toNat) args a
  else none

def lazyJit (fuel : Nat) (p : Program) (args : List UInt64) (a : Array ArenaView) : Result p :=
  match initial p args a with
  | some s => run (.empty p) s fuel
  | none => ⟨none,.empty p⟩

def dynamicallyEnteredSet (fuel : Nat) (p : Program) (args : List UInt64) (a : Array ArenaView) :=
  match initial p args a with
  | some s => entered p.eager s fuel
  | none => []

private theorem eval_initial (fuel : Nat) (p : Program) (args : List UInt64) (a : Array ArenaView) :
    evalModule fuel p.eager args a = (initial p args a).bind (runSteps fuel p.eager) := by
  unfold evalModule initial
  have ent : p.eager.entryFunc = p.abi.entryFunc := rfl
  rw [ent]
  by_cases h : p.abi.entryFunc.toNat < p.eager.funcs.size
  · have ok := h
    rw [Program.eager_size] at ok
    simp only [h,ok,↓reduceDIte,↓reduceIte,Program.eager_at,start]
    split
    · rename_i hb
      let f := p.body p.abi.entryFunc.toNat
      cases (p.body p.abi.entryFunc.toNat).getArgs (f.blocks[0]'hb).paramsOff (f.blocks[0]'hb).paramsCnt with
      | none => rfl
      | some xs => dsimp only; split <;> rfl
    · rfl
  · have bad := h
    rw [Program.eager_size] at bad
    simp only [h,bad,↓reduceDIte,↓reduceIte,Option.bind_none]

/-- No well-formedness or termination premise. Equality includes malformed
input, exhaustion, traps, both register banks in the machine, observations
and the final arenas. Each cached stencil is the eager compiler's stencil
for that exact declaration, and the miss log has no repeats. -/
theorem lazyJit_eq_eagerEval (fuel : Nat) (p : Program) (args : List UInt64) (a : Array ArenaView) :
    let r := lazyJit fuel p args a
    r.outcome = evalModule fuel p.eager args a ∧
    r.table.compiled ⊆ dynamicallyEnteredSet fuel p args a ∧
    r.table.compiled.Nodup ∧
    ∀ i ∈ r.table.compiled, r.table.slots[i]?.join = some (compile p i) := by
  dsimp only
  refine ⟨?_,?_,JitTable.unique _,?_⟩
  · rw [eval_initial,lazyJit]
    cases initial p args a with
    | none => rfl
    | some s => exact (run_spec (.empty p) s fuel).1
  · unfold lazyJit dynamicallyEnteredSet
    cases initial p args a with
    | none => exact List.nil_subset _
    | some s =>
      intro i hi
      exact ((run_spec (.empty p) s fuel).2 i hi).resolve_left (by simp [JitTable.empty])
  · intro i hi
    let t := (lazyJit fuel p args a).table
    have lt : i < t.slots.size := by
      apply Nat.lt_of_not_ge
      intro bad
      have present := (t.log_ok i).mp hi
      simp [Array.getElem?_eq_none bad] at present
    exact (t.exactHit i (by rwa [t.extent, ← t.capacity]) hi).1

theorem lazyJit_module (fuel : Nat) (m : SinterModule) (args : List UInt64) (a : Array ArenaView) :
    (lazyJit fuel (.ofModule m) args a).outcome = evalModule fuel m args a := by
  simpa using (lazyJit_eq_eagerEval fuel (.ofModule m) args a).1

theorem lazyJit_anf {m : AnfModule} {budget : Nat} (h : Program.ofAnf m budget = some p)
    (fuel : Nat) (args : List UInt64) (a : Array ArenaView) :
    (lazyJit fuel p args a).outcome = evalModule fuel (lowerAnfToSinterModule m #[] budget) args a :=
  (lazyJit_eq_eagerEval fuel p args a).1.trans (by rw [Program.eager_ofAnf h])

namespace Native
open Sinter.Object.Elf64Exe
open Sinter.Object.NativePorts.X64Asm (addI addR subR cmpI cmpR testR syscall mov imm
  load store loadAt storeAt indexed atReg lea callReg decR)
open X64

/- The Linux worker is a freestanding ELF. Layout in the anonymous mapping:
   0..15 reply, 16 next text address, 24 command, 32..79 invocation,
   80..95 publication header, 128..191 arena descriptors, 4096.. table.
   The kernel must honor the non-destructive mapping hint. Each body owns
   fresh pages, switched from RW to RX before its address becomes visible. -/
private def stateBase : Nat := 0x10000000
private def slotsBase := stateBase + 4096
def firstText : Nat := 0x10100000
private def limit : Nat := 0x50000000
private def arenaSize : Nat := 0x10000000
private def missPC := base + startOff + 5
def stubPC (i : Nat) := base + codeOff + 12 * i

/-- Both E8 and E9 target this fixed-width entry. MOV EAX,i leaves all
ABI arguments intact. FF /4 then jumps through [8*RAX + slotsBase]. -/
def stub (i : Nat) (b : CodeBuf) : CodeBuf :=
  (((b.push8 0xb8).pushU32LE i.toUInt32).push3 0xff 0x24 0xc5).pushU32LE slotsBase.toUInt32

theorem stub_size (i : Nat) (b : CodeBuf) : (stub i b).size = b.size + 12 := by
  simp [stub, CodeBuf.pushU32LE, CodeBuf.push4, CodeBuf.push3, CodeBuf.push8,
    CodeBuf.size, Nat.add_assoc]

def displacement (count pc offset i : Nat) : Option Int :=
  if i < count then relative32 (pc + offset + 4) (stubPC i) else none

theorem displacement_ok {count pc offset i : Nat} {d : Int}
    (ok : displacement count pc offset i = some d) :
    i < count ∧ -2147483648 ≤ d ∧ d < 2147483648 ∧
      ((pc + offset + 4 : Nat) : Int) + d = stubPC i := by
  unfold displacement at ok
  split at ok
  · exact ⟨by assumption, relative32_sound ok⟩
  · contradiction

/-- Resolve only checked rel32 call/jump sites. Local branches have already
been sealed by the back end. The source image never moves after patching. -/
def link (count pc : Nat) (buf : CodeBuf) : Option ByteArray := do
  guard (firstText ≤ pc && pc % 4096 == 0 && 0 < buf.size && pc + buf.size ≤ limit)
  let mut out := buf
  let mut endOfLast := 0
  for fix in buf.fixups do
    let .func j := fix.target | none
    let .rel32 := fix.kind | none
    guard (endOfLast < fix.offset && fix.offset + 4 ≤ out.size)
    let op ← out.bytes[fix.offset-1]?
    guard (op == 0xe8 || op == 0xe9)
    let d ← displacement count pc fix.offset j
    out := out.patchU32LE fix.offset (Int32.ofInt d).toUInt32
    endOfLast := fix.offset + 4
  return out.bytes

/-- Materialize call destinations once per session. -/
structure Destinations (p : Program) where
  pcs : Array Nat
  exactPC : pcs = (Array.range p.size).map stubPC

def destinations (p : Program) : Destinations p :=
  ⟨(Array.range p.size).map stubPC,rfl⟩

theorem Destinations.at_slot (d : Destinations p) (i : Nat) (h : i < p.size) :
    d.pcs[i]? = some (stubPC i) := by simp [d.exactPC,h]

-- The emitter schedules cold calls using the whole ABI. A singleton
-- replay loses the callee names, so recompute that placement before
-- narrowing to one function. No body besides the requested one is forced.
def replayOrder (abi : SinterModule) (fn : SinterFunc) (data : ReplayData) : Array Nat :=
  if fn.blocks.size ≤ 1 || !fn.nativeOrder.isEmpty then fn.nativeOrder else
    let slow := Opt.CodeLayout.slowCalls abi (Opt.CodeLayout.deps data.slices)
    (Opt.CodeLayout.placement fn data.flow data.points slow).ids

private def replayWith (d : Destinations p) (pc : Nat) (s : Program.Stencil)
    (data : ReplayData) : Option Cert.NativeLayout :=
  let fn := {s.ssa with nativeOrder := replayOrder p.abi s.ssa data}
  let w := { s.native.witness with entryOff := pc, blkOffs := s.native.blocks.map (pc + ·) }
  Cert.stepX64Cached d.pcs (fun _ _ => data) false
    {funcs := #[fn],entryFunc := 0} ⟨#[w],#[]⟩ {cursor := pc} 0

def replay (d : Destinations p) (pc : Nat) (s : Program.Stencil) : Option Cert.NativeLayout :=
  replayWith d pc s (replayData s.ssa)

/-- Sharing the allocation check's decoded slices and liveness data gives
the same result as decoding the placed procedure again from scratch. -/
theorem replay_eq (d : Destinations p) (pc : Nat) (s : Program.Stencil) :
    let fn := {s.ssa with nativeOrder := replayOrder p.abi s.ssa (replayData s.ssa)}
    let w := {s.native.witness with entryOff := pc, blkOffs := s.native.blocks.map (pc + ·)}
    replay d pc s = Cert.stepX64Cached d.pcs (fun _ => replayData) false
      {funcs := #[fn],entryFunc := 0} ⟨#[w],#[]⟩ {cursor := pc} 0 := by
  intro fn w
  have data : replayData fn = replayData s.ssa := by rfl
  have singleton : #[fn][0]? = some fn := by rfl
  change Cert.stepX64Cached d.pcs (fun _ _ => replayData s.ssa) false
    {funcs := #[fn],entryFunc := 0} ⟨#[w],#[]⟩ {cursor := pc} 0 = _
  simp only [Cert.stepX64Cached, Cert.withReplay, singleton, Option.bind_eq_bind,
    Option.bind_some, data]

def observations (pc : Nat) (s : Program.Stencil) :=
  s.native.buf.obs.toList.map fun o => {o with nativeOff := (pc + o.nativeOff.toNat).toUInt32}

def checkedLink (d : Destinations p) (pc : Nat) (s : Program.Stencil) : Option ByteArray := do
  let bytes ← link p.size pc s.native.buf
  let data := replayData s.ssa
  guard (Cert.checkStorage s.ssa s.native.witness.alloc 10 12 data)
  let layout ← replayWith d pc s data
  guard (layout.cursor == pc + bytes.size && layout.text == bytes &&
    decide (layout.obsRev.reverse = observations pc s))
  return bytes

theorem checkedLink_ok {d : Destinations p} {pc : Nat} {s : Program.Stencil} {bytes : ByteArray}
    (h : checkedLink d pc s = some bytes) :
    link p.size pc s.native.buf = some bytes ∧
    Cert.checkAllocNonAliasing s.ssa s.native.witness.alloc 10 12 = true ∧
    ∃ l, replay d pc s = some l ∧ l.cursor = pc + bytes.size ∧ l.text = bytes ∧
      l.obsRev.reverse = observations pc s := by
  simp only [checkedLink,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_,linked,_,alloc,l,layout,_,ok,rfl⟩ := h
  simp [guard] at alloc ok
  exact ⟨linked,alloc,l,layout,ok⟩

/-- The parent binds each response to the requested ordinal. A stale hit
or second publication is a protocol error, never a new compilation. -/
structure Publication (p : Program) where
  table : JitTable p
  bytes : ByteArray

private def finishPublication (u : JitTable p) (i pc : Nat) (d : Destinations p) :
    Option (Publication p) := do
  let some e ← u.slots[i]? | none
  let sig ← p.abi.funcs[i]?
  guard (e.index == i && e.fn.arity == sig.arity && e.fn.retTy == sig.retTy)
  let bytes ← checkedLink d pc (← e.code)
  return ⟨u,bytes⟩

def publish (t : JitTable p) (i pc : Nat) (d : Destinations p := destinations p) : Option (Publication p) := do
  guard (i < p.size && t.slots[i]?.join.isNone)
  finishPublication (t.resolve i) i pc d

theorem publish_ok {d : Destinations p} {t : JitTable p} {i pc : Nat} {r : Publication p}
    (h : publish t i pc d = some r) :
    t.slots[i]?.join = none ∧ r.table = t.resolve i ∧
    r.table.slots[i]?.join = some (compile p i) ∧
    ((compile p i).code.bind (checkedLink d pc)) = some r.bytes := by
  unfold publish finishPublication at h
  simp only [bind,Option.bind_eq_some_iff,pure] at h
  obtain ⟨_,check,slot,hit,rest⟩ := h
  have cond : i < p.size ∧ t.slots[i]?.join = none := by
    simpa [guard] using check
  have exactSlot := (t.cached cond.1).1
  rw [hit] at exactSlot
  cases slot with
  | none => contradiction
  | some e =>
    change some e = some (compile p i) at exactSlot
    cases Option.some.inj exactSlot
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at rest
    obtain ⟨_,_,_,_,b,hb,bytes,hbytes,rfl⟩ := rest
    exact ⟨cond.2,rfl,(t.cached cond.1).1,by simp [hb,hbytes]⟩

/-- A successful publication comes from this exact SSA function, passes
the function checker in the immutable ABI, uses the resident compiler's
stencil, and has exactly the replayed bytes and observation table at pc. -/
theorem publish_verified {d : Destinations p} {t : JitTable p} {i pc : Nat} {r : Publication p}
    (h : publish t i pc d = some r) :
    ∃ s layout, (compile p i).code = some s ∧
      s.ssa = Core.prepareNative (p.body i) ∧ checkFuncWf p.abi.funcs s.ssa = true ∧
      DeclCache.residentX64 p.abi s.ssa = some s.native.buf ∧
      Cert.checkAllocNonAliasing s.ssa s.native.witness.alloc 10 12 = true ∧
      replay d pc s = some layout ∧ layout.text = r.bytes ∧ layout.cursor = pc + r.bytes.size ∧
      layout.obsRev.reverse = observations pc s := by
  obtain ⟨s,emitted,linked⟩ := Option.bind_eq_some_iff.mp (publish_ok h).2.2.2
  obtain ⟨_,alloc,l,layout,stop,bytes,obs⟩ := checkedLink_ok linked
  change Program.stencil p.abi (Core.prepareNative (p.body i)) = some s at emitted
  obtain ⟨source,wf,cache⟩ := Program.stencil_spec emitted
  exact ⟨s,l,emitted,source,wf,cache,alloc,layout,bytes,stop,obs⟩

private inductive Label where
  | boot | miss | init | command | invoke | again | publish | read | write | stop | fail | apply

private def rel (l : Label) := Encoding.fix (.func l.ctorIdx) .rel32
private def jump (l : Label) := Encoding.one 0xe9 ++ rel l
private def call (l : Label) := Encoding.one 0xe8 ++ rel l
private def branch (cc : UInt8) (l : Label) := Encoding.two 0x0f (0x80 + cc) ++ rel l
private def failIf (cc : UInt8) := branch cc .fail
private def readAt (off n : Nat) := lea rsi (atReg rbp off) ++ imm rdx n.toUInt64 ++ call .read
private def reply := mov rsi rbp ++ imm rdx 16 ++ call .write

/-- Linux read/write may complete short or be interrupted. -/
private def transfer (write : Bool) : List Encoding :=
  let op := if write then 1 else 0
  let loop := if write then Label.write else Label.read
  [imm rdi op, imm rax op, syscall, cmpI rax (-4), branch 4 loop,
   testR rax rax, failIf 14, addR rsi rax, subR rdx rax, branch 5 loop, encRet]

private def viewHeader (off addr : Nat) : List Encoding :=
  [imm rax addr.toUInt64, store rbp rax off, imm rcx (arenaSize - 1).toUInt64,
   store rbp rcx (off+8 : Nat), imm rcx arenaSize.toUInt64, store rbp rcx (off+16 : Nat)]

-- Two disjoint ranges share the native miss protocol. Ordinary calls
-- target the growing ABI prefix. A PAP selects a checked unary adapter
-- for its own target, even if that target was unknown at the first apply.
private def adapterBase : Nat := 8192
private def applySlot := Runtime.runtimeFuncs.size
private def releaseSlot := applySlot + 1
private def userBase := releaseSlot + 1

-- Drop all heap pages between independent decisions. Only the RX code,
-- jump table and protocol cursor survive. Restore both allocator words.
private def resetHeap : List Encoding :=
  [imm rax 28, imm rdi limit.toUInt64, imm rsi (2*arenaSize).toUInt64, imm rdx 4,
   syscall, testR rax rax, failIf 5, imm rax limit.toUInt64, imm rcx 128, store rax rcx 0,
   imm rcx arenaSize.toUInt64, store rax rcx 8]

/-- Requests and responses are little-endian word pairs (index, pc) and
(index, length), followed by the linked bytes. -2 denotes invocation /
completion. Nonnegative commands preload a slot for the eager baseline.
All GPRs that the miss handler uses are saved. No SIMD register or
stack argument is touched. The final jump reuses the original return PC. -/
private def blocks (n entry : Nat) (growing : Bool) : List (Label × List Encoding) :=
  let saved := [rbp,rcx,rdx,rsi,rdi,r8,r9,r10,r11,r12,r13,r14]
  let slot := indexed rbp r12 4096 3
  [(.boot,[jump .init]),
   (.miss, (if growing then [cmpI rax applySlot, branch 4 .apply] else []) ++ saved.map encPush ++
     [imm rbp stateBase.toUInt64, mov r12 rax, store rbp r12 0, load rax rbp 16,
      store rbp rax 8, reply, call .publish, loadAt rax slot] ++
      saved.reverse.map encPop ++ [Encoding.two 0xff 0xe0]),
   (.init,[
      imm rbp stateBase.toUInt64, imm rax 9, mov rdi rbp,
      imm rsi (limit + 2*arenaSize - stateBase).toUInt64, imm rdx 3,
      imm r10 0x4022, imm r8 (-1), imm r9 0, syscall, cmpR rax rbp, failIf 5,
      imm rax missPC.toUInt64, imm rdi slotsBase.toUInt64, imm rcx n.toUInt64,
      Encoding.three 0xf3 0x48 0xab, -- rep stosq
      imm rax firstText.toUInt64, store rbp rax 16] ++
      viewHeader 128 limit ++ viewHeader 160 (limit + arenaSize) ++
      [imm rax limit.toUInt64, imm rcx 128, store rax rcx 0,
       imm rcx arenaSize.toUInt64, store rax rcx 8]),
   (.command, [readAt 24 8, load r12 rbp 24, cmpI r12 (-1), branch 4 .stop,
      cmpI r12 (-2), branch 4 .invoke, call .publish, jump .command]),
   (.invoke, [readAt 32 48, load rbx rbp 32, testR rbx rbx, failIf 4]),
   (.again, (if growing then resetHeap else []) ++ [lea rdi (atReg rbp 128), load rsi rbp 40, load rdx rbp 48, load rcx rbp 56,
      load r8 rbp 64, load r9 rbp 72, (if growing then load rax rbp 40 else imm rax (stubPC entry).toUInt64), callReg rax,
      decR rbx, branch 5 .again, store rbp rax 8, imm rax (-2), store rbp rax 0,
      reply, jump .command]),
   (.publish, [cmpI r12 n, failIf 3, loadAt rax slot, cmpI rax missPC, failIf 5,
      readAt 80 16, load rax rbp 80, cmpR rax r12, failIf 5,
      load r13 rbp 16, load r14 rbp 88, testR r14 r14, failIf 4,
      imm rax limit.toUInt64, subR rax r13, cmpR r14 rax, failIf 7,
      mov rsi r13, mov rdx r14, call .read,
      imm rax 10, mov rdi r13, mov rsi r14, imm rdx 5, syscall, testR rax rax, failIf 5,
      storeAt r13 slot, addR r14 r13, addI r14 4095, encGrp1Imm true 4 r14 (-4096),
      store rbp r14 16, encRet]),
   (.read,transfer false), (.write,transfer true),
   (.stop,[imm rdi 0,imm rax 60,syscall,encUd2]),
   (.fail,[imm rdi 1,imm rax 60,syscall,encUd2]),
   (.apply, if !growing then [] else
     -- Keep the closure and argument in RSI and RDX. As in stub, the
     -- indirect jump leaves the requested slot number in EAX on a miss.
     [cmpI rsi 128, failIf 2, cmpI rsi (arenaSize - 16), failIf 7,
      mov rax rsi, encGrp1Imm true 4 rax 7, failIf 5, load rax rsi (limit + 8),
      encShiftImm true 5 rax 1, encGrp1Imm true 4 rax 65535,
      cmpI rax adapterBase, failIf 3, addI rax adapterBase,
      Encoding.three 0xff 0x24 0xc5 ++ disp32Bytes slotsBase])]

private def workerImage (n entry : Nat) (growing : Bool) : Option ByteArray := do
  guard (n ≤ 65535 && entry < n)
  let mut offsets := #[]
  let mut text := CodeBuf.empty codeOff
  for (l,insns) in blocks n entry growing do
    guard (l.ctorIdx == offsets.size)
    offsets := offsets.push text.size
    for ins in insns do text := ins.write text
  let code ← text.resolve offsets #[]
  guard (offsets[Label.miss.ctorIdx]? == some (missPC - base - startOff) &&
    startOff + code.size ≤ codeOff)
  let size := codeOff + 12 * n
  let mut b := (CodeBuf.empty size).put ⟨(exeHeader size).toArray⟩
  guard (b.size == startOff)
  b := (b.put code.bytes).padTo codeOff
  for i in [:n] do b := stub i b
  guard (b.size == size && checkStandaloneElf64Exe b.bytes)
  return b.bytes

def worker (n entry : Nat) : Option ByteArray := workerImage n entry false

private def packet (a b : UInt64) := ((CodeBuf.empty 16).pushU64LE a).pushU64LE b

private def receive (h : IO.FS.Handle) : IO (UInt64 × UInt64) := do
  let mut b := ByteArray.empty
  for _ in [:16] do
    let piece ← h.read (16 - b.size).toUSize
    if piece.isEmpty then throw (IO.userError "lazy JIT worker exited during invocation")
    b := b ++ piece
    if b.size == 16 then return (Slab.baReadU64LE b 0,Slab.baReadU64LE b 8)
  throw (IO.userError "malformed JIT response")

private structure SavedStencil where
  abi : SinterModule
  fn : SinterFunc
  code : Option Program.Stencil
  valid : code = Program.stencil abi (Core.prepareNative fn)

-- No body, ABI or relocation is accepted on the strength of a digest.
private def sameABI (a b : SinterModule) : Bool :=
  a.entryFunc == b.entryFunc && a.rodata == b.rodata && a.funcs.size == b.funcs.size &&
    (List.range a.funcs.size).all fun i => Opt.Dce.exactFuncEq a.funcs[i]! b.funcs[i]!

private theorem sameABI_eq {a b : SinterModule} (h : sameABI a b) : a = b := by
  simp only [sameABI, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨entry,data⟩,size⟩,rows⟩ := h
  have funcs : a.funcs = b.funcs := by
    apply Array.ext size
    intro i ha hb
    have eq := Opt.Dce.exactFuncEq_eq (List.all_eq_true.mp rows i (List.mem_range.mpr ha))
    simpa [getElem!_pos,ha,hb] using eq
  cases a; cases b
  simp_all

private abbrev Stencils := Std.Mutex (Std.HashMap UInt64 SavedStencil)
private initialize resident : IO.Ref (Option Stencils) ← IO.mkRef none

/-- Enable once before the first client thread starts in the decision daemon. -/
def enableSharing : IO Unit := do
  resident.set (some (← Std.Mutex.new {}))

private def compileCached (cache : Stencils) (p : Program) (i : Nat) :
    IO {e : Entry p // e.index = i} := do
  let fn := p.body i
  let key := mixHash (hash fn.opsSlab) (hash (fn.name,p.size))
  cache.atomically do
    if let some row := (← get)[key]? then
      if hf : Opt.Dce.exactFuncEq fn row.fn then
        if ha : sameABI p.abi row.abi then
          if (← IO.getEnv "LEAN_SINTER_TRACE").isSome then IO.eprintln "sinter: daemon stencil hit"
          return ⟨⟨i,fn,row.code,rfl,by
            unfold Program.emit
            rw [Opt.Dce.exactFuncEq_eq hf,sameABI_eq ha]; exact row.valid⟩, rfl⟩
    let code := p.emit fn
    modify fun st =>
      let st := if st.size >= 2048 then {} else st
      st.insert key ⟨p.abi,fn,code,rfl⟩
    return ⟨⟨i,fn,code,rfl,rfl⟩,rfl⟩

private def publishEntry (t : JitTable p) (i pc : Nat) (d : Destinations p)
    (e : Entry p) : Option (Publication p) := do
  finishPublication (← t.install i e) i pc d

private theorem publishEntry_eq {t : JitTable p} {i pc : Nat} {d : Destinations p}
    {e : Entry p} (h : e.index = i) : publishEntry t i pc d e = publish t i pc d := by
  have eq := e.canonical
  rw [h] at eq
  rw [eq]
  by_cases hi : i < p.size
  · cases hs : t.slots[i]?.join <;>
      simp [publishEntry,publish,JitTable.install,JitTable.resolve,compile,hi,hs,guard] <;> rfl
  · simp [publishEntry,publish,JitTable.install,compile,hi,guard]; rfl

private def publishNative (t : JitTable p) (i pc : Nat) (d : Destinations p) :
    IO {r // r = publish t i pc d} := do
  let some cache ← resident.get | return ⟨publish t i pc d,rfl⟩
  if i >= p.size then return ⟨publish t i pc d,rfl⟩
  let e ← compileCached cache p i
  return ⟨publishEntry t i pc d e.val,publishEntry_eq e.property⟩

private structure Cursor (p : Program) where
  table : JitTable p
  nextPC : Nat := firstText

/-- Single-threaded session. Only the parent compiles. The child suspends
in the active stack frame while the parent replies to a miss. -/
structure Session (p : Program) where
  private input : IO.FS.Handle
  private output : IO.FS.Handle
  private cursor : IO.Ref (Option (Cursor p))
  private dest : Destinations p

def Session.compiled (s : Session p) : IO (List Nat) := do
  let some c ← s.cursor.get | throw (IO.userError "closed lazy JIT session")
  return c.table.compiled

private def Session.load (s : Session p) (i : Nat) (request : Option Nat) : IO Unit := do
  -- Consume the old cursor so that successful updates can reuse both
  -- backing arrays. A protocol error invalidates the suspended session.
  let refused := IO.userError s!"refused lazy JIT publication at slot {i}"
  let some c ← s.cursor.swap none | throw refused
  if request.any (· != c.nextPC) then throw refused
  let some r := (← publishNative c.table i c.nextPC s.dest).val | throw refused
  let bytes := r.bytes
  let next := c.nextPC + (bytes.size + 4095) / 4096 * 4096
  s.cursor.set (some ⟨r.table,next⟩)
  -- Preloading supplies the command index as well as the publication index.
  let b := if request.isSome then CodeBuf.empty 16 else (CodeBuf.empty 24).pushU64LE i.toUInt64
  s.input.write (((b.pushU64LE i.toUInt64).pushU64LE bytes.size.toUInt64).put bytes).bytes
  s.input.flush

/-- The entry uses the Sinter word ABI. Batching executes the entire
entry repeatedly in the child with a single parent round trip. -/
def Session.invoke (s : Session p) (args : List UInt64) (iterations := 1) : IO UInt64 := do
  if (← s.cursor.get).isNone then throw (IO.userError "closed lazy JIT session")
  let some f := p.abi.funcs[p.abi.entryFunc.toNat]? | throw (IO.userError "invalid JIT entry")
  unless args.length == f.arity.toNat && args.length ≤ 5 && 0 < iterations && iterations < 2^64 do
    throw (IO.userError "invalid JIT invocation")
  let mut b := packet (-2) iterations.toUInt64
  for i in [:5] do b := b.pushU64LE (args[i]?.getD 0)
  s.input.write b.bytes
  s.input.flush
  for _ in [:p.size+1] do
    let (id,x) ← receive s.output
    if id == -2 then return x
    s.load id.toNat (some x.toNat)
  throw (IO.userError "too many JIT misses")

/-- For trusted Linux x86-64 word programs. There are no host callbacks,
dynamic libraries, or generated C sources. A child is private to a single
immutable program. On a refused compile, tear down the suspended child. -/
def withSession {α : Type} (p : Program) (preload : Bool) (use : Session p → IO α) : IO α := do
  unless System.Platform.isLinux && System.Platform.target.startsWith "x86_64" do
    throw (IO.userError "native lazy JIT requires Linux x86-64")
  let some elf := worker p.size p.abi.entryFunc.toNat | throw (IO.userError "invalid worker layout")
  IO.FS.withTempDir fun dir => do
    let path := dir / "worker"
    IO.FS.writeBinFile path elf
    let _ ← IO.Process.run {cmd := "chmod",args := #["700",path.toString]}
    let child ← IO.Process.spawn {cmd := path.toString, stdin := .piped, stdout := .piped}
    let (input,child) ← child.takeStdin
    let state ← IO.mkRef (some ({table := .empty p} : Cursor p))
    let result ← try
      let s : Session p := ⟨input,child.stdout,state,destinations p⟩
      if preload then
        for i in [:p.size] do s.load i none
      let x ← use s
      let some _ ← state.swap none | throw (IO.userError "invalidated lazy JIT session")
      input.write ((CodeBuf.empty 8).pushU64LE (-1)).bytes
      input.flush
      pure x
    catch ex =>
      state.set none
      try child.kill catch _ => pure ()
      let _ ← child.wait
      throw ex
    let status ← child.wait
    unless status == 0 do throw (IO.userError s!"lazy JIT worker exited with status {status}")
    return result

/- Growing source tables for closed decisions. No procedure index is recycled
and no published code is patched a second time. A new declaration table
requires a new child. -/
private def releaseFunc : SinterFunc :=
  LowerM.lowerAnfDecl Runtime.runtimeFuncs {
    name := "__sinter_release", params := [(0,.owned)], body := .drop 0 (.ret (.scalar 0)) }

private def runtimeHeaders :=
  let apply := Program.header {
    name := "__sinter_apply_1", params := [(0,.owned),(1,.owned)], body := .ret (.scalar 0)}
  (Runtime.runtimeFuncs.push apply).push releaseFunc

-- Use the ordinary checked unary dispatcher with exactly one target.
-- The marker is used only to select its ordinal in buildApply1Func.
private def adapter (i : Nat) (d : AnfFunDecl) : SinterFunc :=
  let marker := {d with body := .letVal 0 (.mkPap i d.params.length []) (.ret (.var 0))}
  LowerM.buildApply1Func userBase (List.replicate i {marker with body := .ret (.scalar 0)} ++ [marker])

private def lowerSlot (p : KernelProgram) (slot : Nat) :
    Except String (KernelProgram × SinterFunc) := do
  if slot < applySlot then return (p,Runtime.runtimeFuncs[slot]!)
  if slot == releaseSlot then return (p,releaseFunc)
  if slot >= adapterBase then
    let i := slot - adapterBase
    let some d := p.state.outFuncs[i]? | throw "unreserved closure"
    unless 0 < d.params.length && d.params.length ≤ 255 do throw "invalid closure arity"
    return (p,adapter i d)
  unless slot >= userBase do throw "invalid demand slot"
  let i := slot - userBase
  let (_,s) ← ((Frontend.EraseM.forceWorker p.fuel i).run p.state).mapError reprStr
  let some d := s.outFuncs[i]? | throw "unreserved procedure"
  unless userBase + s.outFuncs.size <= adapterBase do throw "decision slot limit"
  let calls := LowerM.CallTable.make s.outFuncs.toList
  -- Never hand a suspended placeholder to an inliner. The empty table
  -- makes simplification local, including beta reduction of known PAPs.
  let localDecl := Specialize.simplifyDecl [] {depth := 0} d.closeSlots
  let ready := freshenDecl localDecl.closeSlots
  unless LowerM.CallABI.ofDecl ready == LowerM.CallABI.ofDecl d do throw "changed call signature"
  let rc := Frontend.UnitLower.rc calls (max p.fuel (Inline.depth ready.body + 1)) ready
  let context : LowerM.LowerContext :=
    ⟨false,[],userBase,p.fuel,some applySlot.toUInt16,i,none,none,some releaseSlot.toUInt16⟩
  let f := (Core.NatLoopUnswitch.lower calls context rc).1
  return ({p with state := s},f)

private def emitSlot (p : KernelProgram) (slot pc : Nat) (f : SinterFunc) :
    Except String ByteArray := do
  let headers := runtimeHeaders ++ p.state.outFuncs.map Program.header
  let abi : SinterModule := {funcs := headers, entryFunc := (p.entry + userBase).toUInt16}
  let some sig := headers[if slot >= adapterBase then applySlot else slot]?
    | throw "invalid procedure"
  unless sig.arity == f.arity && sig.retTy == f.retTy do throw s!"invalid ABI for {f.name}"
  let some code := Program.stencil abi (Core.prepareNative f)
    | throw s!"refused demand stencil for {f.name}"
  let some bytes := checkedLink (destinations (Program.ofModule abi)) pc code
    | throw s!"refused demand replay for {f.name}"
  return bytes

private structure DemandCursor where
  program : KernelProgram
  nextPC : Nat := firstText
  loaded : Std.HashSet Nat := {}

/-- The sole writable handle belongs to this connection. Dropping it on
EOF or an error terminates the reader. The waiter owns no write end. -/
structure DemandSession where
  private input : IO.FS.Handle
  private output : IO.FS.Handle
  private cursor : IO.Ref (Option DemandCursor)
  private status : Task (Except IO.Error UInt32)

def DemandSession.compiledCount (s : DemandSession) : IO Nat := do
  let some c ← s.cursor.get | throw (IO.userError "closed demand session")
  return c.loaded.size

private def demandImage := workerImage (adapterBase * 2) 0 true

def startDemand (p : KernelProgram) : IO DemandSession := do
  unless System.Platform.isLinux && System.Platform.target.startsWith "x86_64" do
    throw (IO.userError "native lazy JIT requires Linux x86-64")
  let some elf := demandImage | throw (IO.userError "invalid demand worker")
  IO.FS.withTempDir fun dir => do
    let path := dir / "worker"
    IO.FS.writeBinFile path elf
    let _ ← IO.Process.run {cmd := "chmod",args := #["700",path.toString]}
    let child ← IO.Process.spawn {cmd := path.toString, stdin := .piped, stdout := .piped}
    let (input,child) ← child.takeStdin
    let state ← IO.mkRef (some ({program := p} : DemandCursor))
    let status ← IO.asTask child.wait .dedicated
    return ⟨input,child.stdout,state,status⟩

/-- A miss consumes the cursor. Resume it only after the checked text is
sent. On failure the suspended child and all its slots are discarded. -/
def DemandSession.invoke (s : DemandSession) (trace := false)
    (root : Option (Frontend.KName × Frontend.KExpr) := none) : IO UInt64 := do
  let some c ← s.cursor.swap none | throw (IO.userError "closed demand session")
  let start ← IO.monoNanosNow
  let mut p := c.program
  if let some (name,body) := root then
    p ← IO.ofExcept (reserveRoot p.state name body p.fuel)
  let entry := userBase + p.entry
  unless userBase + p.size <= adapterBase && entry < userBase + p.size do
    throw (IO.userError "decision slot limit")
  let mut b := (packet (-2) 1).pushU64LE (stubPC entry).toUInt64
  for _ in [:4] do b := b.pushU64LE 0
  s.input.write b.bytes
  s.input.flush
  let mut nextPC := c.nextPC
  let mut loaded := c.loaded
  let mut last := ""
  let verbose := (← IO.getEnv "LEAN_SINTER_TRACE_SLOTS").isSome
  for _ in [:2*adapterBase+1] do
    let (id,x) ← try receive s.output catch ex =>
      let status ← IO.ofExcept ((← IO.wait s.status).mapError toString)
      throw (IO.userError s!"{ex} after {last}, child status {status}")
    if id == -2 then
      unless x == 1 || x == 3 do throw (IO.userError "invalid decision result")
      if trace then
        IO.eprintln s!"sinter: demand compiled={loaded.size - c.loaded.size} resident={loaded.size} slots={p.size} elapsed_us={((← IO.monoNanosNow)-start)/1000}"
      s.cursor.set (some ⟨p,nextPC,loaded⟩)
      return x
    let i := id.toNat
    unless x.toNat == nextPC && i < 2*adapterBase && !loaded.contains i do
      throw (IO.userError "invalid demand miss")
    let before ← IO.monoNanosNow
    let (next,f) ← IO.ofExcept (lowerSlot p i)
    let lowered ← IO.monoNanosNow
    let bytes ← IO.ofExcept (emitSlot next i nextPC f)
    if verbose then
      IO.eprintln s!"sinter: slot={i} {f.name} ops={f.numOps} lower_us={(lowered-before)/1000} emit_us={((← IO.monoNanosNow)-lowered)/1000}"
    last := f.name
    s.input.write ((packet id bytes.size.toUInt64).put bytes).bytes
    s.input.flush
    p := next
    nextPC := nextPC + (bytes.size + 4095) / 4096 * 4096
    loaded := loaded.insert i
  throw (IO.userError "too many demand misses")

end Native
end Sinter.Jit.LazyStubJit
