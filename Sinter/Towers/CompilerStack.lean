/- SPDX-License-Identifier: AGPL-3.0-only -/
import Trjitt.SkewSpan
import Sinter.Perceus.Anf
import Sinter.Runtime.Allocator
import Sinter.Cert.NativeIsaSim
import Sinter.Vat.CompiledVatKernel
import Sinter.Vat.Teleport

/-!
# A reactive Sinter stack via François-René Rideau's *Towers*

We give trace semantics to a frame driver. A dispatch consumes a pair of
unboxed words and publishes a result and a draw command. Between dispatches
the runtime may stop at any drain or loop instruction. The driver is open
to further requests even after an arbitrarily long finite run.

The unit of native execution is a certified call. The dispatcher around
it uses SSA slots and physical observation maps. The proof boundary is
explicit below. In particular the machine theorems for the scalar body
do not assert machine simulation for the whole vat kernel.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

namespace Sinter.Towers
open Trjitt.SkewSpan Sinter.Ir Sinter.Vat Sinter.Perceus Sinter.Runtime
open Sinter.Cert Sinter.Cert.Scalar Sinter.Vat.Compiled

/-- Ordered, numbered frame I/O. Input is chosen at dispatch, never by observation. -/
structure Frame where
  serial : Nat
  x : UInt64
  mask : UInt64
  word : UInt64
  y0 : UInt64
  deriving DecidableEq, Repr

/-- Each position denotes a specific configuration. The last field proves
that counting down one unit is an actual silent transition. -/
structure Stage where
  Config : Type
  width : Nat
  state : Nat → Nat → Config
  silent : Config → Config → Prop
  dispatch : Config → Frame → Config → Prop
  advance : ∀ n d, d < width → silent (state n (d+1)) (state n d)

namespace Stage
variable (D : Stage)

structure Pos where
  n : Nat
  left : Nat
  bound : left ≤ D.width

def cut (n : Nat) : D.Pos := ⟨n, 0, Nat.zero_le _⟩
def busy (n : Nat) : D.Pos := ⟨n, D.width, Nat.le_refl _⟩
def config (p : D.Pos) := D.state p.n p.left

def Emits (n : Nat) (e : Frame) : Prop :=
  e.serial = n ∧ D.dispatch (D.state n 0) e (D.state (n+1) D.width)

inductive Path : Nat → Nat → List Frame → Prop
  | nil (n) : Path n n []
  | cons {n m e es} : D.Emits n e → Path (n+1) m es → Path n m (e :: es)

variable {D}
theorem Path.append {n m k xs ys} (a : D.Path n m xs) (b : D.Path m k ys) :
    D.Path n k (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons e _ ih => exact .cons e (ih b)

theorem Path.count {n m xs} (a : D.Path n m xs) : n + xs.length = m := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons]; omega

theorem Path.map {A : Stage} (h : ∀ n e, D.Emits n e → A.Emits n e)
    {n m xs} (a : D.Path n m xs) : A.Path n m xs := by
  induction a with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (h _ _ e) ih

#trjitt_verify_axioms Path.append
#trjitt_verify_axioms Path.count
#trjitt_verify_axioms Path.map

/-- A trace can only spend outstanding silent work on a frame already
published. Each new event first finishes the previous frame, then opens
a fresh budget. Proofs carry no choice of extra input. -/
abbrev Run (p q : D.Pos) :=
  { xs : List Frame // D.Path p.n q.n xs ∧ (p.n = q.n → q.left ≤ p.left) }

def join {p q r : D.Pos} (f : Run p q) (g : Run q r) : Run p r :=
  ⟨f.val ++ g.val, f.property.1.append g.property.1, by
    have left := f.property.1.count
    have right := g.property.1.count
    intro he
    exact Nat.le_trans (g.property.2 (by omega)) (f.property.2 (by omega))⟩

variable (D)
abbrev comp : Comp where
  State := D.Pos
  Run := Run
  stay x := ⟨[], .nil _, fun _ => Nat.le_refl _⟩
  seq := join
  stay_seq _ := rfl
  seq_stay _ := Subtype.ext (List.append_nil _)
  assoc _ _ _ := Subtype.ext (List.append_assoc _ _ _)

def io : Effect D.comp (List Frame) :=
  ⟨[], (· ++ ·), fun _ => rfl, List.append_nil, fun f => f.val, fun _ _ => rfl⟩

def clock (p : D.Pos) := p.n * (D.width+1) + (D.width - p.left)
def cost {x y : D.Pos} (_ : D.comp.Run x y) := D.clock y - D.clock x
def quiet : Test D.comp := fun f => f.val = []
def within : Test D.comp := fun f => D.quiet f ∧ D.cost f ≤ D.width

def flush (p : D.Pos) : D.comp.Run p (D.cut p.n) :=
  ⟨[], .nil _, fun _ => Nat.zero_le _⟩

theorem flush_cost (p : D.Pos) : D.cost (D.flush p) = p.left := by
  have := p.bound
  simp only [cost, clock, cut]
  omega

theorem flush_ok (p : D.Pos) : D.within (D.flush p) :=
  ⟨rfl, by rw [flush_cost]; exact p.bound⟩

/-- The counting bound also supplies an execution of every intervening
silent step, including for interruptions part way through a drain. -/
inductive SilentSteps : Nat → D.Config → D.Config → Prop
  | done (s) : SilentSteps 0 s s
  | more {n x y z} : D.silent x y → SilentSteps n y z → SilentSteps (n+1) x z

theorem flush_steps (p : D.Pos) :
    D.SilentSteps (D.cost (D.flush p)) (D.config p) (D.config (D.cut p.n)) := by
  rw [flush_cost]
  obtain ⟨n,d,h⟩ := p
  change D.SilentSteps d (D.state n d) (D.state n 0)
  induction d with
  | zero => exact .done _
  | succ d ih => exact .more (D.advance n d h) (ih (by omega))

/-- Progress is measured in entire published frames. -/
def frames (k : Nat) : Skew.Progress D.comp where
  is f := k ≤ f.val.length
  before f g hg := by
    change k ≤ (f.val ++ g.val).length
    rw [List.length_append]
    omega

theorem cost_forces_frames (k : Nat) {x y} (f : D.comp.Run x y)
    (h : k * (D.width+1) ≤ D.cost f) : (D.frames k).is f := by
  change k ≤ f.val.length
  apply Classical.byContradiction
  intro bad
  have small := Nat.mul_le_mul_right (D.width+1) (show f.val.length+1 ≤ k by omega)
  have eq := f.property.1.count
  unfold cost clock at h
  rw [← eq, Nat.add_mul] at h
  rw [Nat.add_mul, Nat.one_mul] at small
  omega

theorem clock_mono {x y} (f : D.comp.Run x y) : D.clock x ≤ D.clock y := by
  have h := f.property.1.count
  unfold clock
  by_cases e : x.n = y.n
  · have := f.property.2 e
    rw [e]
    omega
  · have lt := Nat.mul_le_mul_right (D.width+1) (show x.n+1 ≤ y.n by omega)
    rw [Nat.add_mul, Nat.one_mul] at lt
    omega

theorem cost_seq {x y z} (f : D.comp.Run x y) (g : D.comp.Run y z) :
    D.cost (D.comp.seq f g) = D.cost f + D.cost g := by
  have left := D.clock_mono f
  have right := D.clock_mono g
  unfold cost
  omega

def work (budget : Nat) : Skew.Progress D.comp where
  is f := budget ≤ D.cost f
  before f g hg := by
    rw [cost_seq]
    exact Nat.le_trans hg (Nat.le_add_left _ _)

#trjitt_verify_axioms clock_mono
#trjitt_verify_axioms cost_seq
#trjitt_verify_axioms flush_cost
#trjitt_verify_axioms flush_ok
#trjitt_verify_axioms flush_steps
#trjitt_verify_axioms cost_forces_frames

end Stage

/-- The two stages must accept exactly the same I/O on each dispatch.
The upper reading may still owe a whole drain at a concrete cut. -/
structure Pass (A C : Stage) where
  same : ∀ n e, C.Emits n e ↔ A.Emits n e
  lag : Nat
  bound : lag ≤ A.width

namespace Pass
open Stage
variable {A C : Stage} (P : Pass A C)

def view (n : Nat) : A.Pos :=
  ⟨n, if P.lag = 0 then 0 else if n = 0 then 0 else P.lag, by
    repeat' first | exact Nat.zero_le _ | exact P.bound | split⟩

def project {p q : C.Pos} (f : C.comp.Run p q) : A.comp.Run (P.view p.n) (P.view q.n) :=
  ⟨f.val, f.property.1.map (fun n e => (P.same n e).mp), fun eq => by
    change p.n = q.n at eq
    rw [eq]
    exact Nat.le_refl _⟩

def span : Skew A.comp C.comp where
  B := C.comp
  up := ⟨fun p => P.view p.n, P.project, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := Nat
  ObservePt := Nat
  realizeAt := C.cut
  observeAt := C.cut

def split : P.span.SplitInterprets where
  lift _ _ f := ⟨f, rfl⟩
  agrees _ _ e := congrArg P.project e

theorem observes : P.span.Observes C.within :=
  fun _ z f => ⟨z.n, C.comp.seq f (C.flush z), C.flush z, C.flush_ok z, rfl⟩

theorem observesWithin : P.span.ObservesWithin C.quiet C.cost :=
  ⟨C.width, P.observes⟩

def realizeRun {n m : Nat} {es} (h : A.Path n m es) : C.comp.Run (C.cut n) (C.cut m) :=
  ⟨es, h.map (fun i e => (P.same i e).mpr), fun _ => Nat.le_refl _⟩

/-- At an exact upper cut, realization only finishes pending silent work. -/
theorem realizes_cut (h : P.lag = 0) : P.span.Realizes A.within := by
  intro o z f
  let k : A.comp.Run z (P.view z.n) := ⟨[], .nil _, fun _ => by
    simp [view, h]⟩
  refine ⟨z.n, P.realizeRun f.property.1, k, ⟨rfl, ?_⟩, Subtype.ext (List.append_nil _).symm⟩
  simp only [span, cut, cost, clock, view, h, ite_self, ↓reduceIte]
  omega

/-- If the abstract request has passed the designated phase, take the
next *specified* dispatch. Its effect stays in the middle cospan. This
policy is only used inside the stack, never for an OSR transfer. -/
def request (A : Stage) : Test A.comp := fun f =>
  f.val.length ≤ 1 ∧ A.cost f ≤ A.width + 1

theorem realizes (next : ∀ n, ∃ e, A.Emits n e) : P.span.Realizes (request A) := by
  intro o z f
  by_cases h : (P.view z.n).left ≤ z.left
  · let k : A.comp.Run z (P.view z.n) := ⟨[], .nil _, fun _ => h⟩
    refine ⟨z.n, P.realizeRun f.property.1, k, ⟨Nat.zero_le _, ?_⟩, Subtype.ext (List.append_nil _).symm⟩
    simp only [span, cut, cost, clock, view]
    omega
  · obtain ⟨e, he⟩ := next z.n
    let k : A.comp.Run z (P.view (z.n+1)) :=
      ⟨[e], .cons he (.nil _), fun eq => by change z.n = z.n+1 at eq; omega⟩
    refine ⟨z.n+1, P.realizeRun (f.property.1.append k.property.1), k, ⟨Nat.le_refl _, ?_⟩, rfl⟩
    have hl : z.left < P.lag := by
      simp only [view] at h
      split at h
      · omega
      · split at h <;> omega
    simp only [span, cut, cost, clock, view, Nat.add_mul, Nat.one_mul, Nat.succ_ne_zero, ↓reduceIte, show P.lag ≠ 0 by omega]
    omega

theorem live (k : Nat) : P.span.BoundedLive (A.frames k) (C.frames k) := by
  intro r z f hf
  exact ⟨z, f, C.comp.stay z, (C.comp.seq_stay f).symm, hf⟩

#trjitt_verify_axioms split
#trjitt_verify_axioms observes
#trjitt_verify_axioms observesWithin
#trjitt_verify_axioms realizes_cut
#trjitt_verify_axioms realizes
#trjitt_verify_axioms live
end Pass

/-! ## The reactive driver and its four implementations -/

/-- A loop-carried word and a linear token. After publication there are
exactly two driver slots to the next ObservePt, even across the backedge. -/
def driverFn := SinterFunc.ofSlots "frame" 1 .i64
  #[.i64, .tok, .i64] #[⟨0,3,0,1,1⟩]
  #[.observePt 100 1, .aluImm .add64 2 0 1, .br 0 1 1 1] #[0,2]

def driver : SinterModule := { funcs := #[driverFn], entryFunc := 0 }
def maxSlackOps := 3

theorem driver_checked :
    checkModuleWf driver = true ∧ checkObserveBounded driverFn maxSlackOps = true := by
  constructor <;> rfl

/-- #tooth Removing the backedge cut or shortening the block budget fails. -/
theorem tooth_missing_cut :
    checkObserveBounded sampleUnobservedLoopFunc maxSlackOps = false ∧
    checkObserveBounded driverFn 2 = false := by constructor <;> rfl

/-- #tooth The checker bounds blocks. The sample program has two
successive blocks on a path to the loop header. Six slots pass the
static test but do not suffice from just past its observation. -/
theorem tooth_block_bound :
    checkObserveBounded sampleLoopFunc 6 = true ∧
    rollForwardToObserve 6 sampleTailLoopModule (afterObserve SampleHopOne.obs 7) = none ∧
    (rollForwardToObserve 8 sampleTailLoopModule (afterObserve SampleHopOne.obs 7)).map
      Prod.fst = some 8 := by
  exact ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms tooth_block_bound

def seed : Nat → UInt64 × List ObserveSnap
  | 0 => (0, [])
  | n+1 =>
    let w := (seed n).1 + 1
    (w, (seed n).2 ++ [⟨100,0,0,0,#[w,0,w]⟩])

def loopState (n d : Nat) : ExecState :=
  let w := (seed n).1
  let t := w + 1
  let (pc, regs) : UInt32 × Array UInt64 := match d with
    | 0 => (0, #[t,0,t])
    | 1 => (2, #[w,0,t])
    | _ => (1, #[w,0,w])
  { funcId := 0, blkId := 0, pc := pc, regs := regs, regsHi := #[0,0,0]
    frames := [], arenas := #[sampleArena0], snaps := (seed n).2 }

-- As in NativeIsaSim, let the kernel reduce the packed slot decoder.
-- The entire proof term is Eq.refl on the right hand side.
local elab "slot_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return []

theorem driver_step (n d : Nat) (h : d < 2) :
    stepState driver (loopState n (d+1)) = some (.next (loopState n d)) := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl <;> slot_rfl

theorem driver_cut (n : Nat) :
    currentObservePt? driver (loopState n 0) = some 100 ∧
    stepState driver (loopState n 0) = some (.next (loopState (n+1) 2)) ∧
    afterObserve (loopState n 0) 100 = loopState (n+1) 2 := by
  refine ⟨?_,?_,rfl⟩
  slot_rfl
  slot_rfl

theorem driver_roll (n d : Nat) (h : d ≤ 2) :
    rollForwardToObserve maxSlackOps driver (loopState n d) =
      some (d, 100, loopState n 0) := by
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl <;> slot_rfl

#trjitt_verify_axioms driver_checked
#trjitt_verify_axioms tooth_missing_cut
#trjitt_verify_axioms driver_step
#trjitt_verify_axioms driver_cut
#trjitt_verify_axioms driver_roll

/-- Erasing the calls to the environment leaves a single, uninterrupted
small-step driver run. Each iteration consumes the marker exactly once. -/
def nextSlot (s : ExecState) : Option ExecState :=
  match stepState driver s with
  | some (.next t) => some t
  | _ => none

theorem driver_iterations (n k : Nat) :
    iter nextSlot (3*k) (loopState n 0) = some (loopState (n+k) 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, iter_add, ih]
    let m := n+k
    have e₀ : nextSlot (loopState m 0) = some (loopState (m+1) 2) := by
      unfold nextSlot
      rw [(driver_cut _).2.1]
    have e₁ : nextSlot (loopState (m+1) 2) = some (loopState (m+1) 1) := by
      unfold nextSlot
      rw [driver_step _ 1 (by decide)]
    have e₂ : nextSlot (loopState (m+1) 1) = some (loopState (m+1) 0) := by
      unfold nextSlot
      rw [driver_step _ 0 (by decide)]
    change iter nextSlot 3 (loopState m 0) = some (loopState (m+1) 0)
    simp only [iter, e₀, e₁, e₂, Option.bind]

#trjitt_verify_axioms driver_iterations

/-- The renderer is an external service. A call executes the actual
CompiledVatKernel tape writer on a fresh frame buffer. -/
def views : Views :=
  { ctl := sampleArena0, gen := sampleArena0, flags := sampleArena0
    mem := sampleArena0, anc := sampleArena0, tape := sampleArena0 }

/-- At the end of a paint pass the host can interrupt in the
compiled next-row block. Exercise the real branch and parameter
shuffle back to observation 101 with a live draw tape. -/
def rowTail (tape : ArenaView) : ExecState :=
  { funcId := 3, blkId := 9, pc := tickFunc.blocks[9]!.startOp
    regs := Array.replicate tickFunc.numRegs.toNat 0, frames := []
    arenas := { views with tape }.table, snaps := [] }

def paintCut (tape : ArenaView) : Option (Nat × UInt32 × UInt16) :=
  (rollForwardToObserve 64 (moduleWith tickFunc 3) (rowTail tape)).map
    fun (k, obs, s) => (k, obs, s.blkId)

set_option maxRecDepth 131072 in
theorem paint_backedge (tape : ArenaView) :
    checkObserveBounded tickFunc 64 = true ∧ paintCut tape = some (1,101,4) := by
  refine ⟨((Bool.and_eq_true _ _).mp vatModule_wf).2, ?_⟩
  slot_rfl

#trjitt_verify_axioms paint_backedge

def Draw (e : Frame) : Prop :=
  evalModule 4 (moduleWith tickFunc 2) [0,e.word.toUInt32.toUInt64,24] views.table =
    some (.returned e.y0 {views with tape := views.tape.writeMasked .w32 0 8 e.y0}.table []) ∧
  paintCut (views.tape.writeMasked .w32 0 8 e.y0) = some (1,101,4)

def frame (n : Nat) (x mask : UInt64) : Frame :=
  let v := result x mask
  ⟨n, x, mask, v, (max v.toUInt32 24).toUInt64⟩

theorem frame_draw (n : Nat) (x mask : UInt64) : Draw (frame n x mask) :=
  ⟨(compiled_chrome_clamp_non_occludable tickFunc views 0 (result x mask).toUInt32 24).1,
    (paint_backedge _).2⟩

def body (x y : UInt64) : AnfExp :=
  .letVal 0 (.prim .add (.scalar x) (.scalar 27))
    (.letVal 1 (.prim .bitAnd (.var 0) (.scalar y))
      (.letVal 2 (.prim .sub64 (.var 1) (.scalar 5)) (.ret (.var 2))))

def constructors (k : AnfExp) : AnfExp :=
  .letVal 3 (.ctorBox 1 [.scalar 0,.scalar 0])
    (.letVal 4 (.ctorBox 2 [.var 3,.scalar 0])
      (.letVal 5 (.ctorBox 3 [.var 4,.scalar 0]) k))

def source (x y : UInt64) := constructors (.drop 5 (body x y))

def pureStage : Stage where
  Config := PureEnv
  width := 0
  state _ _ := []
  silent := Eq
  dispatch env e _ :=
    evalPureExp 16 [] env [] (source e.x e.mask) = some (.scalar e.word) ∧ Draw e
  advance _ _ _ := rfl

/-- A short-lived three-node constructor chain per dispatch. Queue the
root immediately, then pop one shell per silent step. -/
def liveHeap : RcHeap :=
  { cells := #[.live 1 (.ctor 1 [.scalar 0,.scalar 0]),
               .live 1 (.ctor 2 [.ptr 0,.scalar 0]),
               .live 1 (.ctor 3 [.ptr 1,.scalar 0])]
    freshAllocs := 3 }

def addr (i : Nat) := 128 + 24*i

/-- The three two-field cells have a header and two words each. Only
pointer children generate further work. -/
def ownedChain : SlabModel :=
  { bumpPtr := addr liveHeap.cells.size
    blocks := liveHeap.cells.toList.zipIdx.reverse.filterMap fun (c,i) =>
      match c with
      | .live rc (.ctor tag fields) =>
        some ⟨addr i,fields.length,.live rc tag
          (fields.filterMap fun | .ptr j => some (addr j) | _ => none)⟩
      | _ => none }

def allocateChain := evalRcExp 16 [] {} {} [] (constructors (.ret (.var 5)))

theorem allocate_chain :
    allocateChain = .ok (.ptr 2,liveHeap) ∧ dropLazySpec ownedChain (addr 2) = sampleChainSlab :=
  ⟨rfl,rfl⟩

def slab (d : Nat) := (drainDropsSpec (3-d) (dropLazySpec ownedChain (addr 2))).2

theorem drain_step (d : Nat) (h : d < 3) :
    drainDropsStepSpec (slab (d+1)) = some (slab d) := by
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

/-- #tooth Two pops leave the leaf queued. The third reclaims it. -/
theorem tooth_short_drain :
    (slab 3).worklist = [176] ∧ (slab 1).worklist = [128] ∧
    (slab 0).worklist = [] ∧ (slab 0).freeEntries.length = 3 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem eager_vs_lazy (x y : UInt64) :
    evalRcExp 16 [] {} {} [] (source x y) =
      .ok (.scalar (result x y), { cells := #[.free,.free,.free], freshAllocs := 3, freeCount := 3 }) ∧
    (slab 3).freeEntries = [] ∧ (slab 0).freeEntries.length = 3 := by
  exact ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms allocate_chain
#trjitt_verify_axioms eager_vs_lazy

def rcStage : Stage where
  Config := SlabModel
  width := 3
  state _ d := slab d
  silent s t := drainDropsStepSpec s = some t
  dispatch s e t :=
    s.worklist = [] ∧ allocateChain = .ok (.ptr 2,liveHeap) ∧ t = dropLazySpec ownedChain (addr 2) ∧
    evalRcExp 8 [] liveHeap {} [] (body e.x e.mask) = .ok (.scalar e.word, liveHeap) ∧ Draw e
  advance _ := drain_step

def ssaBody (e : Frame) : Prop :=
  evalModule 8 aluModule [e.x,e.mask] #[] = some (.returned e.word #[] [])

def ssaStage : Stage where
  Config := ExecState
  width := 2
  state := loopState
  silent s t := stepState driver s = some (.next t)
  dispatch s e t :=
    checkObserveBounded driverFn maxSlackOps = true ∧
    stepState driver s = some (.next t) ∧ ssaBody e ∧ Draw e
  advance := driver_step

inductive ISA where
  | x64 (oracle : ZellicX86.Oracle)
  | arm

/-- Each call includes the ABI shuffle, all body slots and return.
The certificates refer to the very images executed. -/
def machineBody (a : ISA) (e : Frame) : Prop :=
  match a with
  | .x64 o =>
    (∃ w, Sinter.Backend.X64.emitModuleX64 aluModule = some (xCode,w) ∧
      checkNativeModuleX64 aluModule xCode w = true ∧ w.funcs[0]!.alloc = xPlan) ∧
    ∃ s, runX64Steps baseProfile o 13 (x64Entry xCode e.x e.mask) 0 = some (s,2) ∧
      s.cpu.gpr.rax = e.word.toBitVec ∧ s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000
  | .arm =>
    (∃ w, Sinter.Backend.Arm64.emitModuleArm64 aluModule = some (aCode,w) ∧
      checkNativeModuleArm64 aluModule aCode w = true ∧ w.funcs[0]!.alloc = aPlan) ∧
    let s := runArm64Steps 24 (armEntry aCode e.x e.mask)
    read_err s = .None ∧ read_gpr 64 0 s = e.word.toBitVec ∧
      read_pc s = 0x100 ∧ read_gpr 64 31 s = 0x12000

theorem machine_iff (a : ISA) (e : Frame) : machineBody a e ↔ ssaBody e := by
  constructor
  · intro run
    have eq : (result e.x e.mask).toBitVec = e.word.toBitVec := by
      cases a with
      | x64 o =>
        obtain ⟨_,s,hs,hr,_⟩ := run
        obtain ⟨t,ht,hv,_⟩ := x64_ret o e.x e.mask
        cases Option.some.inj (ht.symm.trans hs)
        exact hv.symm.trans hr
      | arm => exact (arm64_ret e.x e.mask).2.1.symm.trans run.2.2.1
    unfold ssaBody
    rw [eval_alu, UInt64.eq_of_toBitVec_eq eq]
  · intro h
    cases a with
    | x64 o => exact ⟨x_emitted, native_x64_straightline_alu_simulates o _ _ _ h⟩
    | arm => exact ⟨arm_emitted, native_arm64_straightline_alu_simulates _ _ _ h⟩

/-- Live physical values at each emitted body slot, in addition to
the ABI result. The step counts come from the certified boundary table. -/
def slotValues (a : ISA) (e : Frame) : Prop :=
  ∀ p ∈ points, ∃ st, ssaState e.x e.mask p.slot = some st ∧
    match a with
    | .x64 o => ∃ s t, xs o e.x e.mask p.xSteps = some (s,t) ∧
        SimulatesRegsX64 xPlan st.regs s.cpu p.live
    | .arm => read_err (ars e.x e.mask p.aSteps) = .None ∧
        SimulatesRegsArm64 aPlan st.regs (ars e.x e.mask p.aSteps) p.live

theorem native_slots (a : ISA) (e : Frame) : slotValues a e := by
  intro p hp
  cases a with
  | x64 o =>
    obtain ⟨st,s,t,h,v,r⟩ := x64_slots o e.x e.mask p hp
    exact ⟨st,h,s,t,v,r⟩
  | arm => exact arm64_slots e.x e.mask p hp

#trjitt_verify_axioms native_slots
#trjitt_verify_axioms frame_draw
#trjitt_verify_axioms drain_step
#trjitt_verify_axioms tooth_short_drain
#trjitt_verify_axioms machine_iff

open Sinter.Backend

/-- Retain the scratch word as well as the allocator's live input to
obtain exact resumption even for the diagnostic file. -/
def cutMap (a : ISA) : List (VReg × RegLoc) :=
  match a with
  | .x64 _ => (linearScanAlloc driverFn 10).liveAtObs.head!.2.2.2 ++ [(2, .spill 0)]
  | .arm => (linearScanAlloc driverFn 16 16).liveAtObs.head!.2.2.2 ++ [(2, .physGpr 15)]

structure Bank where
  control : ExecState
  gpr : UInt8 → UInt64
  spill : UInt16 → UInt64

def loadBank (a : ISA) (s : ExecState) : Bank :=
  let readers := hostReadersOfLiveMap (cutMap a) s.regs
  ⟨{ s with regs := #[] }, readers.1, readers.2⟩

def readBank (a : ISA) (b : Bank) : ExecState :=
  { b.control with regs := recoverObserveState 3 (cutMap a) b.gpr b.spill }

theorem bank_exact (a : ISA) (n d : Nat) :
    readBank a (loadBank a (loopState n d)) = loopState n d := by
  cases a <;> cases d with
  | zero => rfl
  | succ d => cases d <;> rfl

/-- #tooth The low file loses a nonzero word when the scratch entry
is omitted, even though the loop-carried input is intact. -/
theorem tooth_incomplete_bank :
    let b := loadBank .arm (loopState 0 0)
    (readBank .arm b).regs[2]? = some 1 ∧
    (recoverObserveState 3 ((linearScanAlloc driverFn 16 16).liveAtObs.head!.2.2.2)
      b.gpr b.spill)[2]? = some 0 := by
  exact ⟨rfl,rfl⟩

#trjitt_verify_axioms tooth_incomplete_bank

def nativeStage (a : ISA) : Stage where
  Config := Bank
  width := 2
  state n d := loadBank a (loopState n d)
  silent b c := stepState driver (readBank a b) = some (.next (readBank a c))
  dispatch b e c :=
    afterObserve (readBank a b) 100 = readBank a c ∧ machineBody a e ∧ Draw e ∧ slotValues a e
  advance n d h := by rw [bank_exact, bank_exact]; exact driver_step n d h

abbrev PureANF := pureStage.comp
abbrev RcANF := rcStage.comp
abbrev SinterSSA := ssaStage.comp
abbrev NativeMachine (a : ISA) := (nativeStage a).comp

theorem ssa_execution {i j : Nat} (g : SinterSSA.Run (ssaStage.cut i) (ssaStage.cut j)) :
    iter nextSlot (3 * (ssaStage.io.of g).length) (loopState i 0) = some (loopState j 0) := by
  rw [driver_iterations]
  have h : i + (ssaStage.io.of g).length = j := g.property.1.count
  exact congrArg (fun m => some (loopState m 0)) h

#trjitt_verify_axioms ssa_execution

theorem pure_word (e : Frame) :
    evalPureExp 16 [] [] [] (source e.x e.mask) = some (.scalar (result e.x e.mask)) := rfl

theorem rc_word (e : Frame) :
    evalRcExp 8 [] liveHeap {} [] (body e.x e.mask) =
      .ok (.scalar (result e.x e.mask), liveHeap) := rfl

theorem pure_emits (n : Nat) (e : Frame) :
    pureStage.Emits n e ↔ e.serial = n ∧ result e.x e.mask = e.word ∧ Draw e := by
  simp only [Stage.Emits, pureStage, pure_word, Option.some.injEq, PureVal.scalar.injEq]

theorem rc_emits (n : Nat) (e : Frame) :
    rcStage.Emits n e ↔ e.serial = n ∧ result e.x e.mask = e.word ∧ Draw e := by
  simp only [Stage.Emits, rcStage, rc_word, allocate_chain.1, Except.ok.injEq, Prod.mk.injEq, RcVal.scalar.injEq,
    show (slab 0).worklist = [] from rfl, show slab 3 = dropLazySpec ownedChain (addr 2) from rfl,
    true_and, and_true]

theorem ssa_emits (n : Nat) (e : Frame) :
    ssaStage.Emits n e ↔ e.serial = n ∧ result e.x e.mask = e.word ∧ Draw e := by
  simp only [Stage.Emits, ssaStage, driver_checked.2, (driver_cut n).2.1, ssaBody, eval_alu,
    Option.some.injEq, StepOutcome.returned.injEq, and_true, true_and]

theorem native_emits (a : ISA) (n : Nat) (e : Frame) :
    (nativeStage a).Emits n e ↔ ssaStage.Emits n e := by
  simp only [Stage.Emits, nativeStage, ssaStage, driver_checked.2, (driver_cut n).2.1,
    bank_exact, (driver_cut n).2.2, machine_iff, native_slots, and_true, true_and]

def rcPass : Pass pureStage rcStage :=
  ⟨fun n e => (rc_emits n e).trans (pure_emits n e).symm, 0, Nat.zero_le _⟩
def ssaPass : Pass rcStage ssaStage :=
  ⟨fun n e => (ssa_emits n e).trans (rc_emits n e).symm, 3, Nat.le_refl _⟩
def nativePass (a : ISA) : Pass ssaStage (nativeStage a) :=
  ⟨native_emits a, 2, Nat.le_refl _⟩

def pureToRc : Skew PureANF RcANF := rcPass.span
def rcToSSA : Skew RcANF SinterSSA := ssaPass.span
def ssaToNative (a : ISA) : Skew SinterSSA (NativeMachine a) := (nativePass a).span

theorem ssa_frame (n : Nat) (x y : UInt64) : ssaStage.Emits n (frame n x y) :=
  (ssa_emits _ _).mpr ⟨rfl,rfl,frame_draw _ _ _⟩

#trjitt_verify_axioms bank_exact
#trjitt_verify_axioms pure_word
#trjitt_verify_axioms rc_word
#trjitt_verify_axioms pure_emits
#trjitt_verify_axioms rc_emits
#trjitt_verify_axioms ssa_emits
#trjitt_verify_axioms native_emits
#trjitt_verify_axioms ssa_frame

/-! ## The two common futures -/

def front : Skew PureANF SinterSSA :=
  Skew.compose pureToRc rcToSSA (Pass.request rcStage) rcStage.within

def stack (a : ISA) : Skew PureANF (NativeMachine a) :=
  Skew.compose front (ssaToNative a) (Pass.request ssaStage) ssaStage.within

def stackSplit (a : ISA) : (stack a).SplitInterprets :=
  Skew.compose_splitInterprets
    (Skew.compose_splitInterprets rcPass.split ssaPass.split) (nativePass a).split

theorem stack_agreement (a : ISA) : (stack a).Agrees := (stackSplit a).agrees

theorem stack_observes (a : ISA) : (stack a).Observes (nativeStage a).within :=
  Skew.compose_observes (Skew.compose_observes rcPass.observes ssaPass.observes)
    (nativePass a).observes

theorem stack_observesWithin (a : ISA) :
    (stack a).ObservesWithin (nativeStage a).quiet (nativeStage a).cost :=
  ⟨(nativeStage a).width, stack_observes a⟩

/-- Charge both inner continuations recorded at the observation point
as well as the external flush. All three are silent. -/
theorem stack_additive_slack (a : ISA) (r : (stack a).RealizePt) {z}
    (f : (NativeMachine a).Run ((stack a).down.at_ ((stack a).realizeAt r)) z) :
    ∃ (o : (stack a).ObservePt) (g : (stack a).B.Run ((stack a).realizeAt r)
        ((stack a).observeAt o)) (k : (NativeMachine a).Run z
        ((stack a).down.at_ ((stack a).observeAt o))),
      (stack a).down.run g = (NativeMachine a).seq f k ∧
      (nativeStage a).quiet k ∧ ssaStage.quiet o.2.2.val ∧ rcStage.quiet o.2.1.2.2.val ∧
      (nativeStage a).cost k + ssaStage.cost o.2.2.val + rcStage.cost o.2.1.2.2.val ≤
        (nativeStage a).width + ssaStage.width + rcStage.width := by
  obtain ⟨o,g,k,⟨hk,bk⟩,eq⟩ := stack_observes a r f
  exact ⟨o,g,k,eq,hk,o.2.2.property.1,o.2.1.2.2.property.1,
    Nat.add_le_add (Nat.add_le_add bk o.2.2.property.2) o.2.1.2.2.property.2⟩

theorem stack_realizes (a : ISA) : (stack a).Realizes pureStage.within :=
  Skew.compose_realizes
    (Skew.compose_realizes (rcPass.realizes_cut rfl)
      (ssaPass.realizes fun n => ⟨_, (ssaPass.same _ _).mp (ssa_frame n 0 0)⟩))
    ((nativePass a).realizes fun n => ⟨_, ssa_frame n 0 0⟩)

theorem stack_live (a : ISA) (k : Nat) :
    (stack a).BoundedLive (pureStage.frames k) ((nativeStage a).frames k) :=
  Skew.compose_boundedLive (Skew.compose_boundedLive (rcPass.live k) (ssaPass.live k))
    ((nativePass a).live k)

/-- This bound does not assume the concrete run already reports any
effects. Three driver transitions per desired publication suffice. -/
theorem stack_work_live (a : ISA) (k : Nat) :
    (stack a).BoundedLive (pureStage.frames k) ((nativeStage a).work (k*3)) :=
  fun r _ f h => stack_live a k r f ((nativeStage a).cost_forces_frames k f h)

#trjitt_verify_axioms stack_work_live

def origin (a : ISA) : (stack a).RealizePt :=
  ⟨(0 : Nat), ⟨(0 : Nat), (0 : Nat), RcANF.stay (rcStage.cut 0), Nat.zero_le _, Nat.zero_le _⟩,
    SinterSSA.stay (ssaStage.cut 0), Nat.zero_le _, Nat.zero_le _⟩

/-- Account for both requests already committed at a warm entry. The
two observation suffixes contribute no frame I/O. -/
theorem stack_accounting (a : ISA) (r : (stack a).RealizePt) (o : (stack a).ObservePt)
    (g : (stack a).B.Run ((stack a).realizeAt r) ((stack a).observeAt o)) :
    pureStage.io.of ((stack a).up.run g) =
      rcStage.io.of r.2.1.2.2.val ++
        (ssaStage.io.of r.2.2.val ++ (nativeStage a).io.of ((stack a).down.run g)) := by
  have h₁ := (Skew.cell_out r.2.1.2.2.val o.2.1.2.2.val _ _).mp ⟨g.u.cell⟩
  have h₂ := (Skew.cell_out r.2.2.val o.2.2.val _ _).mp ⟨g.cell⟩
  have b₁ := congrArg rcStage.io.of h₁
  have b₂ := congrArg ssaStage.io.of h₂
  change (r.2.1.2.2.val.val ++ g.u.l.val) ++ o.2.1.2.2.val.val = g.u.u.val at b₁
  change (r.2.2.val.val ++ g.l.val) ++ o.2.2.val.val = g.u.l.val at b₂
  have s₁ : o.2.1.2.2.val.val = [] := o.2.1.2.2.property.1
  have s₂ : o.2.2.val.val = [] := o.2.2.property.1
  change g.u.u.val = r.2.1.2.2.val.val ++ (r.2.2.val.val ++ g.l.val)
  rw [← b₁, ← b₂, s₁, s₂]
  simp

/-- From cold start there is no outstanding input. The cospan equations
remove exactly the silent suffixes from any interpretation. -/
theorem stack_io (a : ISA) (o : (stack a).ObservePt)
    (g : (stack a).B.Run ((stack a).realizeAt (origin a)) ((stack a).observeAt o)) :
    pureStage.io.of ((stack a).up.run g) = (nativeStage a).io.of ((stack a).down.run g) :=
  stack_accounting a (origin a) o g

#trjitt_verify_axioms stack_accounting
#trjitt_verify_axioms stackSplit
#trjitt_verify_axioms stack_agreement
#trjitt_verify_axioms stack_observes
#trjitt_verify_axioms stack_observesWithin
#trjitt_verify_axioms stack_additive_slack
#trjitt_verify_axioms stack_realizes
#trjitt_verify_axioms stack_live
#trjitt_verify_axioms stack_io

/-- #tooth An interruption just after publication actually needs all
seven units across the three continuations. No synchronous middle
state can make the outstanding drain disappear. -/
theorem tooth_tight_slack (a : ISA) :
    ∃ (f : (NativeMachine a).Run ((stack a).down.at_ ((stack a).realizeAt (origin a)))
        ((nativeStage a).busy 1)),
      f.val = [frame 0 2 255] ∧
      ∀ (o : (stack a).ObservePt)
        (k : (NativeMachine a).Run ((nativeStage a).busy 1) ((stack a).down.at_ ((stack a).observeAt o))),
        (nativeStage a).quiet k →
        (nativeStage a).cost k + ssaStage.cost o.2.2.val + rcStage.cost o.2.1.2.2.val = 7 := by
  refine ⟨⟨[frame 0 2 255],.cons ((native_emits a 0 _).mpr (ssa_frame 0 2 255)) (.nil _),
    fun h => False.elim (Nat.zero_ne_one h)⟩,rfl,?_⟩
  rintro ⟨l,⟨m,u,d,⟨sd,_⟩⟩,e,⟨se,_⟩⟩ k sk
  change Nat at l m u
  have hl : 1 + k.val.length = l := k.property.1.count
  have hm : l + e.val.length = m := e.property.1.count
  have hu : m + d.val.length = u := d.property.1.count
  change k.val = [] at sk
  change e.val = [] at se
  change d.val = [] at sd
  rw [sk] at hl
  rw [se] at hm
  rw [sd] at hu
  have el : l = 1 := hl.symm
  have em : m = l := hm.symm
  have eu : u = m := hu.symm
  subst u m l
  rfl

#trjitt_verify_axioms tooth_tight_slack

/-- Requests may vary from frame to frame. All finite prefixes exist for
one and the same input stream, with the next dispatch always enabled. -/
def stream (feed : Nat → UInt64 × UInt64) (n : Nat) : Nat → List Frame
  | 0 => []
  | k+1 => frame n (feed n).1 (feed n).2 :: stream feed (n+1) k

theorem stream_path (a : ISA) (feed : Nat → UInt64 × UInt64) (n k : Nat) :
    (nativeStage a).Path n (n+k) (stream feed n k) := by
  induction k generalizing n with
  | zero => exact .nil _
  | succ k ih =>
    rw [show n + (k+1) = n+1+k by omega]
    exact .cons ((native_emits _ _ _).mpr (ssa_frame _ _ _)) (ih _)

def play (a : ISA) (feed : Nat → UInt64 × UInt64) (n k : Nat) :
    (NativeMachine a).Run ((nativeStage a).cut n) ((nativeStage a).cut (n+k)) :=
  ⟨stream feed n k, stream_path _ _ _ _, fun _ => Nat.le_refl _⟩

theorem reactive_loop (a : ISA) (feed : Nat → UInt64 × UInt64) (k : Nat) :
    ∃ (o : (stack a).ObservePt)
      (g : (stack a).B.Run ((stack a).realizeAt (origin a)) ((stack a).observeAt o)),
      pureStage.io.of ((stack a).up.run g) = stream feed 0 k ∧
      (pureStage.frames k).is ((stack a).up.run g) ∧
      (nativeStage a).cost (play a feed 0 k) = 3*k := by
  obtain ⟨o,g,t,eq,ht,_⟩ := stack_additive_slack a (origin a) (play a feed 0 k)
  have h := stack_io a o g
  rw [eq] at h
  change _ = stream feed 0 k ++ t.val at h
  have silent : t.val = [] := ht
  rw [silent, List.append_nil] at h
  refine ⟨o,g,h,?_,?_⟩
  · change k ≤ (pureStage.io.of ((stack a).up.run g)).length
    rw [h]
    have cnt := (stream_path a feed 0 k).count
    omega
  · simp only [Stage.cost, Stage.clock, Stage.cut, nativeStage]
    omega

/-- #tooth Two different requests can have identical machine endpoints.
Agreement must retain the concrete trace, not just those endpoints. -/
theorem tooth_endpoint_only (a : ISA) :
    ∃ f g : (NativeMachine a).Run ((nativeStage a).cut 0) ((nativeStage a).cut 1),
      (nativeStage a).io.of f ≠ (nativeStage a).io.of g := by
  refine ⟨play a (fun _ => (1,255)) 0 1,play a (fun _ => (2,255)) 0 1,?_⟩
  intro h
  have : (1 : UInt64) = 2 := congrArg (fun l : List Frame => (l.map Frame.x).headD 0) h
  contradiction

#trjitt_verify_axioms stream_path
#trjitt_verify_axioms reactive_loop
#trjitt_verify_axioms tooth_endpoint_only

/-! ## Odd and even cuts, after the parity example in *Towers* -/
namespace Parity

abbrev ticks : Comp where
  State := Nat
  Run i j := { d : Nat // i+d = j }
  stay _ := ⟨0,rfl⟩
  seq a b := ⟨a.val+b.val, by rw [← Nat.add_assoc,a.property,b.property]⟩
  stay_seq _ := Subtype.ext (Nat.zero_add _)
  seq_stay _ := rfl
  assoc _ _ _ := Subtype.ext (Nat.add_assoc _ _ _)

def phase (p : Nat) : Skew ticks ticks where
  B := ticks
  up := ⟨id,id,fun _ => rfl,fun _ _ => rfl⟩
  down := ⟨id,id,fun _ => rfl,fun _ _ => rfl⟩
  RealizePt := {n : Nat // n = 0 ∨ n % 2 = p}
  ObservePt := {n : Nat // n = 0 ∨ n % 2 = p}
  realizeAt := Subtype.val
  observeAt := Subtype.val

def one : Test ticks := fun f => f.val ≤ 1
def sync : Test ticks := fun f => f.val = 0
def steps : Skew.Progress ticks :=
  ⟨fun f => 1 ≤ f.val, fun f g h => Nat.le_trans h (Nat.le_add_left _ _)⟩

theorem phase_observes (p : Nat) (h : p ≤ 1) : (phase p).Observes one := by
  intro r z f
  change Nat at z
  by_cases ok : z % 2 = p
  · exact ⟨⟨z,.inr ok⟩, f, ticks.stay z, Nat.zero_le _, rfl⟩
  · let k : ticks.Run z (z+1) := ⟨1,rfl⟩
    exact ⟨⟨z+1,.inr (by omega)⟩,ticks.seq f k,k,Nat.le_refl _,rfl⟩

theorem phase_live (p : Nat) : (phase p).BoundedLive steps steps :=
  fun _ z f h => ⟨z,f,ticks.stay z,rfl,h⟩

def straight := Skew.compose (phase 1) (phase 0) sync sync
def skew := Skew.compose (phase 1) (phase 0) sync one

def start : straight.RealizePt :=
  ⟨⟨0,.inl rfl⟩,⟨0,.inl rfl⟩,ticks.stay 0,rfl⟩

/-- #tooth The synchronous pullback has an entry, but observation is
impossible even with unlimited waiting after the very first tick. -/
theorem tooth_straight_deadlock : ¬ straight.Observes (fun _ => True) := by
  intro obs
  obtain ⟨⟨⟨l,hl⟩,⟨u,hu⟩,⟨d,hd⟩,hs⟩,_,⟨k,hk⟩,_⟩ :=
    obs start (z := 1) (⟨1,rfl⟩ : ticks.Run 0 1)
  change l + d = u at hd
  change d = 0 at hs
  change 1 + k = l at hk
  omega

theorem skew_one_live :
    skew.Observes one ∧ skew.ObservesWithin one (fun f => f.val) ∧
    skew.BoundedLive steps steps ∧ Nonempty skew.RealizePt := by
  have h : skew.Observes one :=
    Skew.compose_observes (phase_observes 1 (by decide)) (phase_observes 0 (by decide))
  exact ⟨h,⟨1,h.mono (fun _ hx => ⟨hx,hx⟩)⟩,
    Skew.compose_boundedLive (phase_live 1) (phase_live 0),⟨start⟩⟩

#trjitt_verify_axioms phase_observes
#trjitt_verify_axioms phase_live
#trjitt_verify_axioms tooth_straight_deadlock
#trjitt_verify_axioms skew_one_live

end Parity
end Sinter.Towers
