/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeFrame

/-! Compose local block proofs over the source evaluator. Each suspended
    activation owns an interval of the machine stack. Its representation
    can depend on the allocation, live words, return address and saved
    registers, but can only observe its own non-arena bytes. -/

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Sinter.Assurance.Native
open Sinter.Ir Sinter.Cert Sinter.Cert.CompositionalLink Sinter.Backend

variable {σ : Type} {M : Machine σ} {vs : Arenas} {root high low : Address} {s t : σ}

def Window (vs : Arenas) (low high : Address) :=
  {a : Address // low ≤ a ∧ a < high ∧ ¬ InArena vs a}

abbrev Saved (vs : Arenas) :=
  CallFrame → (lo hi : Address) → (Window vs lo hi → BitVec 8) → Prop

def Holds (M : Machine σ) (repr : Saved vs) (fr : CallFrame) (lo hi : Address) (s : σ) :=
  repr fr lo hi (fun a => M.read s a.val)

inductive Chain (M : Machine σ) (repr : Saved vs) (root : Address) (s : σ) :
    Address → List CallFrame → Prop
  | nil : Chain M repr root s root []
  | push {fr fs lo hi} : lo ≤ hi → Holds M repr fr lo hi s →
      Chain M repr root s hi fs → Chain M repr root s lo (fr :: fs)

variable {repr : Saved vs} {fs : List CallFrame}

theorem Chain.bound (chain : Chain M repr root s high fs) : high ≤ root := by
  induction chain with
  | nil => exact BitVec.le_refl _
  | push le _ _ ih => exact BitVec.le_trans le ih

theorem Chain.keep (chain : Chain M repr root s high fs) (path : Path M vs high s t) :
    Chain M repr root t high fs := by
  induction chain with
  | nil => exact .nil
  | @push fr fs lo hi le saved _ ih =>
    refine .push le ?_ (ih (path.raise le))
    have eq : (fun a : Window vs lo hi => M.read t a.val) =
        (fun a : Window vs lo hi => M.read s a.val) :=
      funext fun a => path.saved _ a.property.2.2 a.property.1
    unfold Holds
    rw [eq]
    exact saved

/-- The local proof sees just the active frame. On return, it gets the
    immediate caller's bytes, and authority to update that caller. -/
inductive Move (M : Machine σ) (repr : Saved vs) (live : ExecState → Address → σ → Prop)
    (a b : ExecState) (high : Address) (s : σ) : Prop
  | within {t : σ} : b.frames = a.frames → Path M vs high s t → live b high t →
      Move M repr live a b high s
  | call {t : σ} {low : Address} {fr : CallFrame} : b.frames = fr :: a.frames → low ≤ high → Path M vs high s t →
      Holds M repr fr low high t → live b low t → Move M repr live a b high s
  | resume {fr} : a.frames = fr :: b.frames →
      (∀ upper, high ≤ upper → Holds M repr fr high upper s →
        ∃ t, Path M vs upper s t ∧ live b upper t) →
      Move M repr live a b high s

variable {live : ExecState → Address → σ → Prop} {a b : ExecState} {m : SinterModule}

/-- A tail transfer consumes the actual SSA slot and successful transition.
    No new caller bytes are required, even across procedures. -/
theorem Move.tail {callee off : UInt16} {cnt : UInt8} {tok : VReg}
    (fn : a.funcId.toNat < m.funcs.size)
    (blk : a.blkId.toNat < m.funcs[a.funcId.toNat].blocks.size)
    (slot : m.funcs[a.funcId.toNat].getSlot? a.pc.toNat = some (.tailCall callee off cnt tok))
    (step : stepState m a = some (.next b))
    (path : Path M vs high s t) (active : live b high t) :
    Move M repr live a b high s :=
  .within (stepState_tailCall_frames_eq m a b fn blk slot step) path active

def suspend (a : ExecState) (dst : VReg) : CallFrame :=
  ⟨a.funcId,a.blkId,a.pc+1,dst,a.regs,a.regsHi⟩

/-- Both register banks and the exact continuation come from stepWith. -/
theorem Move.invoke {ty dst token callee off cnt tok}
    (fn : a.funcId.toNat < m.funcs.size)
    (blk : a.blkId.toNat < m.funcs[a.funcId.toNat].blocks.size)
    (slot : m.funcs[a.funcId.toNat].getSlot? a.pc.toNat =
      some (.call ty dst token callee off cnt tok))
    (step : stepState m a = some (.next b))
    (le : low ≤ high) (path : Path M vs high s t)
    (saved : Holds M repr (suspend a dst) low high t) (active : live b low t) :
    Move M repr live a b high s := by
  refine .call ?_ le path saved active
  unfold stepState stepWith at step
  simp only [fn,blk,↓reduceDIte,slot] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  split at step <;> try contradiction
  cases step
  rfl

theorem Move.ret {ty val tok}
    (fn : a.funcId.toNat < m.funcs.size)
    (blk : a.blkId.toNat < m.funcs[a.funcId.toNat].blocks.size)
    (slot : m.funcs[a.funcId.toNat].getSlot? a.pc.toNat = some (.ret ty val tok))
    (step : stepState m a = some (.next b))
    (restore : ∀ fr, a.frames = fr :: b.frames → ∀ upper, high ≤ upper →
      Holds M repr fr high upper s → ∃ t, Path M vs upper s t ∧ live b upper t) :
    Move M repr live a b high s := by
  unfold stepState stepWith at step
  simp only [fn,blk,↓reduceDIte,slot] at step
  cases eq : a.frames with
  | nil => simp [eq] at step
  | cons fr rest =>
    rw [eq] at step
    cases step
    exact .resume eq (restore fr eq)

theorem Move.lift (edge : Move M repr live a b high s)
    (chain : Chain M repr root s high a.frames) :
    ∃ u top, Path M vs root s u ∧ live b top u ∧ Chain M repr root u top b.frames := by
  cases edge with
  | within eq path active =>
    exact ⟨_,_,path.raise chain.bound,active,eq.symm ▸ chain.keep path⟩
  | call eq le path saved active =>
    refine ⟨_,_,path.raise chain.bound,active,?_⟩
    rw [eq]
    exact .push le saved (chain.keep path)
  | resume eq restore =>
    rw [eq] at chain
    cases chain with
    | push le saved rest =>
      obtain ⟨u,path,active⟩ := restore _ le saved
      exact ⟨u,_,path.raise rest.bound,active,rest.keep path⟩

/-- The per-slot proof obligations contain no quantification over budgets,
    event graphs, program run lengths or the suspended stack invariant. -/
structure Rules (M : Machine σ) (m : SinterModule) (repr : Saved vs)
    (live : ExecState → Address → σ → Prop) (exit : σ → StepOutcome → Prop) : Prop where
  next : ∀ {a b high s}, live a high s → stepState m a = some (.next b) →
    Move M repr live a b high s
  done : ∀ {a high s o}, live a high s → stepState m a = some o →
    (∀ b, o ≠ .next b) → ∃ t, Path M vs high s t ∧ exit t o

variable {exit : σ → StepOutcome → Prop} {fuel : Nat} {o : StepOutcome}

theorem Rules.run (rules : Rules M m repr live exit)
    (active : live a high s) (chain : Chain M repr root s high a.frames)
    (ev : (closedEnv m).run fuel a = some o) :
    ∃ t, Path M vs root s t ∧ exit t o := by
  induction fuel generalizing a s high with
  | zero => contradiction
  | succ fuel ih =>
    rw [Environment.run] at ev
    have tick : (closedEnv m).tick a = stepState m a := rfl
    rw [tick] at ev
    cases h : stepState m a with
    | none => rw [h] at ev; contradiction
    | some result =>
      rw [h] at ev
      cases result with
      | next b =>
        obtain ⟨u,top,path,next,rest⟩ := (rules.next active h).lift chain
        obtain ⟨t,tail,out⟩ := ih next rest ev
        exact ⟨t,path.trans tail,out⟩
      | returned | trapped =>
        cases ev
        obtain ⟨t,path,out⟩ := rules.done active h (by intro b h; cases h)
        exact ⟨t,path.raise chain.bound,out⟩

/-- The prologue is a path too. The monitor sees temporary allocations
    even before the first SSA instruction is reached. -/
def Entry (M : Machine σ) (m : SinterModule) (args : AbiWords) (vs : Arenas)
    (s : σ) (exit : σ → StepOutcome → Prop) :=
  ∃ repr : Saved vs, ∃ live : ExecState → Address → σ → Prop, Rules M m repr live exit ∧
    ∀ a, LogicalRelation.start (closedEnv m) m.entryFunc args #[] vs = some a →
      a.frames = [] ∧ ∃ t, Path M vs (M.sp s) s t ∧ live a (M.sp s) t

theorem Entry.run {args : AbiWords}
    (init : Entry M m args vs s exit) (ev : evalModule fuel m args vs = some o) :
    ∃ t, Path M vs (M.sp s) s t ∧ exit t o := by
  have eq := eval_closed m m.entryFunc fuel args vs
  rw [LogicalRelation.eval_start] at eq
  have ok : ((LogicalRelation.start (closedEnv m) m.entryFunc args #[] vs).bind
      ((closedEnv m).run fuel)) = some o := eq.trans ev
  obtain ⟨repr,live,rules,enter⟩ := init
  cases h : LogicalRelation.start (closedEnv m) m.entryFunc args #[] vs with
  | none => rw [h] at ok; contradiction
  | some a =>
    rw [h] at ok
    obtain ⟨empty,t,path,active⟩ := enter a h
    have chain : Chain M repr (M.sp s) t (M.sp s) a.frames := by rw [empty]; exact .nil
    obtain ⟨u,tail,out⟩ := rules.run active chain ok
    exact ⟨u,path.trans tail,out⟩

theorem arm64_of_emission {code w origin img args s}
    (em : Arm64.emitModuleArm64 m = some (code,w))
    (loaded : AEntry origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs s)
    (localProof : checkNativeModuleArm64 m code w = true → Entry arm m args vs s (AExit s))
    (ev : evalModule fuel m args vs = some o) :
    AExecution origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs o := by
  obtain ⟨t,path,out⟩ := (localProof (Arm64.emitModuleArm64_sound em)).run ev
  exact AExecution.of_path loaded path out

/-- The same state supplies placement, arguments, the monitored path and
the exit relation. This also keeps placement when the image is an ELF. -/
theorem x64_from_emission {code w origin img args s}
    (em : X64.emitModuleX64 m = some (code,w))
    (loaded : XEntry origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs s)
    (localProof : checkNativeModuleX64 m code w = true →
      ∀ oracle, IsaSimulation.X86.Quiet profile oracle → ∀ cursor,
      Entry (x86 oracle) m args vs (s,cursor) (fun t => XExit s t.1))
    (ev : evalModule fuel m args vs = some o) :
    XExecutionFrom origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs o s := by
  apply XExecutionFrom.of_path loaded
  intro oracle quiet cursor
  exact (localProof (X64.emitModuleX64_sound em) oracle quiet cursor).run ev

theorem x64_of_emission {code w origin img args s}
    (em : X64.emitModuleX64 m = some (code,w))
    (loaded : XEntry origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs s)
    (localProof : checkNativeModuleX64 m code w = true →
      ∀ oracle, IsaSimulation.X86.Quiet profile oracle → ∀ cursor,
      Entry (x86 oracle) m args vs (s,cursor) (fun t => XExit s t.1))
    (ev : evalModule fuel m args vs = some o) :
    XExecution origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs o :=
  ⟨s,x64_from_emission em loaded localProof ev⟩

end Sinter.Assurance.Native
