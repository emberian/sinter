/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.TraceProjection

/-! Local memory effects, composition and the stack monitor. The monitor observes
    an actual stack pointer from the prefix, even after a child has returned.
    A rejected transition is executed to establish its destination, but its
    memory effects never enter the committed history. -/

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Sinter.Assurance
open Sinter.Ir Sinter.Cert

namespace Native

abbrev Address := BitVec 64

structure Machine (σ : Type) where
  sp : σ → Address
  read : σ → ReadByte
  valid : σ → Prop
  step : σ → σ → Prop

variable {σ : Type} {M : Machine σ} {vs : Arenas} {top high : Address} {s t u : σ}

/-- An ordinary store can use the current frame. A push can use the space
    allocated in this very step. Neither can touch the suspended caller. -/
def Footprint (M : Machine σ) (vs : Arenas) (top : Address) (s t : σ) :=
  ∀ a, M.read s a ≠ M.read t a → InArena vs a ∨
    (M.sp s ≤ a ∨ M.sp t ≤ a) ∧ a < top

theorem Footprint.pure (eq : M.read t = M.read s) : Footprint M vs top s t :=
  fun a ne => False.elim (ne (congrFun eq.symm a))

theorem Footprint.raise (h : Footprint M vs top s t) (le : top ≤ high) :
    Footprint M vs high s t := by
  intro a ne
  rcases h a ne with arena | ⟨base,lt⟩
  · exact .inl arena
  · exact .inr ⟨base,Nat.lt_of_lt_of_le lt le⟩

inductive Path (M : Machine σ) (vs : Arenas) (top : Address) : σ → σ → Prop
  | stop {s : σ} : M.valid s → Path M vs top s s
  | cons {s t u : σ} : M.valid s → M.step s t → Footprint M vs top s t →
      Path M vs top t u → Path M vs top s u

theorem Path.one (ok : M.valid s) (next : M.step s t) (write : Footprint M vs top s t)
    (out : M.valid t) : Path M vs top s t := .cons ok next write (.stop out)

theorem Path.trans (a : Path M vs top s t) (b : Path M vs top t u) :
    Path M vs top s u := by
  induction a with
  | stop => exact b
  | cons ok next writes _ ih => exact .cons ok next writes (ih b)

theorem Path.raise (a : Path M vs top s t) (le : top ≤ high) : Path M vs high s t := by
  induction a with
  | stop ok => exact .stop ok
  | cons ok next writes _ ih => exact .cons ok next (writes.raise le) ih

/-- In particular the child's writes cannot change any saved byte of a
    disjoint caller. This lemma can be used before resuming the parent. -/
theorem Path.saved (p : Path M vs top s t) (a : Address) (out : ¬ InArena vs a)
    (above : top ≤ a) : M.read t a = M.read s a := by
  induction p with
  | stop => rfl
  | cons _ _ writes _ ih =>
    rw [ih]
    exact Eq.symm (Classical.byContradiction fun ne =>
      (writes a ne).elim out (fun h => BitVec.not_lt.mpr above h.2))

structure Trace (M : Machine σ) (vs : Arenas) (top : Address) (f : Nat → σ) (n : Nat) : Prop where
  ok : ∀ k ≤ n, M.valid (f k)
  next : ∀ k < n, M.step (f k) (f (k+1))
  writes : ∀ k < n, Footprint M vs top (f k) (f (k+1))

theorem Path.trace (p : Path M vs top s t) :
    ∃ n, ∃ f : Nat → σ, f 0 = s ∧ f n = t ∧ Trace M vs top f n := by
  induction p with
  | stop ok =>
    exact ⟨0,fun _ => _,rfl,rfl,fun _ _ => ok,fun _ h => by omega,fun _ h => by omega⟩
  | @cons s t u ok edge delta _ ih =>
    obtain ⟨n,f,rfl,last,trace⟩ := ih
    refine ⟨n+1,(fun k => Nat.casesOn k s f),rfl,last,?_,?_,?_⟩
    · rintro (_|k) hk
      · exact ok
      · exact trace.ok k (by omega)
    · rintro (_|k) hk
      · exact edge
      · exact trace.next k (by omega)
    · rintro (_|k) hk
      · exact delta
      · exact trace.writes k (by omega)

/-- The low endpoint is the least pointer visited, including temporary
    allocations that no longer appear in the current stack. -/
theorem framed {n : Nat} {f : Nat → σ}
    (writes : ∀ k < n, Footprint M vs top (f k) (f (k+1))) :
    ∃ j ≤ n, M.sp (f j) ≤ M.sp (f n) ∧
      Framed (M.read (f 0)) (M.read (f n)) (M.sp (f j)) top vs := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,BitVec.le_refl _,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨j,hj,lo,frame⟩ := ih (fun k hk => writes k (by omega))
    have extend (i : Nat) (prev : M.sp (f i) ≤ M.sp (f j)) (now : M.sp (f i) ≤ M.sp (f (n+1))) :
        Framed (M.read (f 0)) (M.read (f (n+1))) (M.sp (f i)) top vs := by
      intro a out outside
      have eq : M.read (f n) a = M.read (f (n+1)) a := by
        apply Classical.byContradiction
        intro diff
        rcases writes n (by omega) a diff with h|h
        · exact out h
        · simp only [BitVec.lt_def,BitVec.le_def] at h outside lo prev now
          omega
      exact eq.symm.trans (frame a out (by
        simp only [BitVec.lt_def,BitVec.le_def] at outside prev ⊢
        omega))
    rcases BitVec.le_total (M.sp (f j)) (M.sp (f (n+1))) with h|h
    · exact ⟨j,by omega,h,extend j (BitVec.le_refl _) h⟩
    · exact ⟨n+1,by omega,BitVec.le_refl _,extend _ h (BitVec.le_refl _)⟩

/-- Choosing a byte budget never creates a timeout. Either all states
    fit, or the first excluded state has an actual predecessor. -/
theorem monitor (sp : Nat → Address) (length budget : Nat) :
    ∃ n ≤ length, (∀ k ≤ n, ¬ StackLimit (sp 0) (sp k) budget) ∧
      (n = length ∨ n < length ∧ StackLimit (sp 0) (sp (n+1)) budget) := by
  induction length with
  | zero =>
    refine ⟨0,by omega,?_,.inl rfl⟩
    intro k h
    have : k = 0 := by omega
    subst k
    unfold StackLimit
    omega
  | succ l ih =>
    obtain ⟨n,bound,fits,rfl | ⟨lt,fail⟩⟩ := ih
    · by_cases fail : StackLimit (sp 0) (sp (n+1)) budget
      · exact ⟨n,by omega,fits,.inr ⟨by omega,fail⟩⟩
      refine ⟨n+1,by omega,?_,.inl rfl⟩
      intro k h
      by_cases e : k = n+1
      · exact e.symm ▸ fail
      · exact fits k (by omega)
    · exact ⟨n,by omega,fits,.inr ⟨by omega,fail⟩⟩

def arm : Machine ArmState where
  sp s := read_gpr 64 31 s
  read := ARead
  valid s := read_err s = .None
  step s t := stepi s = t

abbrev XState := ZellicX86.State × Nat

def x86 (oracle : ZellicX86.Oracle) (p : ZellicX86.Profile := profile) : Machine XState where
  sp s := s.1.cpu.gpr.rsp
  read s := XRead s.1
  valid _ := True
  step s t := (ZellicX86.step p s.1).runStream oracle s.2 = (.running t.1 none,t.2)

theorem Trace.arm_run {f : Nat → ArmState} {l : Nat} (tr : Trace arm vs top f l)
    (k : Nat) (hk : k ≤ l) : _root_.run k (f 0) = f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run_plus,ih (by omega)]
    exact tr.next k hk

theorem Trace.x86_run {o : ZellicX86.Oracle} {p : ZellicX86.Profile} {f : Nat → XState}
    {l : Nat} (tr : Trace (x86 o p) vs top f l) (k : Nat) (hk : k ≤ l) :
    ZellicX86.run p o k (f 0).1 (f 0).2 = (.running (f k).1,[],(f k).2) := by
  induction k generalizing l f with
  | zero => rfl
  | succ k ih =>
    have tail : Trace (x86 o p) vs top (fun i => f (i+1)) (l-1) :=
      ⟨fun i h => tr.ok _ (by omega),fun i h => tr.next _ (by omega),
        fun i h => tr.writes _ (by omega)⟩
    have rest : ZellicX86.run p o k (f 1).1 (f 1).2 = (.running (f (k+1)).1,[],(f (k+1)).2) :=
      ih tail (by omega)
    have next : (ZellicX86.step p (f 0).1).runStream o (f 0).2 =
        (.running (f 1).1 none,(f 1).2) := tr.next 0 (by omega)
    simp only [ZellicX86.run,next,rest]; rfl

end Native

open Native

theorem AExecutionFrom.of_run {origin img code entry args vs o s}
    (start : AEntry origin img code entry args vs s) {l : Nat}
    (ok : ∀ k ≤ l, read_err (_root_.run k s) = .None)
    (writes : ∀ k < l, Footprint arm vs (arm.sp s) (_root_.run k s) (_root_.run (k+1) s))
    (exit : AExit s (_root_.run l s) o) :
    AExecutionFrom origin img code entry args vs o s := by
  refine ⟨start,fun budget => ?_⟩
  obtain ⟨n,bound,fits,last⟩ := monitor (fun k => arm.sp (_root_.run k s)) l budget
  obtain ⟨_,g,proj,_,model,compiled,_⟩ := ByteTrace.projection (fun k => ARead (_root_.run k s)) n
  refine ⟨n,_,g,?_,?_,proj,model,compiled⟩
  · intro k hk
    obtain ⟨j,hj,_,frame⟩ := framed (M := arm) (vs := vs) (top := arm.sp s)
      (f := fun i => _root_.run i s) (n := k) (fun i hi => writes i (by omega))
    exact ⟨ok k (by omega),fits k hk,j,hj,frame⟩
  · rcases last with rfl|⟨lt,fail⟩
    · exact .inl exit
    · exact .inr ⟨ok _ lt,fail⟩

theorem AExecutionFrom.of_path {origin img code entry args vs o s t}
    (start : AEntry origin img code entry args vs s)
    (path : Path arm vs (arm.sp s) s t) (exit : AExit s t o) :
    AExecutionFrom origin img code entry args vs o s := by
  obtain ⟨l,f,rfl,rfl,tr⟩ := path.trace
  apply AExecutionFrom.of_run start (l := l)
  · intro k hk
    rw [tr.arm_run k hk]
    exact tr.ok k hk
  · intro k hk
    rw [tr.arm_run k (by omega),tr.arm_run (k+1) hk]
    exact tr.writes k hk
  · rw [tr.arm_run l (by omega)]
    exact exit

theorem AExecution.of_run {origin img code entry args vs o s}
    (start : AEntry origin img code entry args vs s) {l : Nat}
    (ok : ∀ k ≤ l, read_err (_root_.run k s) = .None)
    (writes : ∀ k < l, Footprint arm vs (arm.sp s) (_root_.run k s) (_root_.run (k+1) s))
    (exit : AExit s (_root_.run l s) o) :
    AExecution origin img code entry args vs o :=
  ⟨s,AExecutionFrom.of_run start ok writes exit⟩

theorem AExecution.of_path {origin img code entry args vs o s t}
    (start : AEntry origin img code entry args vs s)
    (path : Path arm vs (arm.sp s) s t) (exit : AExit s t o) :
    AExecution origin img code entry args vs o :=
  ⟨s,AExecutionFrom.of_path start path exit⟩

theorem XExecutionFrom.of_run {origin img code entry args vs o s}
    (start : XEntry origin img code entry args vs s)
    (run : ∀ oracle, IsaSimulation.X86.Quiet profile oracle → ∀ cursor,
      ∃ l, ∃ f : Nat → ZellicX86.State, f 0 = s ∧
        (∀ k ≤ l, ∃ j, ZellicX86.run profile oracle k s cursor = (.running (f k),[],j)) ∧
        (∀ k < l, Footprint (x86 oracle) vs s.cpu.gpr.rsp (f k,0) (f (k+1),0)) ∧
        XExit s (f l) o) :
    XExecutionFrom origin img code entry args vs o s := by
  refine ⟨start,fun oracle quiet cursor budget => ?_⟩
  obtain ⟨l,f,rfl,exec,writes,exit⟩ := run oracle quiet cursor
  obtain ⟨n,bound,fits,last⟩ := monitor (fun k => (f k).cpu.gpr.rsp) l budget
  obtain ⟨_,g,proj,replay,_⟩ := ByteTrace.projection (fun k => XRead (f k)) n
  refine ⟨n,f,_,g,rfl,?_,?_,proj,replay⟩
  · intro k hk
    obtain ⟨j,hj,_,frame⟩ := framed (M := x86 oracle) (vs := vs) (top := (f 0).cpu.gpr.rsp)
      (f := fun i => (f i,0)) (n := k) (fun i hi => writes i (by omega))
    obtain ⟨i,step⟩ := exec k (by omega)
    exact ⟨i,step,fits k hk,j,hj,frame⟩
  · rcases last with rfl|⟨lt,fail⟩
    · exact .inl exit
    · obtain ⟨j,step⟩ := exec _ lt
      exact .inr ⟨_,j,step,fail⟩

theorem XExecutionFrom.of_path {origin img code entry args vs o s}
    (start : XEntry origin img code entry args vs s)
    (paths : ∀ oracle, IsaSimulation.X86.Quiet profile oracle → ∀ cursor,
      ∃ t, Path (x86 oracle) vs s.cpu.gpr.rsp (s,cursor) t ∧ XExit s t.1 o) :
    XExecutionFrom origin img code entry args vs o s := by
  apply XExecutionFrom.of_run start
  intro oracle quiet cursor
  obtain ⟨t,p,exit⟩ := paths oracle quiet cursor
  obtain ⟨n,f,init,rfl,tr⟩ := p.trace
  refine ⟨n,fun k => (f k).1,congrArg Prod.fst init,?_,fun k hk => tr.writes k hk,exit⟩
  intro k hk
  have run := tr.x86_run k hk
  rw [init] at run
  exact ⟨_,run⟩

theorem XExecution.of_run {origin img code entry args vs o s}
    (start : XEntry origin img code entry args vs s)
    (run : ∀ oracle, IsaSimulation.X86.Quiet profile oracle → ∀ cursor,
      ∃ l, ∃ f : Nat → ZellicX86.State, f 0 = s ∧
        (∀ k ≤ l, ∃ j, ZellicX86.run profile oracle k s cursor = (.running (f k),[],j)) ∧
        (∀ k < l, Footprint (x86 oracle) vs s.cpu.gpr.rsp (f k,0) (f (k+1),0)) ∧
        XExit s (f l) o) :
    XExecution origin img code entry args vs o :=
  ⟨s,XExecutionFrom.of_run start run⟩

theorem XExecution.of_path {origin img code entry args vs o s}
    (start : XEntry origin img code entry args vs s)
    (paths : ∀ oracle, IsaSimulation.X86.Quiet profile oracle → ∀ cursor,
      ∃ t, Path (x86 oracle) vs s.cpu.gpr.rsp (s,cursor) t ∧ XExit s t.1 o) :
    XExecution origin img code entry args vs o :=
  ⟨s,XExecutionFrom.of_path start paths⟩

end Sinter.Assurance
