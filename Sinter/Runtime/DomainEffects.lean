-- SPDX-License-Identifier: AGPL-3.0-only
import Trjitt.AxiomGate
import Sinter.Ir.SinterSsa
import Sinter.Ir.Sem
import Sinter.Perceus.Anf
import Sinter.Vat.MicroVat
import Sinter.Vat.Fork

/-!
# Segmented effects and independent domains

The scheduler owns the continuation table. Clients keep only the index and
generation. A capture splits a persistent stack at an indexed prompt. The two
parts are views into the same backing storage. Only register deltas are private.

Domain actions describe the linearization points of local and channel operations.
Lists specify queue contents. There is no scan of other domains on allocation
or reclamation. The final SinterSSA procedure implements the header transition.
-/

set_option autoImplicit false

namespace Sinter.Runtime

open Sinter.Ir Sinter.Vat Sinter.Perceus

abbrev FiberId := Nat

inductive EffectOp where
  | ioSubmit | ioAwait | chanSend | chanRecv | clockNow | yieldFiber
  | userEffect (tag : UInt16)
  deriving DecidableEq, Repr

def EffectOp.index : EffectOp → Nat
  | .ioSubmit => 0
  | .ioAwait => 1
  | .chanSend => 2
  | .chanRecv => 3
  | .clockNow => 4
  | .yieldFiber => 5
  | .userEffect tag => 6 + tag.toNat

/-- The direct entry point uses one word in each direction. -/
structure EffectSig where
  op : EffectOp
  argTy : ValTy := .i64
  replyTy : ValTy := .i64
  deriving DecidableEq

inductive HandlerMode where
  | deep | shallow
  deriving DecidableEq

structure HandlerClause where
  signature : EffectSig
  mode : HandlerMode
  body : AnfExp

/-- Register 0 of the ANF environment receives the operation argument. -/
def HandlerClause.run (c : HandlerClause) (arg : UInt64) (fuel : Nat) : Option UInt64 :=
  match evalPureExp fuel [] [(0, .scalar arg)] [] c.body with
  | some (.scalar v) => some v
  | _ => none

structure FiberFrame where
  snap : ObserveSnap
  dst : VReg
  regsHi : Array UInt64 := #[]
  callers : List CallFrame := []
  writes : List (VReg × UInt64) := []

def FiberFrame.atObserve (s : ExecState) (id : UInt32) (dst : VReg) : FiberFrame :=
  { snap := ⟨id, s.funcId, s.blkId, s.pc, s.regs⟩, dst, regsHi := s.regsHi, callers := s.frames }

def FiberFrame.write (f : FiberFrame) (r : VReg) (v : UInt64) : FiberFrame :=
  { f with writes := (r, v) :: f.writes }

def FiberFrame.read (f : FiberFrame) (r : VReg) : Option UInt64 :=
  match f.writes.find? (fun x => x.1 == r) with
  | some (_, v) => some v
  | none => f.snap.regs[r.toNat]?

structure Prompt where
  boundary : Nat
  clause : HandlerClause

/-- Frames are ordered from outermost to innermost. Each operation has
a stack of prompt indices, innermost first, maintained at handler entry. -/
structure Fiber where
  id : FiberId
  gen : UInt64
  top : FiberFrame
  frames : Array FiberFrame := #[]
  prompts : Array (List Prompt) := #[]

def installHandler (f : Fiber) (frame : FiberFrame) (c : HandlerClause) : Fiber :=
  let i := c.signature.op.index
  let a := f.prompts ++ Array.replicate (i + 1 - f.prompts.size) []
  { f with frames := f.frames.push frame
           prompts := a.setIfInBounds i (⟨f.frames.size, c⟩ :: a[i]?.getD []) }

structure ContHandle where
  contId : Nat
  gen : UInt64
  deriving DecidableEq, Repr

inductive FiberStatus where
  | runnable (f : Fiber)
  | suspended (k : ContHandle)
  | finished (value : UInt64)

/-- Half-open view of the stack below the prompt. -/
structure OuterStack where
  backing : Array FiberFrame
  stop : Nat

def OuterStack.get? (s : OuterStack) (i : Nat) : Option FiberFrame :=
  if i < s.stop then s.backing[i]? else none

/-- The captured segment starts just above the delimiter. Its top is
the effect site. Resumption rejoins the two ranges by retaining the backing. -/
structure Capture where
  fiber : Fiber
  delimiter : Prompt
  op : EffectOp

def Capture.frame? (c : Capture) (i : Nat) : Option FiberFrame :=
  c.fiber.frames[c.delimiter.boundary + 1 + i]?

structure ContCell where
  gen : UInt64
  body : Option Capture

def ContCell.consumed (c : ContCell) : Bool := c.body.isNone

abbrev ContStore := Array ContCell

inductive EffectError where
  | noHandler | badDestination | staleGeneration | alreadyConsumed | awaitingHost
  | mutableCapture | notOwned | badDomain | exhausted | empty | full | readOnly
  | cap (why : CapError) | invalidBank | badSlice | pinned | badCompletion
  deriving DecidableEq, Repr

structure Dispatch where
  key : ContHandle
  clause : HandlerClause
  argument : UInt64
  handlerFrame : FiberFrame
  outer : OuterStack

def Dispatch.status (d : Dispatch) : FiberStatus := .suspended d.key

/-- The lookup, cut and single slot publication are independent of stack depth.
An operation-only call infers the payload types from its prompt. Typed
sites supply the performed signature, including both argument and reply. -/
def performEffect (s : ContStore) (f : Fiber) (op : EffectOp) (arg : UInt64)
    (expected : Option EffectSig := none) :
    Except EffectError (ContStore × Dispatch) :=
  match f.prompts[op.index]?.getD [] with
  | [] => .error .noHandler
  | p :: _ =>
    if p.clause.signature.op ≠ op ∨ p.clause.signature ≠ expected.getD p.clause.signature then
      .error .noHandler else
    if f.top.dst = noReg ∨ f.top.dst.toNat ≥ f.top.snap.regs.size then .error .badDestination else
    match f.frames[p.boundary]? with
    | none => .error .noHandler
    | some frame =>
      let k : ContHandle := ⟨s.size, f.gen⟩
      .ok (s.push ⟨k.gen, some ⟨f, p, op⟩⟩, ⟨k, p.clause, arg, frame, ⟨f.frames, p.boundary⟩⟩)

def readCont (s : ContStore) (k : ContHandle) : Except EffectError Capture :=
  match s[k.contId]? with
  | none => .error .staleGeneration
  | some cell =>
    if cell.gen ≠ k.gen then .error .staleGeneration else
    match cell.body with
    | none => .error .alreadyConsumed
    | some c => .ok c

def retireCont (s : ContStore) (k : ContHandle) : ContStore :=
  s.setIfInBounds k.contId ⟨k.gen, none⟩

/-- Deep handlers remain installed. Shallow resumption exposes the next
enclosing clause for the same operation. The reply shadows just one register. -/
def Capture.splice (c : Capture) (reply : UInt64) : Fiber :=
  let f := c.fiber
  let i := c.op.index
  let ps := match c.delimiter.clause.mode with
    | .deep => f.prompts
    | .shallow => f.prompts.setIfInBounds i (f.prompts[i]?.getD []).tail
  { f with gen := f.gen + 1, top := f.top.write f.top.dst reply, prompts := ps }

private def resumeCore (host : Bool) (s : ContStore) (k : ContHandle) (reply : UInt64) :
    Except EffectError (ContStore × Fiber) :=
  match readCont s k with
  | .error e => .error e
  | .ok c =>
    if decide (c.op = .ioSubmit) ≠ host then .error .awaitingHost
    else .ok (retireCont s k, c.splice reply)

def resumeOneShot := resumeCore false

/-- A mutable object is at exactly one location until reclaimed.
A frozen object has one publication record and any number of readers. -/
inductive Place where
  | owned (domainId : Nat)
  | transit (dst slot : Nat)
  | dropping (domainId : Nat)
  | frozen
  deriving DecidableEq

structure ArenaLedger where
  slots : Place → List UInt64
  next : Nat → Nat
  dropLimit : Nat

structure Domain where
  domainId : Nat
  ownedHandles : List UInt64
  runnable : List FiberId
  dropQueue : List UInt64
  bump : Nat

structure LinearChan where
  head : Nat := 0
  tail : Nat := 0
  capacity : Nat := 64

def LinearChan.front (q : LinearChan) := q.head % q.capacity
def LinearChan.back (q : LinearChan) := q.tail % q.capacity

structure DomainPool where
  count : Nat
  ledger : ArenaLedger
  ready : Nat → List FiberId
  inbox : Nat → LinearChan

def DomainPool.init (n limit : Nat) (queues : Nat → List FiberId) : DomainPool :=
  ⟨n, ⟨fun _ => [], fun _ => 128, limit⟩, queues, fun _ => {}⟩

def DomainPool.domain (p : DomainPool) (d : Nat) : Domain :=
  ⟨d, p.ledger.slots (.owned d), p.ready d, p.ledger.slots (.dropping d), p.ledger.next d⟩

/-- All words retained by the capture, including shadowed register values,
    high halves and the saved machine caller stack. A raw word equal to a
    live handle is conservatively treated as a reference. -/
def FiberFrame.savedWords (f : FiberFrame) : List UInt64 :=
  f.snap.regs.toList ++ f.regsHi.toList ++ f.writes.map Prod.snd ++
    f.callers.flatMap (fun c => c.callerRegs.toList ++ c.callerRegsHi.toList)

def Fiber.savedWords (f : Fiber) : List UInt64 :=
  f.top.savedWords ++ f.frames.toList.flatMap FiberFrame.savedWords

/-- A clone can run on any domain. Check the current ledger, including
    channel slots awaiting receipt. Frozen publications are shareable. -/
def DomainPool.holdsMutable (p : DomainPool) (f : Fiber) : Bool :=
  let words := f.savedWords
  (List.range p.count).any fun d =>
    (p.ledger.slots (.owned d)).any (fun h => words.contains h) ||
    let q := p.inbox d
    (List.range (q.tail - q.head)).any fun i =>
      (p.ledger.slots (.transit d ((q.head + i) % q.capacity))).any (fun h => words.contains h)

/-- Fork consumes the parent. Both fresh indices initially name the same
immutable capture. Pending host operations have exactly one completion. -/
def cloneMultiShotCow (p : DomainPool) (s : ContStore) (k : ContHandle) :
    Except EffectError (ContStore × ContHandle × ContHandle) :=
  match readCont s k with
  | .error e => .error e
  | .ok c =>
    if c.op = .ioSubmit then .error .awaitingHost else
    if p.holdsMutable c.fiber then .error .mutableCapture else
    let a : ContHandle := ⟨s.size, k.gen + 1⟩
    let b : ContHandle := ⟨s.size + 1, k.gen + 1⟩
    let live : ContCell := ⟨a.gen, some c⟩
    .ok (((retireCont s k).push live).push live, a, b)

def writeLocal (s : ContStore) (k : ContHandle) (r : VReg) (v : UInt64) :
    Except EffectError ContStore :=
  match readCont s k with
  | .error e => .error e
  | .ok c =>
    if c.op = .ioSubmit then .error .awaitingHost else
    if r = noReg ∨ r.toNat ≥ c.fiber.top.snap.regs.size then .error .badDestination else
    let f := { c.fiber with top := c.fiber.top.write r v }
    .ok (s.setIfInBounds k.contId ⟨k.gen, some { c with fiber := f }⟩)

def sampleFrame (id : UInt32) : FiberFrame :=
  FiberFrame.atObserve
    { funcId := 0, blkId := 1, pc := 4, regs := #[10, 20, 30], frames := [], arenas := #[], snaps := [] }
    id 1

def sampleHandler (op : EffectOp) (mode : HandlerMode) : HandlerClause :=
  ⟨{ op }, mode, .letVal 1 (.prim .add (.var 0) (.scalar 2)) (.ret (.var 1))⟩

def sampleFiber (id : Nat) (op : EffectOp) (mode : HandlerMode := .deep) : Fiber :=
  installHandler { id, gen := 7, top := sampleFrame 42, frames := #[sampleFrame 8] }
    (sampleFrame 9) (sampleHandler op mode)

def sampleUser := EffectOp.userEffect 3

def samplePool := DomainPool.init 2 1 (fun i => if i = 0 then [1, 3] else [2])

def sampleCapture := performEffect #[] (sampleFiber 1 sampleUser) sampleUser 32

def sampleBranches : Except EffectError (UInt64 × UInt64 × UInt64 × UInt64) := do
  let (s, d) ← sampleCapture
  let (s, a, b) ← cloneMultiShotCow samplePool s d.key
  let s ← writeLocal s a 0 99
  let (s, left) ← resumeOneShot s a 33
  let (_, right) ← resumeOneShot s b 44
  return ((left.top.read 0).getD 0, (right.top.read 0).getD 0,
          (left.top.read 1).getD 0, (right.top.read 1).getD 0)

/-- A shallow user clause is surrounded by a deep one. The nested clock
handler lies inside the captured interval and does not intercept user calls. -/
def sampleNested : Except EffectError (UInt32 × UInt32 × UInt32 × UInt32) := do
  let outer := sampleFiber 1 sampleUser
  let inner := installHandler outer (sampleFrame 11) (sampleHandler sampleUser .shallow)
  let f := installHandler inner (sampleFrame 12) (sampleHandler .clockNow .deep)
  let (s, first) ← performEffect #[] f sampleUser 1
  let c ← readCont s first.key
  let some above := c.frame? 0 | throw .badDestination
  let some below := first.outer.get? 1 | throw .badDestination
  let (s, f) ← resumeOneShot s first.key 2
  let (s, second) ← performEffect s f sampleUser 3
  let (s, f) ← resumeOneShot s second.key 4
  let (_, third) ← performEffect s f sampleUser 5
  if above.snap.obsId ≠ 12 then throw .badDestination
  return (first.handlerFrame.snap.obsId, below.snap.obsId,
    second.handlerFrame.snap.obsId, third.handlerFrame.snap.obsId)

private def typedDispatch (arg reply : ValTy) (expected : Option EffectSig) :
    Except EffectError EffectSig := do
  let clause : HandlerClause := ⟨⟨sampleUser, arg, reply⟩, .deep, .ret (.var 0)⟩
  let f := installHandler { id := 1, gen := 1, top := sampleFrame 1 } (sampleFrame 2) clause
  let (_, d) ← performEffect #[] f sampleUser 0 expected
  return d.clause.signature

theorem sample_typed_dispatch :
    typedDispatch .f64 .f64 none = .ok ⟨sampleUser, .f64, .f64⟩ ∧
    typedDispatch .f32 .v128 (some ⟨sampleUser, .f32, .v128⟩) = .ok ⟨sampleUser, .f32, .v128⟩ ∧
    typedDispatch .v128 .f32 (some ⟨sampleUser, .v128, .f32⟩) = .ok ⟨sampleUser, .v128, .f32⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- #tooth An operation match alone cannot override explicit payload types. -/
theorem tooth_incompatible_signature_refused :
    typedDispatch .f64 .f32 (some ⟨sampleUser, .i64, .f32⟩) = .error .noHandler ∧
    typedDispatch .f64 .f32 (some ⟨sampleUser, .f64, .v128⟩) = .error .noHandler := ⟨rfl, rfl⟩

#trjitt_verify_axioms sample_typed_dispatch
#trjitt_verify_axioms tooth_incompatible_signature_refused

theorem sampleNested_eval : sampleNested = .ok (11, 9, 9, 9) := rfl

/-- #tooth. A prompt for a different tag cannot capture the segment. -/
theorem tooth_wrong_handler_refused :
    performEffect #[] (sampleFiber 1 sampleUser) (.userEffect 2) 1 = .error .noHandler := rfl

/-- #tooth. The reply register must be in the observed register file. -/
theorem tooth_bad_destination_refused :
    performEffect #[] { sampleFiber 1 sampleUser with top.dst := 3 } sampleUser 1 =
      .error .badDestination := rfl

#trjitt_verify_axioms sampleNested_eval
#trjitt_verify_axioms tooth_wrong_handler_refused
#trjitt_verify_axioms tooth_bad_destination_refused

theorem sampleBranches_eval : sampleBranches = .ok (99, 10, 33, 44) := rfl

/-- #tooth. Replay the original handle, including its original generation. -/
theorem tooth_double_resume_oneshot_refused :
    (do
      let (s, d) ← sampleCapture
      let (s, _) ← resumeOneShot s d.key 10
      resumeOneShot s d.key 11) = .error .alreadyConsumed := rfl

/-- #tooth. A shallow clause disappears after its first invocation. -/
theorem tooth_shallow_reentry_refused :
    (do
      let (s, d) ← performEffect #[] (sampleFiber 1 sampleUser .shallow) sampleUser 0
      let (s, f) ← resumeOneShot s d.key 1
      performEffect s f sampleUser 2) = .error .noHandler := rfl

/-- #tooth. A generation mismatch cannot consume a live slot. -/
theorem tooth_wrong_generation_refused :
    (do
      let (s, d) ← sampleCapture
      resumeOneShot s { d.key with gen := 8 } 11) = .error .staleGeneration := rfl

/-- #tooth. A fork transfers the right to resume to the children. -/
theorem tooth_cloned_parent_refused :
    (do
      let (s, d) ← sampleCapture
      let (t, _, _) ← cloneMultiShotCow samplePool s d.key
      resumeOneShot t d.key 0) = .error .alreadyConsumed := rfl

#trjitt_verify_axioms sampleBranches_eval
#trjitt_verify_axioms tooth_double_resume_oneshot_refused
#trjitt_verify_axioms tooth_shallow_reentry_refused
#trjitt_verify_axioms tooth_wrong_generation_refused
#trjitt_verify_axioms tooth_cloned_parent_refused

def Spent (s : ContStore) (k : ContHandle) : Prop :=
  s[k.contId]? = some ⟨k.gen, none⟩

theorem readCont_live {s : ContStore} {k : ContHandle} {c : Capture}
    (h : readCont s k = .ok c) : s[k.contId]? = some ⟨k.gen, some c⟩ := by
  unfold readCont at h
  split at h
  · contradiction
  · rename_i cell he
    rcases cell with ⟨gen, body⟩
    dsimp only at h
    split at h
    · contradiction
    · rename_i hg
      cases body with
      | none => contradiction
      | some b =>
        injection h with eq
        rw [he, eq, Decidable.byContradiction hg]

theorem Spent.refused {s : ContStore} {k : ContHandle} (h : Spent s k) (v : UInt64) :
    resumeOneShot s k v = .error .alreadyConsumed := by
  simp [resumeOneShot, resumeCore, readCont, show s[k.contId]? = some ⟨k.gen, none⟩ from h]

theorem Spent.push {s : ContStore} {k : ContHandle} (h : Spent s k) (x : ContCell) :
    Spent (s.push x) k := by
  obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp h
  unfold Spent
  rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hlt)]
  exact h

theorem Spent.edit {s : ContStore} {k j : ContHandle} (h : Spent s k)
    {c : Capture} (hl : readCont s j = .ok c) (x : ContCell) :
    Spent (s.setIfInBounds j.contId x) k := by
  have ne : j.contId ≠ k.contId := by
    intro eq
    have l := readCont_live hl
    unfold Spent at h
    rw [eq, h] at l
    have impossible : none = some c := congrArg ContCell.body (Option.some.inj l)
    contradiction
  unfold Spent
  rw [Array.getElem?_setIfInBounds_ne ne]
  exact h

/-- Every table edit used by the scheduler, including host completion. -/
inductive ContHistory (start : ContStore) : ContStore → Prop where
  | init : ContHistory start start
  | perform {s t f op arg expected d} : ContHistory start s →
      performEffect s f op arg expected = .ok (t, d) → ContHistory start t
  | resume {s t host k v f} : ContHistory start s →
      resumeCore host s k v = .ok (t, f) → ContHistory start t
  | fork {p s t k a b} : ContHistory start s →
      cloneMultiShotCow p s k = .ok (t, a, b) → ContHistory start t
  | write {s t k r v} : ContHistory start s →
      writeLocal s k r v = .ok t → ContHistory start t

theorem Spent.persistent {s t : ContStore} {k : ContHandle}
    (h : Spent s k) (steps : ContHistory s t) : Spent t k := by
  induction steps with
  | init => exact h
  | perform _ step ih =>
    unfold performEffect at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    split at step <;> try contradiction
    split at step <;> try contradiction
    simp only [Except.ok.injEq, Prod.mk.injEq] at step
    rw [← step.1]
    exact ih.push _
  | resume _ step ih =>
    unfold resumeCore at step
    split at step <;> try contradiction
    rename_i c ok
    split at step <;> try contradiction
    simp only [Except.ok.injEq, Prod.mk.injEq] at step
    rw [← step.1]
    exact ih.edit ok _
  | fork _ step ih =>
    unfold cloneMultiShotCow at step
    split at step <;> try contradiction
    rename_i c ok
    split at step <;> try contradiction
    split at step <;> try contradiction
    simp only [Except.ok.injEq, Prod.mk.injEq] at step
    rw [← step.1]
    exact ((ih.edit ok _).push _).push _
  | write _ step ih =>
    unfold writeLocal at step
    split at step <;> try contradiction
    rename_i c ok
    split at step <;> try contradiction
    split at step <;> try contradiction
    rw [← Except.ok.inj step]
    exact ih.edit ok _

theorem resumeOneShot_linearity_sound {s t : ContStore} {k : ContHandle} {v : UInt64} {f : Fiber}
    (ok : resumeOneShot s k v = .ok (t, f)) :
    Spent t k ∧ f.top.read f.top.dst = some v ∧
    (∃ c, readCont s k = .ok c ∧ f.frames = c.fiber.frames ∧ f.top.snap = c.fiber.top.snap ∧
      f.top.callers = c.fiber.top.callers ∧ f.top.regsHi = c.fiber.top.regsHi) ∧
    ∀ u, ContHistory t u → ∀ reply, resumeOneShot u k reply = .error .alreadyConsumed := by
  unfold resumeOneShot resumeCore at ok
  split at ok <;> try contradiction
  rename_i c live
  split at ok <;> try contradiction
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  rcases ok with ⟨rfl, rfl⟩
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp (readCont_live live)
  have spent : Spent (retireCont s k) k := by
    simp [Spent, retireCont, lt]
  refine ⟨spent, ?_, ⟨c, live, rfl, rfl, rfl, rfl⟩, fun _ hist => (spent.persistent hist).refused⟩
  simp [Capture.splice, FiberFrame.read, FiberFrame.write]

theorem writeLocal_sound {t u : ContStore} {a b : ContHandle} {c : Capture}
    (ha : readCont t a = .ok c) (hb : readCont t b = .ok c) (ne : a.contId ≠ b.contId)
    (r : VReg) (v : UInt64) (h : writeLocal t a r v = .ok u) :
    readCont u b = .ok c ∧ ∃ left, readCont u a = .ok left ∧ left.fiber.top.read r = some v := by
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp (readCont_live ha)
  simp only [writeLocal, ha] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rw [← Except.ok.inj h]
  constructor
  · unfold readCont
    rw [Array.getElem?_setIfInBounds_ne ne]
    exact hb
  · simp only [readCont, Array.getElem?_setIfInBounds, lt, ↓reduceIte]
    rw [ite_eq_right (fun neq => neq rfl)]
    exact ⟨_, rfl, by simp [FiberFrame.read, FiberFrame.write]⟩

#trjitt_verify_axioms writeLocal_sound

/-- The original is dead, both indices are fresh and distinct, and a successful
write to the first changes its readback while preserving the entire second capture. -/
theorem cloneMultiShotCow_isolation_sound {p : DomainPool} {s t : ContStore} {k a b : ContHandle}
    (ok : cloneMultiShotCow p s k = .ok (t, a, b)) :
    Spent t k ∧ a.contId = s.size ∧ b.contId = s.size + 1 ∧ a.contId ≠ b.contId ∧
    ∃ c, readCont s k = .ok c ∧ readCont t a = .ok c ∧ readCont t b = .ok c ∧
      ∀ r v u, writeLocal t a r v = .ok u →
        readCont u b = .ok c ∧ ∃ left, readCont u a = .ok left ∧ left.fiber.top.read r = some v := by
  unfold cloneMultiShotCow at ok
  split at ok <;> try contradiction
  rename_i c live
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  rcases ok with ⟨rfl, rfl, rfl⟩
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp (readCont_live live)
  have spent : Spent (retireCont s k) k := by
    simp [Spent, retireCont, lt]
  let x : ContCell := ⟨k.gen + 1, some c⟩
  let t := ((retireCont s k).push x).push x
  have ha : readCont t ⟨s.size, k.gen + 1⟩ = .ok c := by
    simp only [readCont, t, retireCont, Array.getElem?_push, Array.size_push,
      Array.size_setIfInBounds, show s.size ≠ s.size + 1 by omega, ↓reduceIte, x]
    simp
  have hb : readCont t ⟨s.size + 1, k.gen + 1⟩ = .ok c := by
    simp only [readCont, t, retireCont, Array.getElem?_push, Array.size_push,
      Array.size_setIfInBounds, ↓reduceIte, x]
    simp
  refine ⟨(spent.push _).push _, rfl, rfl, by simp, c, live, ha, hb, ?_⟩
  intro r v u
  exact writeLocal_sound ha hb (by simp) r v

#trjitt_verify_axioms readCont_live
#trjitt_verify_axioms Spent.refused
#trjitt_verify_axioms Spent.push
#trjitt_verify_axioms Spent.edit
#trjitt_verify_axioms Spent.persistent
#trjitt_verify_axioms resumeOneShot_linearity_sound
#trjitt_verify_axioms cloneMultiShotCow_isolation_sound

/-! ## Ownership and local scheduling -/

def DomainPool.inFlight (p : DomainPool) (h : UInt64) : Prop :=
  ∃ d i, h ∈ p.ledger.slots (.transit d i)

def DomainPool.peek (p : DomainPool) (dst : Nat) : Option UInt64 :=
  let q := p.inbox dst
  if q.head < q.tail then (p.ledger.slots (.transit dst q.front)).head? else none

namespace ArenaLedger

def put (l : ArenaLedger) (a : Place) (xs : List UInt64) : ArenaLedger :=
  { l with slots := fun i => if i = a then xs else l.slots i }

def remove (l : ArenaLedger) (a : Place) (h : UInt64) : ArenaLedger :=
  l.put a ((l.slots a).erase h)

def insert (l : ArenaLedger) (a : Place) (h : UInt64) : ArenaLedger :=
  l.put a (h :: l.slots a)

/-- Each core produces its own aligned offsets, with its id in the upper
32 bits. Refuse wraparound instead of recycling a published identity. -/
def region : Nat := 4294967296

def candidate (l : ArenaLedger) (d : Nat) : UInt64 :=
  (d * region + l.next d).toUInt64

def advance (l : ArenaLedger) (d : Nat) : ArenaLedger :=
  { l with next := fun i => if i = d then l.next i + 8 else l.next i }

def allocate (l : ArenaLedger) (d : Nat) : Except EffectError ArenaLedger :=
  let h := l.candidate d
  if h.toNat / region = d ∧ h.toNat % region = l.next d then
    .ok ((l.advance d).insert (.owned d) h)
  else .error .exhausted

def move (l : ArenaLedger) (src dst : Place) (h : UInt64) : Except EffectError ArenaLedger :=
  if h ∈ l.slots src then
    let cut := l.remove src h
    match dst with
    | .dropping d =>
      if (cut.slots (.dropping d)).length < cut.dropLimit then .ok (cut.insert dst h)
      else .error .full
    | _ => .ok (cut.insert dst h)
  else .error .notOwned

def drain (l : ArenaLedger) (d budget : Nat) : ArenaLedger :=
  l.put (.dropping d) ((l.slots (.dropping d)).drop budget)

end ArenaLedger

def domainAlloc (p : DomainPool) (d : Nat) : Except EffectError DomainPool :=
  if d < p.count then
    match p.ledger.allocate d with
    | .ok l => .ok { p with ledger := l }
    | .error e => .error e
  else .error .badDomain

def domainDrain (p : DomainPool) (d budget : Nat) : Except EffectError DomainPool :=
  if d < p.count then .ok { p with ledger := p.ledger.drain d budget }
  else .error .badDomain

def domainDrop (p : DomainPool) (d : Nat) (h : UInt64) : Except EffectError DomainPool :=
  if d < p.count then
    match p.ledger.move (.owned d) (.dropping d) h with
    | .ok l => .ok { p with ledger := l }
    | .error e => .error e
  else .error .badDomain

/-- A successful send models one atomic publication. The only channel
payload is the handle. Full queues return immediately. -/
def domainSendLinear (p : DomainPool) (src dst : Nat) (h : UInt64) : Except EffectError DomainPool :=
  let q := p.inbox dst
  if src ≥ p.count ∨ dst ≥ p.count ∨ src = dst then .error .badDomain else
  if q.tail - q.head ≥ q.capacity ∨ p.ledger.slots (.transit dst q.back) ≠ [] then .error .full else
  match p.ledger.move (.owned src) (.transit dst q.back) h with
  | .error e => .error e
  | .ok l => .ok { p with ledger := l
                          inbox := fun i => if i = dst then { q with tail := q.tail + 1 } else p.inbox i }

def domainRecvLinear (p : DomainPool) (dst : Nat) : Except EffectError DomainPool :=
  let q := p.inbox dst
  if dst ≥ p.count then .error .badDomain else
  match p.peek dst with
  | none => .error .empty
  | some h =>
    match p.ledger.move (.transit dst q.front) (.owned dst) h with
    | .error e => .error e
    | .ok l => .ok { p with ledger := l
                            inbox := fun i => if i = dst then { q with head := q.head + 1 } else p.inbox i }

/-- Publication permanently relinquishes mutation rights. The read interface
returns a zero-count Perceus header, without updating the pool. -/
def domainBroadcastFrozen (p : DomainPool) (src : Nat) (h : UInt64) :
    Except EffectError DomainPool :=
  if src < p.count then
    match p.ledger.move (.owned src) .frozen h with
    | .ok l => .ok { p with ledger := l }
    | .error e => .error e
  else .error .badDomain

def readFrozen (p : DomainPool) (d : Nat) (h : UInt64) : Option (UInt64 × UInt64) :=
  if d < p.count ∧ h ∈ p.ledger.slots .frozen then some (h, packObjHdr 0 arrayObjTag 0)
  else none

def borrowMutable (p : DomainPool) (d : Nat) (h : UInt64) : Except EffectError UInt64 :=
  if d ≥ p.count then .error .badDomain else
  if h ∈ p.ledger.slots .frozen then .error .readOnly else
  if h ∈ (p.domain d).ownedHandles then .ok h else .error .notOwned

/-- Only the running fiber can park. A parked id is absent from the runnable queue. -/
def parkFiber (p : DomainPool) (d : Nat) (f : Fiber) : Except EffectError DomainPool :=
  match p.ready d with
  | [] => .error .empty
  | id :: ids =>
    if d < p.count ∧ id = f.id ∧ id ∉ ids then
      .ok { p with ready := fun i => if i = d then ids else p.ready i }
    else .error .badDomain

def wakeFiber (p : DomainPool) (d : Nat) (f : Fiber) : Except EffectError DomainPool :=
  if d < p.count ∧ f.id ∉ p.ready d then
    .ok { p with ready := fun i => if i = d then f.id :: p.ready d else p.ready i }
  else .error .badDomain

inductive DomainOp where
  | park (d : Nat) (f : Fiber)
  | wake (d : Nat) (f : Fiber)
  | alloc (d : Nat)
  | switchFiber (d : Nat)
  | send (src dst : Nat) (h : UInt64)
  | recv (dst : Nat)
  | broadcast (src : Nat) (h : UInt64)
  | drop (d : Nat) (h : UInt64)
  | drain (d budget : Nat)

def domainStep (p : DomainPool) : DomainOp → Except EffectError DomainPool
  | .park d f => parkFiber p d f
  | .wake d f => wakeFiber p d f
  | .alloc d => domainAlloc p d
  | .send src dst h => domainSendLinear p src dst h
  | .recv dst => domainRecvLinear p dst
  | .broadcast d h => domainBroadcastFrozen p d h
  | .drop d h => domainDrop p d h
  | .drain d n => domainDrain p d n
  | .switchFiber d =>
    if d ≥ p.count then .error .badDomain else
    match p.ready d with
    | [] => .error .empty
    | f :: fs => .ok { p with ready := fun i => if i = d then fs ++ [f] else p.ready i }

def domainRun (p : DomainPool) : List DomainOp → Except EffectError DomainPool
  | [] => .ok p
  | op :: rest =>
    match domainStep p op with
    | .error e => .error e
    | .ok q => domainRun q rest

/-- No successful fork can duplicate a word currently borrowable as
    mutable, on any domain, even if it occurs only in a saved caller. -/
theorem cloneMultiShotCow_excludes_mutable {p : DomainPool} {s t : ContStore}
    {k a b : ContHandle} {c : Capture} {d : Nat} {h v : UInt64}
    (live : readCont s k = .ok c) (ok : cloneMultiShotCow p s k = .ok (t, a, b))
    (borrow : borrowMutable p d h = .ok v) : h ∉ c.fiber.savedWords := by
  simp only [cloneMultiShotCow, live] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i safe
  unfold borrowMutable at borrow
  split at borrow <;> try contradiction
  rename_i valid
  split at borrow <;> try contradiction
  split at borrow <;> try contradiction
  rename_i owned
  intro mem
  apply safe
  refine List.any_eq_true.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩
  exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨h, owned, by simp [mem]⟩))

private def sampleHandleFiber : Fiber :=
  { sampleFiber 1 sampleUser with top := { sampleFrame 42 with snap.regs := #[128, 0, 0] } }

/-- #tooth A domain-zero mutable buffer cannot appear in both children.
    The same capture becomes shareable after frozen publication. -/
theorem tooth_clone_mutable_refused :
    (do
      let p ← domainAlloc samplePool 0
      let (s, d) ← performEffect #[] sampleHandleFiber sampleUser 0
      cloneMultiShotCow p s d.key) = .error .mutableCapture ∧
    (do
      let p ← domainRun samplePool [.alloc 0, .broadcast 0 128]
      let (s, d) ← performEffect #[] sampleHandleFiber sampleUser 0
      let (s, a, b) ← cloneMultiShotCow p s d.key
      let (s, l) ← resumeOneShot s a 1
      let (_, r) ← resumeOneShot s b 2
      return (l.top.read 0, r.top.read 0, readFrozen p 0 128)) =
      .ok (some 128, some 128, some (128, packObjHdr 0 arrayObjTag 0)) := ⟨rfl, rfl⟩

/-- #tooth A delta written after suspension must participate in the guard. -/
theorem tooth_clone_delta_refused :
    (do
      let p ← domainAlloc samplePool 0
      let (s, d) ← sampleCapture
      let s ← writeLocal s d.key 2 128
      cloneMultiShotCow p s d.key) = .error .mutableCapture := rfl

/-- #tooth An in-flight handle in the high half of a saved caller register
    cannot become two borrows when its receiver dequeues it. -/
theorem tooth_clone_saved_caller_refused :
    (do
      let p ← domainRun samplePool [.alloc 0, .send 0 1 128]
      let caller : CallFrame := ⟨0, 0, 1, 0, #[0], #[128]⟩
      let f := { sampleFiber 1 sampleUser with
        frames := #[{ sampleFrame 8 with callers := [caller] }, sampleFrame 9] }
      let (s, d) ← performEffect #[] f sampleUser 0
      cloneMultiShotCow p s d.key) = .error .mutableCapture := rfl

#trjitt_verify_axioms tooth_clone_saved_caller_refused
#trjitt_verify_axioms cloneMultiShotCow_excludes_mutable
#trjitt_verify_axioms tooth_clone_mutable_refused
#trjitt_verify_axioms tooth_clone_delta_refused

def sampleTransfer := domainRun samplePool [.alloc 0, .send 0 1 128]

def sampleDomainOps : List DomainOp :=
  [.alloc 0, .alloc 0, .alloc 1, .switchFiber 0, .send 0 1 128, .send 0 1 136,
   .recv 1, .recv 1, .broadcast 1 136, .drop 1 4294967424, .drain 1 1]

theorem sampleDomainOps_eval :
    (do
      let p ← domainRun samplePool sampleDomainOps
      let h ← borrowMutable p 1 128
      return (h, p.ready 0, (p.domain 1).dropQueue, readFrozen p 0 136, readFrozen p 1 136)) =
    .ok (128, [3, 1], [], some (136, packObjHdr 0 arrayObjTag 0),
                          some (136, packObjHdr 0 arrayObjTag 0)) := rfl

/-- #tooth. Even before the receive the sender has lost its borrow. -/
theorem tooth_use_after_linear_send_refused :
    (do
      let p ← sampleTransfer
      borrowMutable p 0 128) = .error .notOwned := rfl

/-- #tooth. The recipient also has to wait for the dequeue. -/
theorem tooth_inflight_borrow_refused :
    (do
      let p ← sampleTransfer
      borrowMutable p 1 128) = .error .notOwned := rfl

/-- #tooth. Publication removes the original writer too. -/
theorem tooth_mutate_frozen_shared_handle_refused :
    (do
      let p ← domainRun samplePool [.alloc 0, .broadcast 0 128]
      borrowMutable p 0 128) = .error .readOnly := rfl

/-- #tooth. A second dequeue cannot manufacture another owner. -/
theorem tooth_replayed_recv_refused :
    domainRun samplePool [.alloc 0, .send 0 1 128, .recv 1, .recv 1] = .error .empty := rfl

/-- #tooth. A full local drop queue applies backpressure. -/
theorem tooth_drop_overflow_refused :
    domainRun samplePool [.alloc 0, .alloc 0, .drop 0 128, .drop 0 136] = .error .full := rfl

/-- #tooth. A full inbox refuses the next publication before ownership changes. -/
theorem tooth_channel_full_refused :
    domainRun { samplePool with inbox := fun _ => { capacity := 1 } }
      [.alloc 0, .alloc 0, .send 0 1 128, .send 0 1 136] = .error .full := rfl

/-- #tooth. Even a different recipient cannot receive the same handle twice. -/
theorem tooth_duplicate_send_refused :
    domainRun (DomainPool.init 3 1 (fun _ => []))
      [.alloc 0, .send 0 1 128, .send 0 2 128] = .error .notOwned := rfl

/-- #tooth. Crossing a region boundary cannot mint another core's offset. -/
theorem tooth_bump_overflow_refused :
    domainAlloc { samplePool with ledger.next := fun _ => ArenaLedger.region } 0 =
      .error .exhausted := rfl

/-- #tooth. A zero work budget leaves the local queue full. -/
theorem tooth_drop_budget_enforced :
    domainRun samplePool [.alloc 0, .alloc 0, .drop 0 128, .drain 0 0, .drop 0 136] =
      .error .full := rfl

#trjitt_verify_axioms tooth_channel_full_refused
#trjitt_verify_axioms tooth_duplicate_send_refused
#trjitt_verify_axioms tooth_bump_overflow_refused
#trjitt_verify_axioms tooth_drop_budget_enforced
#trjitt_verify_axioms sampleDomainOps_eval
#trjitt_verify_axioms tooth_use_after_linear_send_refused
#trjitt_verify_axioms tooth_inflight_borrow_refused
#trjitt_verify_axioms tooth_mutate_frozen_shared_handle_refused
#trjitt_verify_axioms tooth_replayed_recv_refused
#trjitt_verify_axioms tooth_drop_overflow_refused

namespace ArenaLedger

/-- The origin counter never goes backwards, even when a drop is drained.
This is the part that lets allocation use only the local bump pointer. -/
def Issued (l : ArenaLedger) (h : UInt64) : Prop :=
  h.toNat % region < l.next (h.toNat / region)

structure Safe (l : ArenaLedger) : Prop where
  unique : ∀ a b h, h ∈ l.slots a → h ∈ l.slots b → a = b
  nodup : ∀ a, (l.slots a).Nodup
  issued : ∀ a h, h ∈ l.slots a → l.Issued h
  bounded : ∀ d, (l.slots (.dropping d)).length ≤ l.dropLimit

theorem Safe.shrink {l : ArenaLedger} (safe : l.Safe) (a : Place) (xs : List UInt64)
    (sub : xs.Sublist (l.slots a)) : (l.put a xs).Safe := by
  have small (b : Place) : ((l.put a xs).slots b).Sublist (l.slots b) := by
    by_cases eq : b = a
    · subst b
      simpa [put] using sub
    · simp [put, eq]
  exact ⟨fun b c h hb hc => safe.unique b c h ((small b).subset hb) ((small c).subset hc),
    fun b => List.Nodup.sublist (small b) (safe.nodup b),
    fun b h hb => safe.issued b h ((small b).subset hb),
    fun d => Nat.le_trans (small _).length_le (safe.bounded d)⟩

theorem Safe.insert {l : ArenaLedger} (safe : l.Safe) (a : Place) (h : UInt64)
    (issued : l.Issued h) (fresh : ∀ b, h ∉ l.slots b)
    (room : ∀ d, a = .dropping d → (l.slots a).length < l.dropLimit) :
    (l.insert a h).Safe := by
  have origin (b : Place) (x : UInt64) (hx : x ∈ (l.insert a h).slots b) :
      (b = a ∧ x = h) ∨ x ∈ l.slots b := by
    by_cases eq : b = a
    · subst b
      simpa [ArenaLedger.insert, put] using hx
    · exact Or.inr (by simpa [ArenaLedger.insert, put, eq] using hx)
  constructor
  · intro b c x hb hc
    rcases origin b x hb with ⟨rfl, rfl⟩ | old
    · rcases origin c x hc with ⟨rfl, _⟩ | other
      · rfl
      · exact False.elim (fresh c other)
    · rcases origin c x hc with ⟨_, rfl⟩ | other
      · exact False.elim (fresh b old)
      · exact safe.unique b c x old other
  · intro b
    by_cases eq : b = a
    · subst b
      simp [ArenaLedger.insert, put, fresh, safe.nodup]
    · simpa [ArenaLedger.insert, put, eq] using safe.nodup b
  · intro b x hx
    rcases origin b x hx with ⟨_, rfl⟩ | old
    · exact issued
    · exact safe.issued b x old
  · intro d
    by_cases eq : .dropping d = a
    · subst a
      simpa [ArenaLedger.insert, put, Nat.lt_iff_add_one_le] using room d rfl
    · simpa [ArenaLedger.insert, put, eq] using safe.bounded d

theorem Safe.move {l t : ArenaLedger} (safe : l.Safe) {a b : Place} {h : UInt64}
    (ok : l.move a b h = .ok t) : t.Safe := by
  unfold ArenaLedger.move at ok
  split at ok <;> try contradiction
  rename_i mem
  have safeCut : (l.remove a h).Safe := safe.shrink a _ List.erase_sublist
  have fresh (c : Place) : h ∉ (l.remove a h).slots c := by
    by_cases eq : c = a
    · subst c
      simpa [remove, put] using (safe.nodup a).not_mem_erase (a := h)
    · simp only [remove, put, eq, ↓reduceIte]
      exact fun hc => eq (safe.unique c a h hc mem)
  have add := safeCut.insert b h (safe.issued a h mem) fresh
  cases b with
  | dropping d =>
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i room
    rw [← Except.ok.inj ok]
    apply add
    intro i hi
    cases hi
    exact room
  | _ =>
    rw [← Except.ok.inj ok]
    apply add
    intro i hi
    contradiction

theorem Safe.allocate {l t : ArenaLedger} (safe : l.Safe) {d : Nat}
    (ok : l.allocate d = .ok t) : t.Safe := by
  unfold ArenaLedger.allocate at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i test
  have next : (l.advance d).Safe := by
    refine ⟨safe.unique, safe.nodup, ?_, safe.bounded⟩
    intro a h mem
    have old := safe.issued a h mem
    unfold Issued at old ⊢
    simp only [advance]
    split <;> omega
  rw [← Except.ok.inj ok]
  apply next.insert
  · simp [Issued, advance, test.1, test.2]
  · intro a mem
    have old := safe.issued a _ mem
    unfold Issued at old
    rw [test.1, test.2] at old
    exact Nat.lt_irrefl _ old
  · intro i hi
    contradiction

theorem Safe.drain {l : ArenaLedger} (safe : l.Safe) (d n : Nat) :
    (l.drain d n).Safe :=
  safe.shrink _ _ (List.drop_sublist _ _)

#trjitt_verify_axioms Safe.shrink
#trjitt_verify_axioms Safe.insert
#trjitt_verify_axioms Safe.move
#trjitt_verify_axioms Safe.allocate
#trjitt_verify_axioms Safe.drain

end ArenaLedger

def DisjointOwned (p : DomainPool) : Prop :=
  (∀ i j h, i ≠ j → h ∈ (p.domain i).ownedHandles → h ∉ (p.domain j).ownedHandles) ∧
  (∀ i h, h ∈ (p.domain i).ownedHandles → ¬p.inFlight h) ∧
  (∀ i h, h ∈ (p.domain i).ownedHandles → h ∉ p.ledger.slots .frozen)

theorem ledger_disjoint_owned {p : DomainPool} (safe : p.ledger.Safe) : DisjointOwned p := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h ne hi hj
    exact ne (Place.owned.inj (safe.unique (.owned i) (.owned j) h hi hj))
  · rintro i h hi ⟨d, k, flight⟩
    have bad := safe.unique (.owned i) (.transit d k) h hi flight
    contradiction
  · intro i h hi frozen
    have bad := safe.unique (.owned i) .frozen h hi frozen
    contradiction

theorem domainInit_safe (n limit : Nat) (qs : Nat → List FiberId) :
    (DomainPool.init n limit qs).ledger.Safe := by
  constructor <;> simp [DomainPool.init]

theorem domainStep_safe {p q : DomainPool} {op : DomainOp} (safe : p.ledger.Safe)
    (ok : domainStep p op = .ok q) : q.ledger.Safe := by
  cases op <;>
    simp only [domainStep, domainAlloc, domainSendLinear, domainRecvLinear, domainBroadcastFrozen,
      domainDrop, domainDrain, parkFiber, wakeFiber] at ok <;>
    repeat' first | contradiction | split at ok
  all_goals
    rw [← Except.ok.inj ok]
    first
    | exact safe
    | exact safe.drain _ _
    | exact safe.allocate (by assumption)
    | exact safe.move (by assumption)

/-- A successful step preserves the global invariant, including queue cells,
pending local reclamation and read-only publications. -/
theorem domainStep_preserves_disjoint_owned {p q : DomainPool} {op : DomainOp}
    (safe : p.ledger.Safe) (ok : domainStep p op = .ok q) :
    q.ledger.Safe ∧ DisjointOwned q := by
  have post := domainStep_safe safe ok
  exact ⟨post, ledger_disjoint_owned post⟩

theorem domainRun_preserves_disjoint_owned {p q : DomainPool} {ops : List DomainOp}
    (safe : p.ledger.Safe) (ok : domainRun p ops = .ok q) :
    q.ledger.Safe ∧ DisjointOwned q := by
  induction ops generalizing p with
  | nil =>
    simp only [domainRun, Except.ok.injEq] at ok
    subst q
    exact ⟨safe, ledger_disjoint_owned safe⟩
  | cons op rest ih =>
    simp only [domainRun] at ok
    split at ok <;> try contradiction
    rename_i t step
    exact ih (domainStep_safe safe step) ok

/-- Neither local bump allocation nor bounded reclamation changes any
other core, its runnable fibers, or any channel cursor. -/
theorem local_work_isolated {p q : DomainPool} {i j budget : Nat} (ne : j ≠ i)
    (ok : domainAlloc p i = .ok q ∨ domainDrain p i budget = .ok q) :
    q.domain j = p.domain j ∧ q.inbox = p.inbox := by
  rcases ok with alloc | drain
  · unfold domainAlloc at alloc
    split at alloc <;> try contradiction
    split at alloc <;> try contradiction
    rename_i l hl
    unfold ArenaLedger.allocate at hl
    dsimp only at hl
    split at hl <;> try contradiction
    rw [← Except.ok.inj alloc, ← Except.ok.inj hl]
    simp [DomainPool.domain, ArenaLedger.insert, ArenaLedger.put, ArenaLedger.advance, ne]
  · unfold domainDrain at drain
    split at drain <;> try contradiction
    rw [← Except.ok.inj drain]
    simp [DomainPool.domain, ArenaLedger.drain, ArenaLedger.put, ne]

#trjitt_verify_axioms ledger_disjoint_owned
#trjitt_verify_axioms domainInit_safe
#trjitt_verify_axioms domainStep_safe
#trjitt_verify_axioms domainStep_preserves_disjoint_owned
#trjitt_verify_axioms domainRun_preserves_disjoint_owned
#trjitt_verify_axioms local_work_isolated

theorem domainDrain_budget {p q : DomainPool} {d n : Nat} (ok : domainDrain p d n = .ok q) :
    (p.domain d).dropQueue.length - (q.domain d).dropQueue.length =
      min n (p.domain d).dropQueue.length := by
  unfold domainDrain at ok
  split at ok <;> try contradiction
  rw [← Except.ok.inj ok]
  simp [DomainPool.domain, ArenaLedger.drain, ArenaLedger.put]
  omega

#trjitt_verify_axioms domainDrain_budget

theorem ArenaLedger.move_destination {l t : ArenaLedger} {a b : Place} {h : UInt64}
    (ok : l.move a b h = .ok t) : h ∈ t.slots b := by
  unfold move at ok
  split at ok <;> try contradiction
  cases b <;> simp only at ok
  all_goals
    try split at ok <;> try contradiction
  all_goals
    rw [← Except.ok.inj ok]
    simp [ArenaLedger.insert, ArenaLedger.put]

theorem domainSendLinear_exclusive {p q : DomainPool} {i j : Nat} {h : UInt64}
    (safe : p.ledger.Safe) (ok : domainSendLinear p i j h = .ok q) :
    q.inFlight h ∧ ∀ d, h ∉ (q.domain d).ownedHandles := by
  have post := domainStep_safe (op := .send i j h) safe ok
  have flight : q.inFlight h := by
    unfold domainSendLinear at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i l step
    rw [← Except.ok.inj ok]
    exact ⟨j, _, ArenaLedger.move_destination step⟩
  exact ⟨flight, fun d mem => (ledger_disjoint_owned post).2.1 d h mem flight⟩

theorem domainRecvLinear_exclusive {p q : DomainPool} {j : Nat} {h : UInt64}
    (safe : p.ledger.Safe) (front : p.peek j = some h) (ok : domainRecvLinear p j = .ok q) :
    h ∈ (q.domain j).ownedHandles ∧ ¬q.inFlight h ∧
    ∀ i, i ≠ j → h ∉ (q.domain i).ownedHandles := by
  have post := domainStep_safe (op := .recv j) safe ok
  have owned : h ∈ (q.domain j).ownedHandles := by
    simp only [domainRecvLinear, front] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i l step
    rw [← Except.ok.inj ok]
    exact ArenaLedger.move_destination step
  have disj := ledger_disjoint_owned post
  exact ⟨owned, disj.2.1 j h owned, fun i ne => disj.1 j i h (Ne.symm ne) owned⟩

theorem domainBroadcastFrozen_read_only {p q : DomainPool} {src : Nat} {h : UInt64}
    (ok : domainBroadcastFrozen p src h = .ok q) (d : Nat) (valid : d < q.count) :
    (∃ hdr, readFrozen q d h = some (h, hdr) ∧ unpackObjRc hdr = 0) ∧
    borrowMutable q d h = .error .readOnly := by
  have frozen : h ∈ q.ledger.slots .frozen := by
    unfold domainBroadcastFrozen at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i l step
    rw [← Except.ok.inj ok]
    exact ArenaLedger.move_destination step
  exact ⟨⟨_, by simp [readFrozen, valid, frozen], (unpack_packObjHdr 0 arrayObjTag 0).1⟩,
    by simp [borrowMutable, Nat.not_le_of_gt valid, frozen]⟩

#trjitt_verify_axioms ArenaLedger.move_destination
#trjitt_verify_axioms domainSendLinear_exclusive
#trjitt_verify_axioms domainRecvLinear_exclusive
#trjitt_verify_axioms domainBroadcastFrozen_read_only

/-! ## Non-moving host submissions -/

abbrev CapRights := UInt8

inductive SysOp where
  | sysReadSlice | sysWriteSlice | sysTimerWake (deadline : UInt64)
  deriving DecidableEq

/-- The rights are relative to the registered memory. A read from the OS
writes into the buffer, and a write to the OS reads from it. -/
def SysOp.required : SysOp → CapRights
  | .sysReadSlice => rightInvoke ||| rightWriteLayout
  | .sysWriteSlice => rightInvoke ||| rightRead
  | .sysTimerWake _ => rightInvoke

structure SysIoRequest where
  op : SysOp
  cap : CapHandle
  offset : UInt64
  len : UInt64

/-- The registration is trusted host state. An attenuated request must
identify this particular row and generation, even if other rows are live. -/
structure IoPort where
  bank : MembraneBank
  rows : SoaSceneArena
  grant : CapHandle
  view : ArenaView
  bankValid : bank.wf = true

/-- Validate the entire membrane table at registration. Each individual
submission still tests the current ancestor mask against the revocation bits. -/
def IoPort.register (bank : MembraneBank) (rows : SoaSceneArena) (grant : CapHandle)
    (view : ArenaView) : Except EffectError IoPort :=
  if valid : bank.wf = true then .ok ⟨bank, rows, grant, view, valid⟩
  else .error .invalidBank

structure SysIoSubmission where
  request : SysIoRequest
  address : UInt64
  pinnedGen : UInt16
  key : ContHandle

/-- The ring owns the registered view. Only descriptors enter the bounded
FIFO. A pending generation cannot be recycled through rebind. -/
structure SysRing where
  port : IoPort
  store : ContStore
  entries : Array (Option SysIoSubmission)
  head : Nat := 0
  tail : Nat := 0

def SysRing.rebind (s : SysRing) (port : IoPort) : Except EffectError SysRing :=
  if s.head = s.tail then .ok { s with port } else .error .pinned

def IoPort.authorize (p : IoPort) (r : SysIoRequest) : Except EffectError Unit :=
  if r.cap.arena ≠ p.grant.arena ∨ r.cap.row ≠ p.grant.row then .error (.cap .wrongArena) else
  if r.cap.gen ≠ p.grant.gen then .error (.cap .staleGeneration) else
  if CapHandle.attenuatesRights r.cap.rights p.grant.rights ≠ true then
    .error (.cap .insufficientRights)
  else
    match validateCapAccess p.bank p.rows r.op.required r.cap.pack with
    | .error e => .error (.cap e)
    | .ok _ => .ok ()

/-- Reject offsets that alias through masking. Compute ends as naturals
so that wrapping lengths cannot pass. Timers borrow an empty range. -/
def sliceValid (v : ArenaView) (r : SysIoRequest) : Bool :=
  v.wf && v.maskedOff r.offset 0 == r.offset.toNat &&
  decide (r.offset.toNat + r.len.toNat ≤ v.byteLen.toNat) &&
  decide (v.basePtr.toNat + v.byteLen.toNat ≤ 2^64) &&
  match r.op with
  | .sysTimerWake _ => r.offset == 0 && r.len == 0
  | _ => r.len != 0

def submitSysEffect (s : SysRing) (f : Fiber) (r : SysIoRequest) :
    Except EffectError (SysRing × SysIoSubmission) :=
  if s.head > s.tail ∨ s.tail - s.head ≥ s.entries.size then .error .full else
  match s.port.authorize r with
  | .error e => .error e
  | .ok _ =>
    if sliceValid s.port.view r then
      match performEffect s.store f .ioSubmit s.tail.toUInt64 (some { op := .ioSubmit }) with
      | .error e => .error e
      | .ok (store, d) =>
        let v := s.port.view
        let ptr := (v.basePtr.toNat + v.maskedOff r.offset 0).toUInt64
        let sub : SysIoSubmission := ⟨r, ptr, s.port.grant.gen, d.key⟩
        .ok ({ s with store, tail := s.tail + 1
                      entries := s.entries.setIfInBounds (s.tail % s.entries.size) (some sub) }, sub)
    else .error .badSlice

def SysIoSubmission.accepts (sub : SysIoSubmission) (result : UInt64) : Bool :=
  match sub.request.op with
  | .sysTimerWake deadline => deadline ≤ result
  | _ => result ≤ sub.request.len

def completeSysEffect (s : SysRing) (k : ContHandle) (result : UInt64) :
    Except EffectError (SysRing × Fiber) :=
  if s.head ≥ s.tail then .error .empty else
  let i := s.head % s.entries.size
  match s.entries[i]? with
  | some (some sub) =>
    if k ≠ sub.key ∨ sub.pinnedGen ≠ s.port.grant.gen ∨ sub.accepts result ≠ true then
      .error .badCompletion
    else
      match resumeCore true s.store k result with
      | .error e => .error e
      | .ok (store, f) =>
        .ok ({ s with store, head := s.head + 1, entries := s.entries.setIfInBounds i none }, f)
  | _ => .error .badCompletion

def sampleGrant : CapHandle :=
  ⟨3, rightInvoke ||| rightRead ||| rightWriteLayout, 5, 1⟩

def samplePort : IoPort :=
  { bank := (MembraneBank.init64.deriveChild 2 1 0).getD MembraneBank.init64
    rows := sampleSoa1, grant := sampleGrant, view := sampleArena0, bankValid := rfl }

def sampleRing : SysRing := ⟨samplePort, #[], #[none, none], 0, 0⟩

def sampleWrite : SysIoRequest :=
  ⟨.sysWriteSlice, { sampleGrant with rights := rightInvoke ||| rightRead }, 8, 8⟩

def sampleWriter := sampleFiber 2 .ioSubmit

def samplePending := submitSysEffect sampleRing sampleWriter sampleWrite

set_option maxRecDepth 8192 in
theorem sampleHostRoundTrip :
    (do
      let (s, sub) ← samplePending
      let (s, f) ← completeSysEffect s sub.key 8
      let (s, timer) ← submitSysEffect s f ⟨.sysTimerWake 1000, sampleGrant, 0, 0⟩
      let (s, f) ← completeSysEffect s timer.key 1003
      let (s, read) ← submitSysEffect s f ⟨.sysReadSlice, sampleGrant, 16, 16⟩
      let (s, f) ← completeSysEffect s read.key 12
      return (sub.address, sub.pinnedGen, s.head, s.tail, f.top.read 1)) =
      .ok (65544, 5, 3, 3, some 12) := rfl

/-- #tooth. An empty mask table cannot be registered as an authority. -/
theorem tooth_invalid_bank_refused :
    IoPort.register ⟨#[], 0⟩ sampleSoa1 sampleGrant sampleArena0 = .error .invalidBank := rfl

#trjitt_verify_axioms tooth_invalid_bank_refused

/-- #tooth. Revoke the parent of the row's membrane. -/
theorem tooth_revoked_membrane_refused :
    submitSysEffect { sampleRing with port := { samplePort with bank := samplePort.bank.revoke 1, bankValid := rfl } }
      sampleWriter sampleWrite = .error (.cap .membraneRevoked) := rfl

/-- #tooth. The backing guard tail is outside the logical slice. -/
theorem tooth_out_of_slice_length_refused :
    submitSysEffect sampleRing sampleWriter { sampleWrite with len := 25 } = .error .badSlice := rfl

/-- #tooth. Masking 40 to 8 must not turn an invalid offset into a valid request. -/
theorem tooth_mask_alias_refused :
    submitSysEffect sampleRing sampleWriter { sampleWrite with offset := 40 } = .error .badSlice := rfl

/-- #tooth. The write-to-host grant cannot authorize a write into the arena. -/
theorem tooth_missing_buffer_right_refused :
    submitSysEffect sampleRing sampleWriter { sampleWrite with op := .sysReadSlice } =
      .error (.cap .insufficientRights) := rfl

/-- #tooth. The host cannot replace a pinned arena. -/
theorem tooth_pinned_rebind_refused :
    (do
      let (s, _) ← samplePending
      s.rebind samplePort) = .error .pinned := rfl

/-- #tooth. A normal handler cannot forge a host completion. -/
theorem tooth_early_wakeup_refused :
    (do
      let (s, sub) ← samplePending
      resumeOneShot s.store sub.key 8) = .error .awaitingHost := rfl

/-- #tooth. A completion must match the entire handle. -/
theorem tooth_stale_completion_refused :
    (do
      let (s, sub) ← samplePending
      completeSysEffect s { sub.key with gen := 9 } 8) = .error .badCompletion := rfl

/-- #tooth. A wrapped address cannot be handed off to the host. -/
theorem tooth_wrapped_host_address_refused :
    sliceValid { sampleArena0 with basePtr := 0xFFFFFFFFFFFFFFF8 } sampleWrite = false := rfl

/-- #tooth. A retired row invalidates the registered generation. -/
theorem tooth_recycled_row_refused :
    submitSysEffect { sampleRing with port.rows := samplePort.rows.recycleRow 1 }
      sampleWriter sampleWrite = .error (.cap .staleGeneration) := rfl

/-- #tooth. A pending syscall cannot be forked into two completions. -/
theorem tooth_clone_pending_host_refused :
    (do
      let (s, sub) ← samplePending
      cloneMultiShotCow samplePool s.store sub.key) = .error .awaitingHost := rfl

/-- #tooth. The host cannot report more bytes than authorized. -/
theorem tooth_oversize_completion_refused :
    (do
      let (s, sub) ← samplePending
      completeSysEffect s sub.key 9) = .error .badCompletion := rfl

/-- #tooth. A completion is consumed exactly once, including across ring wrap. -/
theorem tooth_completion_replay_refused :
    (do
      let (s, sub) ← submitSysEffect { sampleRing with entries := #[none] } sampleWriter sampleWrite
      let (s, f) ← completeSysEffect s sub.key 8
      let (s, _) ← submitSysEffect s f sampleWrite
      completeSysEffect s sub.key 8) = .error .badCompletion := rfl

#trjitt_verify_axioms tooth_wrapped_host_address_refused
#trjitt_verify_axioms tooth_recycled_row_refused
#trjitt_verify_axioms tooth_clone_pending_host_refused
#trjitt_verify_axioms tooth_oversize_completion_refused
#trjitt_verify_axioms tooth_completion_replay_refused
#trjitt_verify_axioms sampleHostRoundTrip
#trjitt_verify_axioms tooth_revoked_membrane_refused
#trjitt_verify_axioms tooth_out_of_slice_length_refused
#trjitt_verify_axioms tooth_mask_alias_refused
#trjitt_verify_axioms tooth_missing_buffer_right_refused
#trjitt_verify_axioms tooth_pinned_rebind_refused
#trjitt_verify_axioms tooth_early_wakeup_refused
#trjitt_verify_axioms tooth_stale_completion_refused

def LiveIoCap (p : IoPort) (r : SysIoRequest) : Prop :=
  p.bank.wf = true ∧ r.cap.arena = p.grant.arena ∧ r.cap.row = p.grant.row ∧
  r.cap.gen = p.grant.gen ∧ CapHandle.attenuatesRights r.cap.rights p.grant.rights = true ∧
  r.cap.arena = p.rows.arenaId ∧ (r.cap.rights &&& r.op.required) = r.op.required ∧
  p.rows.gen_u16[r.cap.row.toNat]? = some r.cap.gen ∧
  ∃ flags mid ancestors,
    p.rows.flags_dirty_u32[r.cap.row.toNat]? = some flags ∧ (flags &&& liveRowBit) ≠ 0 ∧
    p.rows.membrane_u8[r.cap.row.toNat]? = some mid ∧
    p.bank.ancMask[mid.toNat]? = some ancestors ∧ (ancestors &&& p.bank.revokedMask) = 0

theorem IoPort.authorize_sound {p : IoPort} {r : SysIoRequest}
    (ok : p.authorize r = .ok ()) : LiveIoCap p r := by
  unfold authorize at ok
  split at ok <;> try contradiction
  rename_i pair
  split at ok <;> try contradiction
  rename_i gen
  split at ok <;> try contradiction
  rename_i grant
  split at ok <;> try contradiction
  rename_i row cap
  simp at pair gen grant
  refine ⟨p.bankValid, pair.1, pair.2, gen, grant, ?_⟩
  simp only [validateCapAccess, CapHandle.unpack_pack] at cap
  split at cap <;> try contradiction
  rename_i arena
  split at cap <;> try contradiction
  rename_i rights
  split at cap <;> try contradiction
  rename_i bounds
  split at cap <;> try contradiction
  rename_i live
  split at cap <;> try contradiction
  rename_i flags
  split at cap <;> try contradiction
  rename_i mid
  split at cap <;> try contradiction
  rename_i mask
  simp only [bne_iff_ne, beq_iff_eq, Decidable.not_not] at arena rights live flags mask
  exact ⟨arena, rights, (Array.getElem?_eq_getElem bounds.1).trans (congrArg some live),
    _, _, _, Array.getElem?_eq_getElem bounds.2.1, flags,
    Array.getElem?_eq_getElem bounds.2.2, Array.getElem?_eq_getElem mid, mask⟩

def SpatialSlice (v : ArenaView) (r : SysIoRequest) (ptr : UInt64) : Prop :=
  v.wf = true ∧ v.maskedOff r.offset 0 = r.offset.toNat ∧
  ptr.toNat = v.basePtr.toNat + r.offset.toNat ∧
  v.basePtr.toNat ≤ ptr.toNat ∧
  ptr.toNat + r.len.toNat ≤ v.basePtr.toNat + v.byteLen.toNat ∧
  ptr.toNat + r.len.toNat ≤ 2^64 ∧
  ∀ i, i < r.len.toNat →
    v.basePtr.toNat ≤ ptr.toNat + i ∧ ptr.toNat + i < v.basePtr.toNat + v.byteLen.toNat ∧
    v.maskedOff r.offset 0 + i < v.bytes.size

theorem sliceValid_sound {v : ArenaView} {r : SysIoRequest} (ok : sliceValid v r = true) :
    SpatialSlice v r (v.basePtr.toNat + v.maskedOff r.offset 0).toUInt64 := by
  simp only [sliceValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨wf, mask⟩, len⟩, limit⟩, kind⟩
  have ptrLt : v.basePtr.toNat + r.offset.toNat < 2^64 := by
    have base := v.basePtr.toNat_lt
    cases e : r.op <;> simp [e] at kind
    · have nonzero : r.len.toNat ≠ 0 := fun h => kind (UInt64.toNat_inj.mp h)
      omega
    · have nonzero : r.len.toNat ≠ 0 := fun h => kind (UInt64.toNat_inj.mp h)
      omega
    · rw [kind.1]
      exact base
  have eq : (v.basePtr.toNat + v.maskedOff r.offset 0).toUInt64.toNat =
      v.basePtr.toNat + r.offset.toNat := by
    rw [mask]
    exact Nat.mod_eq_of_lt ptrLt
  refine ⟨wf, mask, eq, by omega, by omega, by omega, ?_⟩
  intro i hi
  simp only [ArenaView.wf, Bool.and_eq_true, decide_eq_true_eq] at wf
  have guard := wf.1.2
  have logical := wf.2
  omega

theorem performEffect_live {s t : ContStore} {f : Fiber} {op : EffectOp} {arg : UInt64}
    {expected : Option EffectSig} {d : Dispatch}
    (ok : performEffect s f op arg expected = .ok (t, d)) :
    d.key.contId = s.size ∧ d.key.gen = f.gen ∧
    ∃ p, readCont t d.key = .ok ⟨f, p, op⟩ ∧ p.clause = d.clause ∧
      p.clause.signature.op = op ∧ p.clause.signature = expected.getD p.clause.signature ∧
      f.frames[p.boundary]? = some d.handlerFrame ∧
      d.outer = ⟨f.frames, p.boundary⟩ := by
  unfold performEffect at ok
  split at ok <;> try contradiction
  rename_i p ps _
  split at ok <;> try contradiction
  rename_i sig
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i frame lookup
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  rcases ok with ⟨rfl, rfl⟩
  simp only [not_or] at sig
  refine ⟨rfl, rfl, p, ?_, rfl, Decidable.byContradiction sig.1,
    Decidable.byContradiction sig.2, lookup, rfl⟩
  simp only [readCont, Array.getElem?_push, ↓reduceIte]
  simp

/-- Every accepted descriptor carries the checked request, the exact masked
address and the live generation. Its table entry still owns the caller.
The host view is retained unchanged until the pending queue is drained. -/
theorem submitSysEffect_spatial_and_cap_sound {s t : SysRing} {f : Fiber} {r : SysIoRequest}
    {sub : SysIoSubmission} (ok : submitSysEffect s f r = .ok (t, sub)) :
    sub.request = r ∧ LiveIoCap s.port sub.request ∧
    SpatialSlice s.port.view sub.request sub.address ∧
    sub.pinnedGen = r.cap.gen ∧ t.port = s.port ∧
    t.entries[s.tail % s.entries.size]? = some (some sub) ∧
    (∀ port, t.rebind port = .error .pinned) ∧
    (∃ p, readCont t.store sub.key = .ok ⟨f, p, .ioSubmit⟩) ∧
    (∀ v, resumeOneShot t.store sub.key v = .error .awaitingHost) := by
  unfold submitSysEffect at ok
  split at ok <;> try contradiction
  rename_i room
  split at ok <;> try contradiction
  rename_i token auth
  cases token
  split at ok <;> try contradiction
  rename_i valid
  split at ok <;> try contradiction
  rename_i store d perf
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  rcases ok with ⟨rfl, rfl⟩
  have live := IoPort.authorize_sound auth
  obtain ⟨_, _, p, parked, _⟩ := performEffect_live perf
  have gt : 0 < s.entries.size := by omega
  have pos := Nat.mod_lt s.tail gt
  refine ⟨rfl, live, sliceValid_sound valid, live.2.2.2.1.symm, rfl, ?_, ?_,
    ⟨p, parked⟩, ?_⟩
  · simp only [Array.getElem?_setIfInBounds, pos, ↓reduceIte]
  · intro port
    simp [SysRing.rebind, show s.head ≠ s.tail + 1 by omega]
  · intro v
    simp [resumeOneShot, resumeCore, parked]

#trjitt_verify_axioms IoPort.authorize_sound
#trjitt_verify_axioms sliceValid_sound
#trjitt_verify_axioms performEffect_live
#trjitt_verify_axioms submitSysEffect_spatial_and_cap_sound

/-- A completion advances the FIFO exactly one slot, preserving the view
and consuming the continuation associated with the matching descriptor. -/
theorem completeSysEffect_sound {s t : SysRing} {k : ContHandle} {v : UInt64} {f : Fiber}
    (ok : completeSysEffect s k v = .ok (t, f)) :
    t.head = s.head + 1 ∧ t.tail = s.tail ∧ t.port = s.port ∧
    Spent t.store k ∧ f.top.read f.top.dst = some v ∧
    ∃ sub, s.entries[s.head % s.entries.size]? = some (some sub) ∧
      sub.key = k ∧ sub.pinnedGen = s.port.grant.gen ∧ sub.accepts v = true := by
  unfold completeSysEffect at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i sub slot
  split at ok <;> try contradiction
  rename_i matchesSub
  split at ok <;> try contradiction
  rename_i store resumed resume
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  rcases ok with ⟨rfl, rfl⟩
  simp at matchesSub
  unfold resumeCore at resume
  split at resume <;> try contradiction
  rename_i c live
  split at resume <;> try contradiction
  simp only [Except.ok.injEq, Prod.mk.injEq] at resume
  rcases resume with ⟨rfl, rfl⟩
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp (readCont_live live)
  refine ⟨rfl, rfl, rfl, ?_, ?_, sub, slot, matchesSub.1.symm, matchesSub.2⟩
  · simp [Spent, retireCont, lt]
  · simp [Capture.splice, FiberFrame.read, FiberFrame.write]

#trjitt_verify_axioms completeSysEffect_sound

/-! ## Header fast path

The owning scheduler supplies a private 32-byte arena for the selected
entry. Words 0 through 3 hold continuation id, fiber id, generation and
the consumed bit. Only the success edge writes, and it publishes its
observation after the store. The failure path leaves the header intact.
-/

private def ticketGuard (view : UInt16) : Array SinterSlot :=
    #[.const64 .i64 4 0,
      .const64 .i64 5 1,
      .sliceLoad .w64 true 6 view 4 3 0,
      .sliceLoad .w64 true 7 view 4 3 8,
      .sliceLoad .w64 true 8 view 4 3 16,
      .sliceLoad .w64 true 9 view 4 3 24,
      .cmp .eq false 10 6 0,
      .cmp .eq false 11 7 1,
      .cmp .eq false 12 8 2,
      .cmp .eq false 13 9 4,
      .alu .and64 14 10 11,
      .alu .and64 15 12 13,
      .alu .and64 16 14 15,
      .brCond 16 1 3 0 2 3 0 3]

private def ticketTypes : Array ValTy :=
  #[.i64, .i64, .i64, .tok, .i64, .i64, .i64, .i64, .i64, .i64,
    .i64, .i64, .i64, .i64, .i64, .i64, .i64, .tok, .tok, .tok]

def consumeContProc (exitTok : VReg) : SinterFunc :=
  SinterFunc.ofSlots "mach_resume_consume" 3 .i64 ticketTypes
    #[⟨0, 14, 0, 3, 3⟩, ⟨14, 17, 3, 0, 17⟩, ⟨17, 18, 3, 0, 19⟩]
    (ticketGuard 0 ++ #[.sliceStore .w64 18 0 4 5 17 24,
      .observePt 42 18, .ret .i64 5 exitTok, .ret .i64 4 19]) #[0, 1, 2]

/-- Scheduler-selected view. The first four words are the same ticket as
    consumeContProc. Word 4 carries the request and word 5 the reply.
    At observation 42 the handler can replace the preinstalled reply.
    Only successful consumption publishes a request or an observation. -/
def schedulerViewId : UInt16 := 2

def effectPerform1ShotFunc : SinterFunc :=
  SinterFunc.ofSlots "mach_effect_perform_1shot" 4 .i64 (ticketTypes ++ #[.i64,.tok,.i64])
    #[⟨0, 14, 0, 4, 3⟩, ⟨14, 19, 4, 0, 17⟩, ⟨19, 20, 4, 0, 19⟩]
    (ticketGuard schedulerViewId ++ #[
      .sliceStore .w64 18 schedulerViewId 4 20 17 32,
      .sliceStore .w64 21 schedulerViewId 4 5 18 24,
      .observePt 42 21,
      .sliceLoad .w64 true 22 schedulerViewId 4 21 40,
      .ret .i64 22 21, .ret .i64 4 19]) #[0, 1, 2, 20]

def domainEffectsRuntimeModule : SinterModule :=
  { funcs := #[consumeContProc 18], entryFunc := 0 }

def runConsume (v : ArenaView) (id fiber gen : UInt64) : Option (UInt64 × ArenaView × List ObserveSnap) :=
  match evalModule 20 domainEffectsRuntimeModule [id, fiber, gen] #[v] with
  | some (.returned answer arenas snaps) => some (answer, arenas[0]!, snaps)
  | _ => none

set_option maxRecDepth 8192 in
theorem domainEffectsRuntimeModule_wf : checkModuleWf domainEffectsRuntimeModule = true := rfl

set_option maxRecDepth 8192 in
/-- #tooth. The pre-store token cannot be used to leave the success block. -/
theorem tooth_stale_consume_token_refused :
    checkModuleWf { funcs := #[consumeContProc 17], entryFunc := 0 } = false := rfl

set_option maxRecDepth 8192 in
/-- #tooth. Execute the emitted slab twice, feeding back the updated header. -/
theorem tooth_kernel_double_resume_refused :
    (do
      let (first, v, snaps) ← runConsume sampleArena0 10 20 30
      let (second, t, more) ← runConsume v 10 20 30
      return (first, second, t.readMasked .w64 true 0 24, snaps.map ObserveSnap.obsId, more.length)) =
      some (1, 0, 1, [42], 0) := rfl

set_option maxRecDepth 8192 in
/-- #tooth. A mismatching generation does not consume the slot. -/
theorem tooth_kernel_stale_generation_refused :
    (do
      let (first, v, snaps) ← runConsume sampleArena0 10 20 31
      let (second, _, _) ← runConsume v 10 20 30
      return (first, v.readMasked .w64 true 0 24, snaps.length, second)) =
      some (0, 0, 0, 1) := rfl

#trjitt_verify_axioms domainEffectsRuntimeModule_wf
#trjitt_verify_axioms tooth_stale_consume_token_refused
#trjitt_verify_axioms tooth_kernel_double_resume_refused
#trjitt_verify_axioms tooth_kernel_stale_generation_refused

/-! ## Direct-style round trip across two domains -/

/-- Project the register overlay back into the interpreter at a scheduling
boundary. The hot resume path itself only links the new destination value. -/
def FiberFrame.restore (f : FiberFrame) (arenas : Array ArenaView) : ExecState :=
  let regs := f.writes.foldr (fun (r, v) xs => xs.setIfInBounds r.toNat v) f.snap.regs
  { funcId := f.snap.funcId, blkId := f.snap.blkId, pc := f.snap.pc + 1
    regs, regsHi := f.regsHi, frames := f.callers, arenas, snaps := [f.snap] }

theorem restore_atObserve (s : ExecState) (id : UInt32) (dst : VReg) :
    (FiberFrame.atObserve s id dst).restore s.arenas =
      { s with pc := s.pc + 1, snaps := [⟨id, s.funcId, s.blkId, s.pc, s.regs⟩] } := rfl

#trjitt_verify_axioms restore_atObserve

/-- An entry point for the receiving fiber. At observation 42 the destination
is register 1. The rest of the function adds the reply to the payload. -/
def sampleFinishModule : SinterModule :=
  let fn := SinterFunc.ofSlots "finish_ping" 2 .i64
    #[.i64, .i64, .tok, .i64, .i64] #[⟨0, 4, 0, 2, 2⟩]
    #[.observePt 42 2, .sliceLoad .w64 true 3 0 0 2 0, .alu .add64 4 3 1, .ret .i64 4 2]
    #[0, 1]
  { funcs := #[fn], entryFunc := 0 }

def sampleReceiver : Except EffectError Fiber :=
  let st : ExecState :=
    { funcId := 0, blkId := 0, pc := 0, regs := #[8, 0, 0, 0, 0], frames := [], arenas := #[], snaps := [] }
  match stepState sampleFinishModule st with
  | some (.next s) =>
    match s.snaps with
    | [snap] => .ok { sampleFiber 3 .chanRecv with top := { snap, dst := 1, regsHi := s.regsHi, callers := s.frames } }
    | _ => .error .badDestination
  | _ => .error .badDestination

def Fiber.reply (f : Fiber) : Except EffectError UInt64 :=
  match f.top.read f.top.dst with
  | some v => .ok v
  | none => .error .badDestination

/-- Fiber 1 computes the payload via ANF, then sends its buffer to domain 1.
Fiber 3 parks at the SinterSSA observation while fiber 2 writes the slice to
the host. Completion records the byte count in the returned buffer. Fiber 3
receives it and continues at the instruction following the observation. -/
def sampleTwoDomainEffectPingPong : Except EffectError UInt64 := do
  let sender := sampleFiber 1 sampleUser
  let h := samplePool.ledger.candidate 0
  let p ← domainAlloc samplePool 0
  let (s, asked) ← performEffect #[] sender sampleUser 32
  let p ← domainStep p (.park 0 sender)
  let some answer := asked.clause.run asked.argument 8 | throw .noHandler
  let (s, sender) ← resumeOneShot s asked.key answer
  let p ← domainStep p (.wake 0 sender)
  let h ← borrowMutable p 0 h
  let payload := sampleArena0.writeMasked .w64 8 0 (← sender.reply)
  let p ← domainSendLinear p 0 1 h
  let p ← domainStep p (.switchFiber 0)
  let receiver ← sampleReceiver
  let (s, waiting) ← performEffect s receiver .chanRecv h
  let p ← domainStep p (.park 0 receiver)
  let p ← domainRecvLinear p 1
  let h ← borrowMutable p 1 h
  let ring := { sampleRing with port.view := payload, store := s }
  let (ring, sub) ← submitSysEffect ring sampleWriter sampleWrite
  let p ← domainStep p (.park 1 sampleWriter)
  let (ring, writer) ← completeSysEffect ring sub.key 8
  let p ← domainStep p (.wake 1 writer)
  let pong := ring.port.view.writeMasked .w64 0 0 (← writer.reply)
  let p ← domainSendLinear p 1 0 h
  let p ← domainRecvLinear p 0
  let _ ← borrowMutable p 0 waiting.argument
  let (_, receiver) ← resumeOneShot ring.store waiting.key (pong.readMasked .w64 true 0 0)
  let p ← domainStep p (.wake 0 receiver)
  if (p.ready 0).head? ≠ some receiver.id then throw .badDomain
  match runSteps 3 sampleFinishModule (receiver.top.restore #[pong]) with
  | some (.returned n _ _) => return n
  | _ => throw .badDestination

theorem sampleFinishModule_wf : checkModuleWf sampleFinishModule = true := rfl

set_option maxRecDepth 8192 in
theorem sampleTwoDomainEffectPingPong_eval :
    sampleTwoDomainEffectPingPong = .ok 42 := rfl

/-- #tooth. A different fiber cannot park under the current one's id. -/
theorem tooth_unscheduled_park_refused :
    (do
      let f ← sampleReceiver
      parkFiber samplePool 0 f) = .error .badDomain := rfl

#trjitt_verify_axioms sampleFinishModule_wf
#trjitt_verify_axioms sampleTwoDomainEffectPingPong_eval
#trjitt_verify_axioms tooth_unscheduled_park_refused

end Sinter.Runtime
