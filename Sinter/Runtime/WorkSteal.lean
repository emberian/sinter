/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Allocator
import Sinter.Backend.X64
import Sinter.Object.Elf64Exe

/-! A bounded single-owner deque. Tasks are nonzero words. Counters are
monotone at the top and must not wrap during the lifetime of a queue.
The model records pending reads so a thief may stop for arbitrarily many
steps between reading its word and attempting the compare-exchange. -/
set_option autoImplicit false
namespace Sinter.Runtime.WorkSteal
open Sinter.Ir

abbrev capacity : Nat := 4096
def slot (i : Nat) := i &&& (2^12 - 1)

structure Deque where
  top : Nat := 0
  bottom : Nat := 0
  ring : Nat → Nat := fun _ => 0
  claimed : List Nat := []
  issued : List Nat := []
  reads : List (Nat × Nat) := []

def Deque.read (q : Deque) (i : Nat) := q.ring (slot i)
def liveDequeSlice (q : Deque) :=
  (List.range' q.top (q.bottom - q.top)).map q.read

/-- The log is ghost state. A read can be reused, but successful CAS
invalidates all tickets for that generation. -/
structure Safe (q : Deque) : Prop where
  order : q.top ≤ q.bottom
  bound : q.bottom - q.top ≤ capacity
  tickets : ∀ i x, (i,x) ∈ q.reads → i ≤ q.top ∧
    (i = q.top → q.top < q.bottom ∧ x = q.read q.top)
  balance : (q.claimed ++ liveDequeSlice q).Perm q.issued

def pushBottom (q : Deque) (x : Nat) : Deque :=
  if q.bottom - q.top < capacity ∧ x ≠ 0 then
    {q with bottom := q.bottom + 1, issued := q.issued ++ [x]
            ring := fun k => if k = slot q.bottom then x else q.ring k}
  else q

def snapshot (q : Deque) : Deque :=
  if q.top < q.bottom then {q with reads := (q.top,q.read q.top) :: q.reads} else q

def claimCAS (q : Deque) (i x : Nat) : Deque :=
  if q.top = i then {q with top := i + 1, claimed := q.claimed ++ [x]} else q

def stealTop (q : Deque) (i x : Nat) : Deque :=
  if (i,x) ∈ q.reads then claimCAS q i x else q

/-- Above one item the owner's decrement linearizes the pop. At one
item the decrement is provisional, so only the CAS can issue a claim.
A delayed owner can finish after a thief by using its old ticket. -/
def popBottom (q : Deque) : Deque :=
  if q.top + 1 < q.bottom then
    {q with bottom := q.bottom - 1, claimed := q.claimed ++ [q.read (q.bottom - 1)]}
  else if q.top < q.bottom then claimCAS q q.top (q.read q.top) else q

inductive Action where
  | push (task : Nat)
  | pop
  | readTop
  | thiefCAS (expected task : Nat)
  | lastOwnerCAS (expected task : Nat)

def step (q : Deque) : Action → Deque
  | .push x => pushBottom q x
  | .pop => popBottom q
  | .readTop => snapshot q
  | .thiefCAS i x => stealTop q i x
  | .lastOwnerCAS i x => if q.bottom = i+1 then stealTop q i x else q

private theorem slice_snoc (q : Deque) (h : q.top < q.bottom) :
    liveDequeSlice q =
      (List.range' q.top (q.bottom - 1 - q.top)).map q.read ++ [q.read (q.bottom-1)] := by
  unfold liveDequeSlice
  rw [show q.bottom - q.top = q.bottom - 1 - q.top + 1 by omega,
    List.range'_concat, List.map_append]
  simp [show q.top + (q.bottom - 1 - q.top) = q.bottom - 1 by omega]

private theorem distinct_slot {i j : Nat} (lt : i < j) (near : j - i < capacity) :
    slot i ≠ slot j := by
  simp only [slot,Nat.and_two_pow_sub_one_eq_mod]
  change i % 4096 ≠ j % 4096
  unfold capacity at near
  omega

theorem Safe.push {q : Deque} (s : Safe q) (x : Nat) : Safe (pushBottom q x) := by
  unfold pushBottom
  split
  next h =>
    let r : Deque := {q with bottom := q.bottom + 1, issued := q.issued ++ [x]
                             ring := fun k => if k = slot q.bottom then x else q.ring k}
    have same (i : Nat) (lo : q.top ≤ i) (hi : i < q.bottom) : r.read i = q.read i := by
      simp [Deque.read,r,distinct_slot hi (by omega)]
    have ord := s.order
    change Safe r
    refine ⟨by simp [r]; omega, by simp [r]; omega, ?_, ?_⟩
    · intro i y mem
      obtain ⟨le,eq⟩ := s.tickets i y mem
      refine ⟨le,fun e => ?_⟩
      obtain ⟨lt,ey⟩ := eq e
      exact ⟨Nat.lt_succ_of_lt lt, ey.trans (same _ (Nat.le_refl _) lt).symm⟩
    · have prev : (List.range' q.top (q.bottom - q.top)).map r.read = liveDequeSlice q := by
        apply List.map_congr_left
        intro i mem
        simp at mem
        exact same i (by omega) (by omega)
      rw [slice_snoc r (by simp [r]; omega)]
      simp only [r, Nat.add_sub_cancel] at prev ⊢
      rw [prev]
      simpa [Deque.read,List.append_assoc] using s.balance.append_right [x]
  next => exact s

private theorem Safe.cas {q : Deque} (s : Safe q) (i x : Nat)
    (valid : i = q.top → q.top < q.bottom ∧ x = q.read q.top) :
    Safe (claimCAS q i x) := by
  unfold claimCAS
  split
  next e =>
    subst i
    obtain ⟨lt,rfl⟩ := valid rfl
    have bd := s.bound
    refine ⟨lt, by simp; omega, ?_, ?_⟩
    · intro j y mem
      have le := (s.tickets j y mem).1
      simp only
      exact ⟨by omega,by omega⟩
    · have bal := s.balance
      unfold liveDequeSlice at *
      rw [show q.bottom - q.top = (q.bottom - (q.top+1)) + 1 by omega,
        List.range'_succ, List.map_cons] at bal
      simp only [List.append_assoc, List.singleton_append, Deque.read] at bal ⊢
      exact bal
  next => exact s

private theorem Safe.steal {q : Deque} (s : Safe q) (i x : Nat) : Safe (stealTop q i x) := by
  unfold stealTop
  split
  next h => exact s.cas i x (s.tickets i x h).2
  next => exact s

theorem Safe.pop {q : Deque} (s : Safe q) : Safe (popBottom q) := by
  unfold popBottom
  split
  next h =>
    have bd := s.bound
    refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
    · intro j y mem
      obtain ⟨le,eq⟩ := s.tickets j y mem
      exact ⟨le, fun e => ⟨by simp; omega, (eq e).2⟩⟩
    · have bal := s.balance
      rw [slice_snoc q (by omega)] at bal
      rw [List.append_assoc]
      exact (List.Perm.append_left q.claimed (List.perm_append_comm)).trans bal
  next =>
    split
    next h => exact s.cas _ _ (fun _ => ⟨h,rfl⟩)
    next => exact s

theorem Safe.step {q : Deque} (s : Safe q) (a : Action) : Safe (WorkSteal.step q a) := by
  cases a with
  | push x => exact s.push x
  | pop => exact s.pop
  | thiefCAS i x => exact s.steal i x
  | lastOwnerCAS i x => simp only [WorkSteal.step]; split; exact s.steal i x; exact s
  | readTop =>
    simp only [WorkSteal.step,snapshot]
    split
    next h =>
      refine ⟨s.order,s.bound,?_,s.balance⟩
      intro i x mem
      simp only [List.mem_cons,Prod.mk.injEq] at mem
      rcases mem with ⟨rfl,rfl⟩ | mem
      · exact ⟨Nat.le_refl _,fun _ => ⟨h,rfl⟩⟩
      · exact s.tickets _ _ mem
    next => exact s

def run (as : List Action) : Deque := as.foldl step {}

theorem safe_run (as : List Action) : Safe (run as) := by
  have aux (q : Deque) (s : Safe q) : Safe (as.foldl step q) := by
    induction as generalizing q with
    | nil => exact s
    | cons a as ih => exact ih _ (s.step a)
  exact aux {} ⟨Nat.le_refl _, Nat.zero_le _, by simp, .refl []⟩

/-- Permutation is multiset equality even when a caller submits the same
word twice. With unique submissions every live or claimed ID is unique. -/
theorem chaseLev_no_dup_no_loss (as : List Action) :
    let q := run as
    (q.claimed ++ liveDequeSlice q).Perm q.issued :=
  (safe_run as).balance


theorem unique_claims (as : List Action) (h : (run as).issued.Nodup) :
    ((run as).claimed ++ liveDequeSlice (run as)).Nodup :=
  (chaseLev_no_dup_no_loss as).nodup_iff.mpr h

/-! View 2 contains cache-line separated top and bottom counters followed
by 4096 eight-byte slots. The caller supplies the queue's byte offset.
Zero is reserved for empty, busy (CAS lost) or a failed push. -/
open AllocBuildM

private def fence : AllocBuildM Unit := do
  let out ← freshReg .tok
  emit (.atomicFence out .seqCst (← peekLiveTok))
  setLiveTok out

private def cell (q i : VReg) : AllocBuildM VReg := do
  alu .add64 q (← aluI .shl64 (← aluI .and64 i (capacity-1).toUInt32) 3)

def mach_ws_push : SinterFunc := buildProc "mach_ws_push" 2 do
  let entry ← reserveBlock [.i64,.i64]
  let put ← reserveBlock
  let full ← reserveBlock
  enterBlock entry
  let q := entry.params[0]!
  let task := entry.params[1]!
  let b ← acquire 2 q 64
  let t ← acquire 2 q
  let z ← constI64 0
  let room ← cmp .ult (← alu .sub64 b t) (← constI64 capacity.toUInt64)
  endBrCond (← alu .and64 room (← cmp .ne task z)) put [] full []
  enterBlock put
  publishWord 2 (← cell q b) task 128
  publishWord 2 q (← aluI .add64 b 1) 64
  endRet (← constI64 1)
  enterBlock full
  endRet z

def mach_ws_pop : SinterFunc := buildProc "mach_ws_pop" 1 do
  let entry ← reserveBlock [.i64]
  let dec ← reserveBlock
  let get ← reserveBlock
  let many ← reserveBlock
  let last ← reserveBlock
  let restore ← reserveBlock
  let empty ← reserveBlock
  enterBlock entry
  let q := entry.params[0]!
  let z ← constI64 0
  let old ← acquire 2 q 64
  endBrCond old dec [] empty []
  enterBlock dec
  let b ← aluI .sub64 old 1
  publishWord 2 q b 64
  fence
  let t ← acquire 2 q
  endBrCond (← cmp .ule t b) get [] restore []
  enterBlock get
  let v ← acquire 2 (← cell q b) 128
  endBrCond (← cmp .eq t b) last [] many []
  enterBlock many
  endRet v
  enterBlock last
  let prev ← cas 2 q t old
  publishWord 2 q old 64
  endRet (← sel (← cmp .eq prev t) v z)
  enterBlock restore
  publishWord 2 q old 64
  endRet z
  enterBlock empty
  endRet z

def mach_ws_steal : SinterFunc := buildProc "mach_ws_steal" 1 do
  let entry ← reserveBlock [.i64]
  let attempt ← reserveBlock
  let empty ← reserveBlock
  enterBlock entry
  let q := entry.params[0]!
  let z ← constI64 0
  let t ← acquire 2 q
  fence
  let b ← acquire 2 q 64
  endBrCond (← cmp .ult t b) attempt [] empty []
  enterBlock attempt
  -- The owner may overwrite this very slot immediately after CAS.
  let v ← acquire 2 (← cell q t) 128
  let prev ← cas 2 q t (← aluI .add64 t 1)
  endRet (← sel (← cmp .eq prev t) v z)
  enterBlock empty
  endRet z

def procedures := #[mach_ws_push, mach_ws_pop, mach_ws_steal]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem procedures_wf : procedures.toList.all (WfFast.check procedures.toList) = true := by
  decide +kernel

/-! ## One batch of numeric tasks

View 2 layout in bytes
* 0 start gate, 8 unclaimed count, 16 successful steals
* 64 * id worker completion futex
* 1024 answer, 1032 steal count, 1032 + 8 * id tasks by worker
* 8192 + 8 * task result handle (zero until release)
* 65536 * id work queue
* 1572864 + 8 * task completion futex

The launcher owns all queues during initialization. Once it publishes
the gate, each deque has exactly one owner for the rest of the batch. -/
namespace Batch
abbrev jobs : Nat := 4096
abbrev grain : Nat := 131072
def answer : Nat := (jobs * grain) * (jobs * grain + 1) / 2
private def baseId := allocatorRuntime.size
private def pushId := baseId.toUInt16
private def popId := (baseId + 1).toUInt16
private def stealId := (baseId + 2).toUInt16
private def taskId := (baseId + 3).toUInt16
private def spawnId := (baseId + 4).toUInt16
def seedId := baseId + 5
def workId := baseId + 6
def checkId := baseId + 7

/-- Each task folds a disjoint interval. Allocate an actual private
one-word object, check its slab owner, and publish only the scalar
payload. No mutable pointer or reference count crosses a domain. -/
private def task := buildProc "mach_ws_interval" 1 do
  let entry ← reserveBlock [.i64]
  let add ← reserveBlock [.i64,.i64]
  let done ← reserveBlock
  let fail ← reserveBlock
  enterBlock entry
  let id := entry.params[0]!
  let z ← constI64 0
  let ptr ← callI64 procAllocIdx [z,← constI64 256]
  let seg ← alu .and64 ptr (← constI64 IncineratorGc.segBaseMask)
  let owner ← load64 0 seg offOwnerDomain
  let hi ← alu .mul64 id (← constI64 grain.toUInt64)
  let lo ← aluI .sub64 hi grain.toUInt32
  endBrCond (← cmp .eq owner (← load64 1 z)) add [lo,z] fail []
  enterBlock add
  obs 601
  let i ← aluI .add64 add.params[0]! 1
  let sum ← alu .add64 add.params[1]! i
  endBrCond (← cmp .ult i hi) add [i,sum] done []
  enterBlock done
  store64 0 ptr sum 8
  endRet (← load64 0 ptr 8)
  enterBlock fail
  endTrap 61

/-- A handle is the unique nonzero job ordinal. The queue holds only
that ordinal. Its completion word and result outlive every reuse of
the ring slot. The batch builder issues each handle once. -/
def spawn := buildProc "mach_ws_spawn" 2 do
  let entry ← reserveBlock [.i64,.i64]
  enterBlock entry
  let id := entry.params[1]!
  let ok ← callI64 pushId [entry.params[0]!,id]
  endRet (← sel ok id (← constI64 0))

private def seed := buildProc "mach_ws_seed" 1 do
  let entry ← reserveBlock [.i64]
  let push ← reserveBlock [.i64]
  let advance ← reserveBlock
  let done ← reserveBlock
  let fail ← reserveBlock
  enterBlock entry
  let mask ← aluI .sub64 entry.params[0]! 1
  let one ← constI64 1
  let n ← constI64 jobs.toUInt64
  publishWord 2 (← constI64 0) n 8
  endBr push [one]
  enterBlock push
  obs 602
  let id := push.params[0]!
  -- Deliberately unbalanced. At least half of all work starts on deque 1.
  let stripe ← aluI .add64 (← alu .and64 id mask) 1
  let queue ← sel (← cmp .ule id (← constI64 (jobs/2).toUInt64)) one stripe
  let ok ← callI64 spawnId [← aluI .shl64 queue 16,id]
  endBrCond ok advance [] fail []
  enterBlock advance
  endBrCond (← cmp .ult id n) push [← aluI .add64 id 1] done []
  enterBlock done
  endRet n
  enterBlock fail
  endTrap 62

/-- Run one job, returning its handle to the syscall loop for wakeup.
A zero return closes this worker after the queue count reaches zero. -/
private def worker := buildProc "mach_ws_worker" 1 do
  let entry ← reserveBlock [.i64]
  let search ← reserveBlock [.i64]
  let trySteal ← reserveBlock
  let stolen ← reserveBlock
  let execute ← reserveBlock [.i64]
  let complete ← reserveBlock
  let done ← reserveBlock
  let fail ← reserveBlock
  enterBlock entry
  let workers := entry.params[0]!
  let z ← constI64 0
  let one ← constI64 1
  let id ← load64 1 z
  let own ← aluI .shl64 id 16
  obs 603
  let item ← callI64 popId [own]
  endBrCond item execute [item] search [one]
  enterBlock search
  obs 604
  let victim := search.params[0]!
  endBrCond (← acquire 2 z 8) trySteal [] done []
  enterBlock trySteal
  let found ← callI64 stealId [← aluI .shl64 victim 16]
  let next ← sel (← cmp .ult victim workers) (← aluI .add64 victim 1) one
  endBrCond found stolen [] search [next]
  enterBlock stolen
  let _ ← fetch .add64 2 z one 16
  endBr execute [found]
  enterBlock execute
  let job := execute.params[0]!
  let _ ← fetch .sub64 2 z one 8
  let value ← callI64 taskId [job]
  -- The transition from pending to complete is unique per handle.
  let old ← cas 2 (← aluI .shl64 job 3) z value 8192
  endBrCond old fail [] complete []
  enterBlock complete
  endRet job
  enterBlock done
  let count ← load64 0 (← aluI .shl64 id 8) offAllocCount
  publishWord 2 (← aluI .shl64 id 3) (← aluI .sub64 count 1) 1032
  endRet z
  enterBlock fail
  endTrap 63

/-- Read every completion after joining. Test individual results as well
as the sum so a missing task cannot be hidden by compensating errors. -/
private def check := buildProc "mach_ws_collect" 0 do
  let entry ← reserveBlock
  let read ← reserveBlock [.i64,.i64]
  let next ← reserveBlock
  let done ← reserveBlock
  let fail ← reserveBlock
  enterBlock entry
  let z ← constI64 0
  let n ← constI64 grain.toUInt64
  endBr read [← constI64 1,z]
  enterBlock read
  obs 605
  let id := read.params[0]!
  let value ← acquire 2 (← aluI .shl64 id 3) 8192
  let hi ← alu .mul64 id n
  let start ← aluI .add64 (← alu .sub64 hi n) 1
  let expected ← alu .mul64 (← alu .add64 hi start) (← constI64 (grain/2).toUInt64)
  endBrCond (← cmp .eq value expected) next [] fail []
  enterBlock next
  let sum ← alu .add64 read.params[1]! value
  endBrCond (← cmp .ult id (← constI64 jobs.toUInt64)) read [← aluI .add64 id 1,sum] done []
  enterBlock done
  publishWord 2 z sum 1024
  publishWord 2 z (← acquire 2 z 16) 1032
  endRet sum
  enterBlock fail
  endTrap 64

def program : SinterModule :=
  {funcs := allocatorRuntime ++ procedures ++ #[task,spawn,seed,worker,check]
   entryFunc := seedId.toUInt16}


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem scheduler_wf :
    (procedures ++ #[task,spawn,seed,worker,check]).toList.all
      (WfFast.check program.funcs.toList) = true := by decide +kernel

open Sinter.Backend Sinter.Backend.X64 Sinter.Object.Elf64Exe

/-! SysV launcher. Only syscall and near control-transfer opcodes
require extra encodings. Every displacement is a CodeBuf relocation.
R12 and R13 hold the two shared mappings, R14 the domain number, R15
the current thread's view table. The initial and cloned stacks are
16-byte aligned at every call site. -/
private inductive Label where
  | start | spawn | release | joinTask | nextTask | join | again | collect
  | child | gate | prime | run | quit | fail

private def branch (cc : CmpCond) (l : Label) : Encoding :=
  Encoding.two 0x0f (0x80 + x64CondCode cc) ++ Encoding.fix (.block 0 l.ctorIdx) .rel32
private def jump (l : Label) :=
  Encoding.one 0xe9 ++ Encoding.fix (.block 0 l.ctorIdx) .rel32
private def invoke (i : Nat) :=
  encMov64rr rdi r15 ++ Encoding.one 0xe8 ++ Encoding.fix (.func i) .rel32
private def syscall (id : UInt64) := encMov64ri rax id ++ Encoding.two 0x0f 0x05
private def add := encGrp1Imm true 0
private def compare := encGrp1Imm true 7
private def offset (dst src : PReg) (n : Int) :=
  encMov64rr dst src ++ add dst n

private def heapBytes : Nat := 8 * 1024 * 1024
private def sharedBytes : Nat := 2 * 1024 * 1024
private def stackBytes : Nat := 1024 * 1024

private def mmap (n : Nat) : Encoding :=
  encMov64ri rdi 0 ++ encMov64ri rsi n.toUInt64 ++ encMov64ri rdx 3 ++
  encMov64ri r10 (2 ||| 32) ++ encMov64ri r8 (0-1) ++ encMov64ri r9 0 ++
  syscall 9 ++ compare rax 0 ++ branch .slt .fail

private def view (disp : Int) (ptr : PReg) (size : Nat) :=
  encStore64Disp r15 ptr disp ++ encMov64ri rax (size-1).toUInt64 ++
  encStore64Disp r15 rax (disp+8) ++ encMov64ri rax size.toUInt64 ++
  encStore64Disp r15 rax (disp+16)

private def views :=
  view 0 r12 heapBytes ++ offset rdx r15 4096 ++ encStore64Disp rdx r14 0 ++
  view 32 rdx 65536 ++ view 64 r13 sharedBytes

private def cloneFlags : UInt64 :=
  let vm := 256
  let fs := 512
  let files := 1024
  let sighand := 2048
  let thread := 65536
  vm ||| fs ||| files ||| sighand ||| thread

/-- FUTEX_WAIT compares the low word with zero while parking. Spurious
returns, EINTR and EAGAIN all go through the same predicate recheck. -/
private def waitZero (retry : Label) :=
  encMov64ri rsi 0 ++ encMov64ri rdx 0 ++ encMov64ri r10 0 ++ syscall 202 ++ jump retry

private def signal :=
  encMov64ri rax 1 ++ encStore64Disp rdi rax 0 ++
  encMov64ri rsi 1 ++ encMov64ri rdx 2147483647 ++ syscall 202

private def handle :=
  encMov64rr rdi r14 ++ encShiftImm true 4 rdi 6 ++ encBinRr true 0x01 rdi r13

private def taskHandle (id : PReg) :=
  encMov64rr rdi id ++ encShiftImm true 4 rdi 3 ++ encBinRr true 0x01 rdi r13 ++ add rdi 1572864

/-- A successful FUTEX_WAIT, a stale read and an interrupt all retry.
After the nonzero acquire load the result belongs to the joiner. -/
private def joinAt (addr : Encoding) (retry ready : Label) :=
  [addr, encLoad64Disp rax rdi 0, compare rax 0, branch .ne ready, waitZero retry]

private def exitGroup (status : UInt64) :=
  encMov64ri rdi status ++ syscall 231 ++ encUd2

private def bootstrap (w : Nat) : List (Label × List Encoding) :=
  let workers := w.toUInt64
  let resultBytes := (w+2)*8
  [.mk .start [
     mmap (heapBytes + sharedBytes + stackBytes), encMov64rr r12 rax,
     offset r13 r12 heapBytes, offset r15 r13 sharedBytes, encMov64ri r14 0, views,
     encMov64ri rax heapDataStart, encStore64Disp r12 rax 0,
     encMov64ri rax heapBytes.toUInt64, encStore64Disp r12 rax 8,
     encMov64ri rsi workers, invoke seedId, encMov64ri r14 1],
   .mk .spawn [
     mmap stackBytes, offset rsi rax stackBytes, encMov64ri rdi cloneFlags,
     encMov64ri rdx 0, encMov64ri r10 0, encMov64ri r8 0, syscall 56,
     compare rax 0, branch .slt .fail, branch .eq .child,
     add r14 1, compare r14 w, branch .ule .spawn],
   .mk .release [encMov64rr rdi r13,signal,encMov64ri r14 1],
   .mk .joinTask (joinAt (taskHandle r14) .joinTask .nextTask),
   .mk .nextTask [add r14 1,compare r14 jobs,branch .ule .joinTask,encMov64ri r14 1],
   .mk .join (joinAt handle .join .again),
   .mk .again [add r14 1,compare r14 w,branch .ule .join],
   .mk .collect [
     invoke checkId,encMov64ri rcx answer.toUInt64,encBinRr true 0x39 rax rcx,branch .ne .fail,
     encMov64ri rdi 1,offset rsi r13 1024,encMov64ri rdx resultBytes.toUInt64,syscall 1,
     compare rax resultBytes,branch .ne .fail,exitGroup 0],
   .mk .child [
     offset r15 rsp (-(stackBytes : Int)),views],
   .mk .gate [
     encMov64rr rdi r13,encLoad64Disp rax rdi 0,compare rax 0,branch .ne .prime,waitZero .gate],
   -- Prime this domain's word lease before competing for work.
   .mk .prime [encMov64ri rsi 0,encMov64ri rdx 256,invoke procAllocIdx.toNat],
   .mk .run [
     encMov64ri rsi workers,invoke workId,compare rax 0,branch .eq .quit,
     taskHandle rax,signal,jump .run],
   .mk .quit [handle,signal,encMov64ri rdi 0,syscall 60,encUd2],
   .mk .fail [exitGroup 70]]

/-- The main thread is a supervisor. W is the number of cloned compute
threads, numbered 1..W. The first page contains the launcher. -/
def executable (w : Nat) : Option ByteArray := do
  guard (w > 0 && w ≤ 16 && (w &&& (w-1)) == 0)
  let (text, witness) ← emitModuleX64 program
  let mut buf : CodeBuf := ⟨⟨⟨exeHeader (codeOff + text.size)⟩⟩,#[],#[]⟩
  let mut labels : Array Nat := #[]
  for (l,block) in bootstrap w do
    guard (labels.size == l.ctorIdx)
    labels := labels.push buf.size
    for ins in block do buf := ins.write buf
  guard (buf.size ≤ codeOff)
  let targets := witness.funcs.map fun f => codeOff + f.entryOff
  let out ← ((buf.padTo codeOff).put text).resolve targets #[labels]
  guard (checkStandaloneElf64Exe out.bytes)
  return out.bytes

end Batch
end Sinter.Runtime.WorkSteal
