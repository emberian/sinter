/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Memory.SsaImmSem
import Sinter.Memory.WeakMemoryTest
import Sinter.Cert.X64IsaProofs

/-! Instruction selection and graph refinement on successful memory
accesses. The supplied allocation and effective addresses are those of
the run. Private spills, descriptors and unsuccessful exclusive retries
are outside the shared history. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace Sinter.Memory
open Sinter.Ir Sinter.Backend ImmExec

namespace Selection

/-- Both address prefixes apply the view mask before clearing the low
three bits. The interpreter applies them in the opposite order. -/
theorem atomic_offset (v : ArenaView) (i : UInt64) (d : UInt32) :
    (((i + d.toUInt64) &&& v.maskPow2Minus1) &&& 0xfffffffffffffff8).toNat =
      v.maskedOff (ArenaView.atomicIndex i d) 0 := by
  change _ = ((((i + d.toUInt64) &&& 0xfffffffffffffff8) + 0) &&& v.maskPow2Minus1).toNat
  rw [UInt64.add_zero,UInt64.and_assoc,UInt64.and_comm v.maskPow2Minus1,UInt64.and_assoc]

/-- The tags of a successful operation. A failed CAS has only tag zero. -/
def tags : SinterSlot → List (Kind × Mode)
  | .sliceLoad .. => [(.read,.Plain)]
  | .sliceStore .. => [(.write,.Plain)]
  | .atomicLoad64 _ _ o .. => [(.read,Ssa.mode o)]
  | .atomicStore64 _ o .. => [(.write,Ssa.mode o)]
  | .atomicRmw64 _ _ _ o .. | .atomicCas64 _ _ o .. => [(.read,Ssa.mode o),(.write,Ssa.mode o)]
  | .atomicOr64 .. => [(.read,.AcqRel),(.write,.AcqRel)]
  | .atomicFence _ o _ => [(Ssa.fenceKind o,Ssa.mode o)]
  | _ => []

private theorem viewSome {v : Option ArenaView} {f : ArenaView → List Event}
    {n : Nat} {e : Event} (h : ((v.map f).getD [])[n]? = some e) :
    ∃ b, (f b)[n]? = some e := by
  cases v with
  | none => simp at h
  | some b => exact ⟨b,h⟩

theorem tag {x : Ssa.Tick} {n : Nat} {e : Event} (h : x.labels[n]? = some e) :
    (tags x.slot)[n]? = some (e.kind,e.mode) := by
  unfold Ssa.Tick.labels Ssa.events at h
  generalize x.slot = s at *
  cases s <;> simp only [tags] <;> try simp only [List.getElem?_nil,reduceCtorEq] at h
  all_goals try contradiction
  all_goals try obtain ⟨b,h⟩ := viewSome h
  all_goals try simp only [Ssa.atomic,Bool.false_eq_true,↓reduceIte,
    List.cons_append,List.nil_append] at h
  all_goals try split at h
  all_goals
    cases n with
    | zero => simp at h <;> subst e <;> rfl
    | succ n => cases n <;> simp at h <;> subst e <;> rfl

structure Context where
  plan : AllocPlan
  offsets : Array Nat := #[]
  pc : Nat := 0

inductive XOp where
  | load | store | swap | add | cas | bitOr | fence | skip
  deriving DecidableEq, Repr

namespace XOp
open X64 ZellicX86

def enc : XOp → Encoding
  | .load => encLoad64Disp rax rdx 0
  | .store => encStore64Disp rdx rcx 0
  | .swap => swapMem
  | .add => lockXadd
  | .cas => lockCmpxchg
  | .bitOr => Encoding.four 0xf0 0x48 0x09 0x02
  | .fence => mfence
  | .skip => Encoding.nil

def drains : XOp → Bool
  | .load | .store | .skip => false
  | _ => true

/-- Run the actual decoded Prog through its register/flag reads and
stop on the first machine request. No address or flag is guessed. -/
def request (cpu : State) : Nat → Prog Ctl → Option Op
  | 0, _ | _, .pure _ => none
  | n+1, .op (.getReg r) k => request cpu n (k (cpu.cpu.gpr.get r))
  | n+1, .op .getFlags k => request cpu n (k cpu.cpu.rflags)
  | _+1, .op op _ => some op

def target (cpu : State) : MemRef :=
  ⟨cpu.cpu.gpr.get (regOf 2) + 0 * 1 + 0,false⟩

theorem target_address (cpu : State) : (target cpu).addr = cpu.cpu.gpr.rdx := by
  change cpu.cpu.gpr.rdx + 0 * 1 + 0 = _
  simp

/-- The actual primitive, including the proposed new word on each
iteration of a CAS loop. A failed x86 comparison writes the old value
back under the lock. Its unchanged write is silent in the SSA graph. -/
def primitive (cpu : State) (o : XOp) : Option Op :=
  let ax := (cpu.cpu.gpr.get (regOf 0)).setWidth 64
  let cx := (cpu.cpu.gpr.get (regOf 1)).setWidth 64
  let m := target cpu
  match o with
  | .load => some (.load m 64 .read)
  | .store => some (.store m 64 cx)
  | .swap => some (.rmw m 64 (fun _ => cx))
  | .add => some (.rmw m 64 (· + cx))
  | .cas => some (.rmw m 64 (fun old => if old = ax then cx else old))
  | .bitOr => some (.rmw m 64 (· ||| ax))
  | .fence => some (.fence .full)
  | .skip => none

def Decoded (o : XOp) (bs : List UInt8) : Prop :=
  if o = .skip then bs = [] else
  ∀ (prof : Profile) (cpu : State) (tail : Nat → Option Byte),
    ∃ i op, Decode.decode prof.feat (fetchStream bs tail) = .ok i ∧ i.len = bs.length ∧
      request cpu 8 (exec prof i) = some op ∧ primitive cpu o = some op

theorem decode (o : XOp) : o.Decoded o.enc.view := by
  cases o
  all_goals first | rfl | (intro prof cpu tail; exact ⟨_,_,rfl,rfl,rfl,rfl⟩)

def Drains (bs : List UInt8) : Prop :=
  ∀ (prof : Profile) (cpu : State) (tail : Nat → Option Byte),
    ∃ i op, Decode.decode prof.feat (fetchStream bs tail) = .ok i ∧ i.len = bs.length ∧
      request cpu 8 (exec prof i) = some op ∧
      ∀ (other : State → (u : Op) → Req (u.Ret × State)) (s : TsoMachine) (t : Nat),
        s.lock = none → ∃ v u, s.handle other t cpu op = .pure (some (v,cpu,u)) ∧ u.buffer t = []

theorem handle_drain {o : XOp} {bs : List UInt8} (a : o.Decoded bs)
    (d : o.drains = true) : Drains bs := by
  intro prof cpu tail
  have live : o ≠ .skip := by intro e; subst o; contradiction
  rw [Decoded,ite_eq_right live] at a
  obtain ⟨i,op,dec,len,req,hw⟩ := a prof cpu tail
  refine ⟨i,op,dec,len,req,?_⟩
  intro other s t free
  have full := (s.full_drain t free).2
  have drain (m : MemRef) (f : BitVec 64 → BitVec 64) :
      ∃ v u, s.handle other t cpu (.rmw m 64 f) = .pure (some (v,cpu,u)) ∧ u.buffer t = [] :=
    ⟨(s.lockedRmw t m 64 f).1,(s.lockedRmw t m 64 f).2,by simp [TsoMachine.handle,free],full⟩
  cases o <;> try contradiction
  all_goals
    simp only [primitive,Option.some.injEq] at hw
    subst op
    first | exact drain _ _ | exact ⟨(),s.mfence t,by simp [TsoMachine.handle,free],full⟩
end XOp

def xop : SinterSlot → XOp
  | .atomicLoad64 .. => .load
  | .atomicStore64 _ o .. => if o == .seqCst then .swap else .store
  | .atomicCas64 .. => .cas
  | .atomicRmw64 op .. => match op with
    | .add64 | .sub64 => .add | .xchg64 => .swap | _ => .cas
  | .atomicOr64 .. => .bitOr
  | .atomicFence _ o _ => if o == .seqCst then .fence else .skip
  | _ => .skip

def isAtomic : SinterSlot → Bool
  | .atomicLoad64 .. | .atomicStore64 .. | .atomicCas64 .. | .atomicRmw64 ..
  | .atomicFence .. | .atomicOr64 .. => true
  | _ => false

namespace X
open X64

/-- Calculate the actual boundaries, including the provisional MOV and
the recomputation inside bitwise CMPXCHG retry loops. -/
def parts (p : AllocPlan) : SinterSlot → Encoding × Encoding
  | .atomicLoad64 dst _ _ v i _ d => (atomicAddress p v i d,storeFromIntoVReg p rax dst)
  | .atomicStore64 _ _ v i x _ d => (atomicAddress p v i d ++ loadVRegInto p x rcx,Encoding.nil)
  | .atomicCas64 dst _ _ v i x y _ d =>
    (atomicAddress p v i d ++ loadVRegInto p x rax ++ loadVRegInto p y rcx,storeFromIntoVReg p rax dst)
  | .atomicRmw64 op dst _ _ v i x _ d =>
    let start := atomicAddress p v i d
    let get := loadVRegInto p x rcx
    let save := storeFromIntoVReg p rcx dst
    match op with
    | .add64 | .xchg64 => (start ++ get,save)
    | .sub64 => (start ++ get ++ Encoding.three 0x48 0xf7 0xd9,save)
    | .and64 | .or64 | .xor64 =>
      let opcode := match op with | .and64 => 0x21 | .or64 => 0x09 | _ => 0x31
      let aluBytes := get ++ encBinRr true opcode rcx rax
      (start ++ encLoad64Disp rax rdx 0 ++ aluBytes,
        encJcc 5 true (-((aluBytes ++ lockCmpxchg).length + 2 : Int)) ++ storeFromIntoVReg p rax dst)
  | .atomicOr64 _ v x _ =>
    (loadVRegInto p x rax ++ encLoad64Disp rdx r15 (32 * (v.toNat : Int)),Encoding.nil)
  | _ => (Encoding.nil,Encoding.nil)

def bytes (c : Context) (x : Ssa.Tick) :=
  (emitBodySlot x.fn c.plan c.offsets c.pc x.slot).view

def instruction (c : Context) (x : Ssa.Tick) :=
  ((bytes c x).drop (parts c.plan x.slot).1.length).take (xop x.slot).enc.length

theorem emitted (c : Context) (x : Ssa.Tick) (a : isAtomic x.slot) :
    bytes c x = (parts c.plan x.slot).1.view ++ (xop x.slot).enc.view ++
      (parts c.plan x.slot).2.view := by
  rw [← Encoding.view_append,← Encoding.view_append]
  unfold bytes
  generalize x.slot = s at *
  cases s <;> try contradiction
  case atomicStore64 t o v i r k d => cases o <;> rfl
  case atomicFence t o k => cases o <;> rfl
  case atomicRmw64 op dst t o v i r k d => cases op <;> rfl
  all_goals rfl

theorem decoded (c : Context) (x : Ssa.Tick) (a : isAtomic x.slot) :
    (xop x.slot).Decoded (instruction c x) := by
  unfold instruction
  rw [emitted c x a,List.append_assoc,← Encoding.view_length,← Encoding.view_length,
    List.drop_left,List.take_left]
  exact XOp.decode _

end X

variable {E : Type} {m : SinterModule}

namespace X

private theorem strict (s : SinterSlot) (k : Kind) (o : Mode) (a : (k,o) ∈ tags s)
    (h : k = .FenceSeqCst ∨ (k = .write ∧ o = .SeqCst)) :
    isAtomic s ∧ (xop s).drains := by
  cases s <;> simp [tags] at a
  case atomicStore64 t order v i r tok d =>
    cases order <;> simp_all [Ssa.mode,isAtomic,xop,XOp.drains]
  case atomicFence t order tok =>
    cases order <;> simp_all [Ssa.mode,Ssa.fenceKind,isAtomic,xop,XOp.drains]
  case atomicRmw64 op dst t order v i r tok d => cases op <;> exact ⟨rfl,rfl⟩
  all_goals first | exact ⟨rfl,rfl⟩ | simp_all

private theorem pair (s : SinterSlot) (v : Kind × Mode) (a : (tags s)[1]? = some v) :
    isAtomic s ∧ (xop s).drains := by
  cases s <;> simp [tags] at a
  case atomicRmw64 op dst t o vid i r k d => cases op <;> exact ⟨rfl,rfl⟩
  all_goals exact ⟨rfl,rfl⟩

/-- The hardware history's full-order points are decoded LOCK, memory
XCHG and MFENCE requests. Initialization precedes worker issuance. -/
def barrier (x : SsaConcurrentExec m E) (c : Nat → Context) : ESet E := fun i =>
  let k := x.p.atSlot i
  let tick := x.p.tick k
  k = 0 ∨ (isAtomic tick.slot ∧ XOp.Drains (instruction (c k) tick))

theorem covers (x : SsaConcurrentExec m E) (c : Nat → Context) (i : E)
    (f : x.g.full i) : barrier x c i := by
  by_cases z : x.p.atSlot i = 0
  · exact .inl z
  have pos : 0 < x.p.atSlot i := Nat.pos_of_ne_zero z
  let tick := x.p.tick (x.p.atSlot i)
  have h : isAtomic tick.slot ∧ (xop tick.slot).drains := by
    have mem := List.mem_of_getElem? (tag (x.p.exactLabel i pos))
    rcases f with sc|((⟨w,r⟩|⟨r,v⟩)|write)
    · exact strict _ _ _ mem (.inl sc)
    · obtain ⟨_,eq,_,b⟩ := (x.p.pair _ _).mp r
      have second := tag (x.p.exactLabel w (eq ▸ pos))
      rw [← eq,b] at second
      exact pair _ _ second
    · have second := tag (x.p.exactLabel i pos)
      rw [((x.p.pair _ _).mp v).2.2.2] at second
      exact pair _ _ second
    · exact strict _ _ _ mem (.inr write)
  exact .inr ⟨h.1,XOp.handle_drain (decoded _ _ h.1) h.2⟩

end X
end Selection

open Selection
variable {E : Type} {m : SinterModule}

theorem x64_atomic_slots_refine_imm (x : SsaConcurrentExec m E) (c : Nat → Context)
    (log : TsoMachine.Replay x.g (X.barrier x c)) : ImmConsistent x.g :=
  (log.project (X.covers x c)).trace.compiled

namespace Selection

namespace A
open Arm64

/-- The guard used by emitBodySlot? for descriptor LDR offsets. -/
def fits : SinterSlot → Bool
  | .atomicLoad64 _ _ _ v .. | .atomicStore64 _ _ v ..
  | .atomicRmw64 _ _ _ _ v .. | .atomicCas64 _ _ _ v ..
  | .atomicOr64 _ v .. | .sliceLoad _ _ _ v .. | .sliceStore _ _ v .. => !(v >= 1024)
  | _ => true

def loadWord (o : MemOrder) := if o == .relaxed then encLdr64UOff x0 x13 0 else 0xc8dffda0
def storeWord (o : MemOrder) := if o == .relaxed then encStr64UOff x0 x13 0 else 0xc89ffda0

def words : SinterSlot → List UInt32
  | .atomicLoad64 _ _ o .. => [loadWord o]
  | .atomicStore64 _ o .. => [storeWord o]
  | .atomicCas64 _ _ o .. =>
    [exclusiveLoad o,encCmpReg true x0 x15,0x54000061,exclusiveStore o x14,0x35ffff91,0xd5033f5f]
  | .atomicRmw64 op _ _ o .. => [exclusiveLoad o,rmwWord op,exclusiveStore o x15,0x35ffffb1]
  | .atomicOr64 .. => [0xc85ffdaf,encOrrReg true x15 x15 x14,0xc800fdaf,0x35ffffa0]
  | .atomicFence .. => [0xd5033bbf]
  | _ => []

def parts (p : AllocPlan) : SinterSlot → Encoding × Encoding
  | .atomicLoad64 dst _ _ v i _ d => (atomicAddress p v i d, storeFromIntoVReg p x0 dst)
  | .atomicStore64 _ _ v i x _ d => (atomicAddress p v i d ++ loadVRegInto p x x0,Encoding.nil)
  | .atomicCas64 dst _ _ v i x y _ d =>
    (atomicAddress p v i d ++ loadVRegInto p x x15 ++ loadVRegInto p y x14,storeFromIntoVReg p x0 dst)
  | .atomicRmw64 _ dst _ _ v i x _ d =>
    (atomicAddress p v i d ++ loadVRegInto p x x14,storeFromIntoVReg p x0 dst)
  | .atomicOr64 _ v x _ =>
    (loadVRegInto p x x14 ++ Encoding.word (encLdr64UOff x13 x19 (32 * v.toNat)),Encoding.nil)
  | _ => (Encoding.nil,Encoding.nil)

def bytes (c : Context) (x : Ssa.Tick) :=
  (emitBodySlot x.fn c.plan c.offsets c.pc x.slot).view

def Emitted (c : Context) (x : Ssa.Tick) : Prop :=
  bytes c x = (parts c.plan x.slot).1.view ++ ((words x.slot).encode Encoding.word).view ++
    (parts c.plan x.slot).2.view

theorem emitted (c : Context) (x : Ssa.Tick) (a : isAtomic x.slot) (v : fits x.slot) :
    Emitted c x := by
  unfold Emitted bytes
  rw [← Encoding.view_append,← Encoding.view_append]
  generalize x.slot = s at *
  cases s <;> try contradiction
  case atomicFence => rfl
  all_goals
    simp only [fits,Bool.not_eq_true',decide_eq_false_iff_not] at v
    simp only [emitBodySlot,emitBodySlot?,emitBodySlotWith?,v,↓reduceIte,Option.getD_some]
    rfl

end A
end Selection

namespace ArmV8Mca
/-- Extend the atomic/barrier decoder with the zero-offset unsigned LDR
and STR forms used by the relaxed slots. -/
def decodeA64 (w : UInt32) : Option ArmDecoded :=
  let basic := w &&& 0xfffffc00
  let mem := fun op => some (ArmDecoded.mk op 3 ((w >>> 5) &&& 31) (w &&& 31) 0)
  if basic == 0xf9400000 then mem .ldr
  else if basic == 0xf9000000 then mem .str
  else decodeArmV8AtomicOrBarrier w
end ArmV8Mca

namespace Selection.A
open Arm64 ArmV8Mca

theorem memory_words (o : MemOrder) :
    decodeA64 (loadWord o) = some ⟨if o == .relaxed then .ldr else .ldar,3,13,0,0⟩ ∧
    decodeA64 (storeWord o) = some ⟨if o == .relaxed then .str else .stlr,3,13,0,0⟩ ∧
    decodeA64 (exclusiveLoad o) = some ⟨exclusiveReadOp o,3,13,0,0⟩ ∧
    decodeA64 (exclusiveStore o x14) = some ⟨exclusiveWriteOp o,3,13,14,17⟩ ∧
    decodeA64 (exclusiveStore o x15) = some ⟨exclusiveWriteOp o,3,13,15,17⟩ := by
  cases o <;> decide +kernel

/-- Index in the certified list of words, skipping ALU and branch
instructions. The mismatch path of CAS never has a write event. -/
def decoded (s : SinterSlot) (k : Kind) : Option ArmInst :=
  let n := match s,k with
    | .atomicCas64 ..,.write => 3
    | .atomicRmw64 ..,.write | .atomicOr64 ..,.write => 2
    | _,_ => 0
  ((words s)[n]?.bind decodeA64).map ArmDecoded.op

def projects (k : Kind) (o : Mode) (op : Option ArmInst) : Prop :=
  (k = .read → o = .Acquire ∨ o = .AcqRel ∨ o = .SeqCst → Arm.hasAcquire op) ∧
  (k = .write → o = .Release ∨ o = .AcqRel ∨ o = .SeqCst → Arm.hasRelease op) ∧
  (k = .FenceAcq ∨ k = .FenceRel ∨ k = .FenceAcqRel ∨ k = .FenceSeqCst → op = some .dmbIsh)

theorem projection (s : SinterSlot) (k : Kind) (o : Mode) (a : (k,o) ∈ tags s)
    (atomic : isAtomic s) : projects k o (decoded s k) := by
  cases s <;> try contradiction
  all_goals simp only [tags,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at a
  case atomicLoad64 d t order v i tok disp =>
    obtain ⟨rfl,rfl⟩ := a
    cases order <;> simp [projects,Ssa.mode] <;> trivial
  case atomicStore64 t order v i r tok disp =>
    obtain ⟨rfl,rfl⟩ := a
    cases order <;> simp [projects,Ssa.mode] <;> trivial
  case atomicFence t order tok =>
    obtain ⟨rfl,rfl⟩ := a
    cases order <;> simp [projects,Ssa.fenceKind] <;> rfl
  case atomicOr64 =>
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [projects] <;> trivial
  case atomicCas64 d t order v i x y tok disp =>
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases order <;> simp [projects,Ssa.mode] <;> trivial
  case atomicRmw64 op dst t order v i x tok disp =>
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases order <;> simp [projects,Ssa.mode] <;> trivial

end Selection.A

namespace Selection.A
variable (x : SsaConcurrentExec m E) (c : Nat → Context)

/-- Only a decoded memory word in the emitted slot supplies an ordering
edge. The initialization events are pre-existing memory. -/
def has (pred : Option ArmInst → Prop) : ESet E := fun i =>
  let n := x.p.atSlot i
  let tick := x.p.tick n
  n = 0 ∨ (Emitted (c n) tick ∧ pred (decoded tick.slot (x.g.ev i).kind))

def acquire : ESet E := x.g.R ∩ has x c Arm.hasAcquire
def release : ESet E := x.g.W ∩ has x c Arm.hasRelease
def fence : ESet E := fun i => 0 < x.p.atSlot i ∧ has x c (· = some .dmbIsh) i

def step : Rel E :=
  let a := acquire x c
  let l := release x c
  let f := fence x c
  let g := x.g
  let exclusive := g.rmw ∪ (⟦g.Wex⟧ ⨾ g.rfi ⨾ ⟦a⟧)
  let barrier : Rel E := fun i j => g.po i j ∧
    (f i ∨ f j ∨ g.isK .dsb i ∨ g.isK .dsb j ∨ (l i ∧ a j) ∨ a i ∨
     l j ∨ (g.R i ∧ ∃ b, g.po i b ∧ g.isK .dmbLd b ∧ g.po b j) ∨
     (g.W i ∧ g.W j ∧ ∃ b, g.po i b ∧ g.isK .dmbSt b ∧ g.po b j) ∨
     (∃ w, g.po i w ∧ l w ∧ g.coi w j))
  g.obs ∪ g.dob ∪ exclusive ∪ barrier

structure History : Prop where
  wf : x.g.WF
  internal : x.g.Internal
  atomic : x.g.Atomic
  external : Acyclic (step x c)
  range : ∀ i, 0 < x.p.atSlot i → fits (x.p.tick (x.p.atSlot i)).slot
  overwrite : ∀ ⦃i j⦄, x.g.coi i j →
    (∀ b, x.g.Write b i → x.g.Write b j) ∨ x.g.ob i j

private theorem orders {s : SinterSlot} {k : Kind} {o : Mode}
    (a : (k,o) ∈ tags s) (ordered : o ≠ .Plain) : isAtomic s := by
  cases s <;> simp_all [tags,isAtomic]

theorem history (h : History x c) : ArmV8Consistent x.g := by
  have cover {i : E} (pos : 0 < x.p.atSlot i) (ne : (x.g.ev i).mode ≠ .Plain) :
      let tick := x.p.tick (x.p.atSlot i)
      Emitted (c (x.p.atSlot i)) tick ∧
        projects (x.g.ev i).kind (x.g.ev i).mode (decoded tick.slot (x.g.ev i).kind) := by
    have a := List.mem_of_getElem? (tag (x.p.exactLabel i pos))
    have b := orders a ne
    exact ⟨emitted _ _ b (h.range _ pos),projection _ _ _ a b⟩
  have ac {i} (u : x.g.A i) : acquire x c i := by
    obtain ⟨r,a⟩ := u
    have q := cover (x.p.reader i r).1 (by rcases a with a|a|a <;> simp [a])
    exact ⟨r,.inr ⟨q.1,q.2.1 r a⟩⟩
  have rel {i} (u : x.g.L i) : release x c i := by
    obtain ⟨w,a⟩ := u
    by_cases z : x.p.atSlot i = 0
    · exact ⟨w,.inl z⟩
    have q := cover (Nat.pos_of_ne_zero z) (by rcases a with a|a|a <;> simp [a])
    exact ⟨w,.inr ⟨q.1,q.2.2.1 w a⟩⟩
  have fe {i} (u : x.g.F i) : fence x c i := by
    have f : (x.g.ev i).kind = .FenceAcq ∨ (x.g.ev i).kind = .FenceRel ∨
        (x.g.ev i).kind = .FenceAcqRel ∨ (x.g.ev i).kind = .FenceSeqCst := by
      rcases u with ((a|a)|a)|((a|a)|a) <;> change (x.g.ev i).kind = _ at a <;> simp [a]
    have pos : 0 < x.p.atSlot i := Nat.pos_of_ne_zero fun z => by
      have w := (x.init i z).1
      unfold W isK at w
      simp [w] at f
    have a := List.mem_of_getElem? (tag (x.p.exactLabel i pos))
    have atF : isAtomic (x.p.tick (x.p.atSlot i)).slot := by
      generalize (x.p.tick (x.p.atSlot i)).slot = s at *
      cases s <;> simp_all [tags,isAtomic]
    exact ⟨pos,.inr ⟨emitted _ _ atF (h.range _ pos),(projection _ _ _ a atF).2.2 f⟩⟩
  refine ⟨h.wf,h.internal,h.external.mono ?_,h.atomic⟩
  intro i j e
  rcases e with ((a|a)|(a|⟨w,s,r,b,t,aa⟩))|⟨p,q⟩
  · exact .inl (.inl (.inl a))
  · exact .inl (.inl (.inr a))
  · exact .inl (.inr (.inl a))
  · exact .inl (.inr (.inr ⟨w,s,r,b,t,ac aa⟩))
  right
  refine ⟨p,?_⟩
  rcases q with a|a|a|a|⟨l,a⟩|a|a|a|a|⟨w,b,l,d⟩
  · exact .inl (fe a)
  · exact .inr (.inl (fe a))
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr (.inl a)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rel l,ac a⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (ac a))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (rel a)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨w,b,rel l,d⟩))))))))

private theorem branch {f : Ssa.Flow E} {i : E} (b : f.branch i) (fn : SinterFunc)
    (s : ExecState) (sl : SinterSlot) (read : ESet E) :
    (f.update m fn s sl read).branch i := by
  cases sl <;> first | exact b | exact Or.inl b | (cases e : f.stack <;> simp [Ssa.Flow.update,e,b])

private theorem persists {t : Nat} {i : E} {j k : Nat} (p : j ≤ k)
    (b : (x.p.flow m j t).branch i) : (x.p.flow m k t).branch i := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero p; exact b
  | succ k ih =>
    by_cases e : j = k+1
    · exact e ▸ b
    have u := ih (by omega)
    rw [Ssa.Sites.flow]
    dsimp only
    split
    · exact branch u _ _ _ _
    · exact u

theorem compiled (h : History x c) : Arm.Compiled x.g := by
  refine ⟨h.overwrite,?_,?_,?_,?_,fun _ _ a => False.elim (x.deps.normal _ a)⟩
  · intro i j k a p w
    obtain ⟨q,b⟩ := (x.deps.ctrl i j).mp a
    apply (x.deps.ctrl i k).mpr
    refine ⟨po_trans q p,?_⟩
    rcases b with b|⟨_,r|⟨t,v,l⟩|r⟩
    · left
      unfold Ssa.Sites.prior
      have same : (x.g.ev k).tid = (x.g.ev j).tid := Eq.symm p.1
      rw [same]
      exact persists x (Nat.sub_le_sub_right (x.p.sorted (hb_po p)) 1) b
    · exact .inr ⟨w,.inl r⟩
    · exact .inr ⟨w,.inr (.inl ⟨t,v,po_trans l p⟩)⟩
    · exact .inr ⟨w,.inr (.inr r)⟩
  · exact fun i j r p w => .inr ((x.deps.ctrl i j).mpr ⟨p,.inr ⟨w,.inl r⟩⟩)
  · exact fun i j k a p w => (x.deps.ctrl i k).mpr
      ⟨po_trans (h.wf.dep (.inr a)).2 p,.inr ⟨w,.inr (.inl ⟨j,a,p⟩)⟩⟩
  · exact fun i j a => ((x.deps.cas i j).mp a).1

end Selection.A

theorem arm64_atomic_slots_refine_immCore (x : SsaConcurrentExec m E) (c : Nat → Context)
    (h : Selection.A.History x c) : ImmCore x.g :=
  Arm.immCore_to_arm (Selection.A.history x c h) (Selection.A.compiled x c h)

/-- The stronger RC11 result additionally needs order between independent
relaxed reads and later writes. See Litmus.lb_not_strengthened. -/
theorem arm64_atomic_slots_refine_imm (x : SsaConcurrentExec m E) (c : Nat → Context)
    (h : Selection.A.History x c)
    (rw : ∀ ⦃i j⦄, x.g.R i → x.g.po i j → x.g.W j →
       x.g.A i ∨ x.g.L j ∨ x.g.ctrl i j ∨ x.g.data i j ∨ x.g.addr i j ∨
       (∃ f, x.g.po i f ∧ x.g.F f ∧ x.g.po f j)) : ImmConsistent x.g := by
  have order := Arm.ordered (Selection.A.history x c h) (Selection.A.compiled x c h)
  apply order.strengthen
  intro i j r p w
  rcases rw r p w with a|l|u|u|u|⟨f,b,d,e⟩
  · exact order.acq a p
  · exact order.rel p l
  · exact Arm.dep (Arm.control u w)
  · exact Arm.dep (.inl (.inl (.inl (.inl (.inl (.inr u))))))
  · exact Arm.dep (.inl (.inl (.inl (.inl (.inl (.inl u))))))
  · exact Relation.TransGen.trans (Arm.barrier ⟨b,.inr (.inl d)⟩) (Arm.barrier ⟨e,.inl d⟩)

/-- Compose either backend with the interpreter replay. Payloads follow
Perceus phases, atomics are local or acquired publications. The ARM
result only needs IMM core, including for literal evaluation. -/
theorem native_drf_reduces_to_sc (x : SsaConcurrentExec m E) (c : Nat → Context)
    (log : Nonempty (TsoMachine.Replay x.g (X.barrier x c)) ∨ Selection.A.History x c)
    (safe : x.Single ∨ (Perceus.Discipline x.g ∧ x.Handoffs)) :
    x.Sequential ∧ ∀ t xs out, x.args t = some xs →
      (∀ k, k < x.p.count → (x.p.tick (k+1)).tid = t) →
      (x.world x.p.count).threads t = some out → SsaConcurrentExec.Terminal out →
      evalModule x.p.count m xs (x.world 0).arenas = some out := by
  have core : ImmCore x.g := by
    rcases log with r|h
    · exact r.elim fun trace => (x64_atomic_slots_refine_imm x c trace).toImmCore
    · exact arm64_atomic_slots_refine_immCore x c h
  apply ssa_drf_reduces_to_sc x core
  exact safe.imp_right (fun h => ⟨h.1,x.handoffs_order core.wf h.2⟩)

end Sinter.Memory

namespace Sinter.Memory.Selection
open Sinter.Ir Sinter.Backend

/-! Slice instructions carry no implicit acquire, release or full-barrier
edge. These are the payload accesses after masking, including SIMD and
spilled destinations. The displacement is part of the address prefix. -/
namespace X
open X64

theorem sliceLoad (c : Context) (fn : SinterFunc) (w : MemWidth) (z : Bool)
    (dst v i tok : UInt16) (d : UInt32) :
    let p := c.plan
    let addr := emitSliceAddress p v i d
    (emitBodySlot fn p c.offsets c.pc (.sliceLoad w z dst v i tok d)).view =
      (if w == MemWidth.w128 then
        match p.locOf dst with
        | .physSimd r => addr ++ encLoad128Indexed (physSimdOf r) rdx rax
        | _ => addr ++ encLoad128Indexed xmm12 rdx rax ++ storeSimdFrom p xmm12 dst
       else
        match p.locOf dst with
        | .physGpr r => addr ++ encLoadIndexed w z (physGprOf r) rdx rax
        | _ => addr ++ encLoadIndexed w z rax rdx rax ++ storeFromIntoVReg p rax dst).view := by rfl

theorem sliceStore (c : Context) (fn : SinterFunc) (w : MemWidth)
    (out v i x tok : UInt16) (d : UInt32) :
    let p := c.plan
    let addr := emitSliceAddress p v i d
    (emitBodySlot fn p c.offsets c.pc (.sliceStore w out v i x tok d)).view =
      (if w == MemWidth.w128 then
        match p.locOf x with
        | .physSimd r => addr ++ encStore128Indexed rdx rax (physSimdOf r)
        | _ => loadSimdInto p x xmm12 ++ addr ++ encStore128Indexed rdx rax xmm12
       else
        let (pre,r) := gprInput p x rcx
        addr ++ pre ++ encStoreIndexed w rdx rax r).view := by rfl
end X

namespace A
open Arm64

theorem sliceLoad (c : Context) (fn : SinterFunc) (w : MemWidth) (z : Bool)
    (dst v i tok : UInt16) (d : UInt32) (ok : ¬v ≥ 1024) :
    let p := c.plan
    let addr := emitSliceAddress p v i d
    (emitBodySlot fn p c.offsets c.pc (.sliceLoad w z dst v i tok d)).view =
      (if w == MemWidth.w128 then
        addr ++ Encoding.word (encLdr128Reg v28 x15 x13) ++ storeSimdFrom p v28 dst
       else
        let (r,save) := gprOutput p dst
        if w == .w64 then
          addr ++ Encoding.word (encAddReg true x15 x15 x13) ++ Encoding.word (encLdr64UOff r x15 0) ++ save
        else addr ++ Encoding.word (encLdrReg w z r x15 x13) ++ save).view := by
  simp only [emitBodySlot,emitBodySlot?,emitBodySlotWith?,ok,↓reduceIte,Option.getD_some]

theorem sliceStore (c : Context) (fn : SinterFunc) (w : MemWidth)
    (out v i x tok : UInt16) (d : UInt32) (ok : ¬v ≥ 1024) :
    let p := c.plan
    let addr := emitSliceAddress p v i d
    (emitBodySlot fn p c.offsets c.pc (.sliceStore w out v i x tok d)).view =
      (if w == MemWidth.w128 then
        addr ++ loadSimdInto p x v28 ++ Encoding.word (encStr128Reg v28 x15 x13)
       else
        let (pre,r) := gprInput p x x0
        if w == .w64 then
          addr ++ pre ++ Encoding.word (encAddReg true x15 x15 x13) ++ Encoding.word (encStr64UOff r x15 0)
        else addr ++ pre ++ Encoding.word (encStrReg w r x15 x13)).view := by
  simp only [emitBodySlot,emitBodySlot?,emitBodySlotWith?,ok,↓reduceIte,Option.getD_some]
end A

open ImmExec Litmus

/-- #tooth A bare MOV store admits both zeros. An actual SC store
is a full-order point even when the following instruction is a MOV. -/
theorem sc_store_refuses_sb {E : Type} {g : ImmExec E} (h : TsoConsistent g)
    {x y a b : E} (sx : g.W x) (sy : g.W y)
    (mx : (g.ev x).mode = .SeqCst) (my : (g.ev y).mode = .SeqCst)
    (p : g.po x a) (q : g.po y b) (za : g.fr a y) (zb : g.fr b x) : False := by
  have step {i j} (w : g.W i) (m : (g.ev i).mode = .SeqCst) (u : g.po i j) : g.tsoStep i j :=
    .inl (.inl (.inl ⟨u,.inr (.inr (.inl (.inr (.inr ⟨w,m⟩))))⟩))
  exact h.globalOrder.square (step sx mx p) (.inl (.inr za)) (step sy my q) (.inl (.inr zb))

/-- The two addresses in the table are eight bytes apart. Use actual
aligned SSA word accesses for the relaxed counterexample. -/
def sb64 : Litmus.Table (Fin 6) :=
  { sb with ev := fun i => { sb.ev i with width := .b8 } }

def sb64Trace : TsoMachine.Trace sb64.graph := by
  apply Litmus.Table.timed <;> decide +kernel

def sbInput : ExecState := {
  funcId := 0, blkId := 0, pc := 0, frames := [], snaps := [],
  regs := #[0,8,1], arenas := #[⟨0,15,16,⟨Array.replicate 32 0⟩⟩] }

theorem sb_slots :
    Ssa.events 0 sbInput (.atomicStore64 4 .relaxed 0 0 2 3 0) = [sb64.ev 2] ∧
    Ssa.events 1 sbInput (.atomicStore64 4 .relaxed 0 1 2 3 0) = [sb64.ev 3] ∧
    Ssa.events 0 sbInput (.atomicLoad64 5 6 .relaxed 0 1 4 0) = [sb64.ev 4] ∧
    Ssa.events 1 sbInput (.atomicLoad64 5 6 .relaxed 0 0 4 0) = [sb64.ev 5] :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- #tooth The existing Perceus discipline constrains plain bytes only.
The all-relaxed SB table satisfies it, with no SC linearization. -/
theorem relaxed_not_sc :
    ImmConsistent sb64.graph ∧ Perceus.Discipline sb64.graph ∧
    ¬Acyclic (sb64.graph.po ∪ sb64.graph.fr) := by
  refine ⟨sb64Trace.compiled,?_,?_⟩
  · have none : ∀ i, (sb64.ev i).mode ≠ .Plain := by decide +kernel
    exact fun _ i _ p => False.elim (none i p)
  · intro ac
    exact ac.square (i := 2) (j := 4) (k := 3) (l := 5)
      (.inl ⟨rfl,by decide⟩)
      (.inr ⟨8,1,⟨⟨rfl,by constructor <;> decide⟩,rfl⟩,
        ⟨rfl,by constructor <;> decide⟩,⟨rfl,by constructor <;> decide⟩,by decide⟩)
      (.inl ⟨rfl,by decide⟩)
      (.inr ⟨0,0,⟨⟨rfl,by constructor <;> decide⟩,rfl⟩,
        ⟨rfl,by constructor <;> decide⟩,⟨rfl,by constructor <;> decide⟩,by decide⟩)

end Sinter.Memory.Selection
