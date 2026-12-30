/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.DeltaCompiler
import Sinter.Memory.ArmV8Ifetch
import Sinter.Memory.X86Tso
import Sinter.Backend.X64

/-! Publication of immutable generations. The dispatcher occupies an
aligned table slot keyed by the ObservePt id. Dispatch enters the function
prologue, not the observation offset inside its body. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Sinter.Memory.Splice
open Sinter.Ir Sinter.Backend Sinter.Core.Delta ImmExec

inductive ISA where
  | x64 | arm64

/-- Delta's stack instructions lower into a straight-line Sinter function.
The input lanes are words of view zero. Register zero is the token and
register one contains the zero byte offset. -/
structure Builder where
  stack : List VReg := []
  slots : Array SinterSlot
  types : Array ValTy := #[.tok,.i64]

def Builder.push (b : Builder) (rest : List VReg) (f : VReg → SinterSlot) : Option Builder := do
  guard (b.types.size < 65534)
  let dst := b.types.size.toUInt16
  return ⟨dst :: rest,b.slots.push (f dst),b.types.push .i64⟩

def lower (b : Builder) (op : Instr) : Option Builder :=
  match op,b.stack with
  | .load i,s => b.push s fun d => .sliceLoad .w64 true d 0 1 0 (8*i.val).toUInt32
  | .push x,s => b.push s fun d => .const64 .i64 d x
  | .add,y::x::s => b.push s fun d => .alu .add64 d x y
  | .mul,y::x::s => b.push s fun d => .alu .mul64 d x y
  | .madd,z::y::x::s => do
    let p ← b.push s fun d => .alu .mul64 d x y
    p.push s fun d => .alu .add64 d b.types.size.toUInt16 z
  | _,_ => none

def moduleFor (id : UInt32) (block : Block) : Option SinterModule := do
  let b ← block.code.foldlM lower {slots := #[.observePt id 0,.const64 .i64 1 0]}
  let [v] := b.stack | none
  let body := b.slots.push (.ret .i64 v 0)
  let fn := SinterFunc.ofSlots "delta" 0 .i64 b.types #[⟨0,body.size.toUInt32,0,0,0⟩] body #[]
  return {funcs := #[fn],entryFunc := 0}

structure Artifact where
  buf : CodeBuf
  entry : Nat
  site : ObserveEntry

def emitObject (isa : ISA) (id : UInt32) (block : Block) : Option (CodeBuf × Nat) := do
  let m ← moduleFor id block
  match isa with
    | .x64 => do
      let (bytes,w) ← X64.emitModuleX64 m
      let f ← w.funcs[0]?
      pure (({bytes,obs := w.observeTable} : CodeBuf),f.entryOff)
    | .arm64 => do
      let (bytes,w) ← Arm64.emitModuleArm64 m
      let f ← w.funcs[0]?
      pure (({bytes,obs := w.observeTable} : CodeBuf),f.entryOff)

def emitNative (isa : ISA) (id : UInt32) (block : Block) : Option Artifact :=
  (emitObject isa id block).bind fun (buf,entry) =>
    (buf.obs.find? (fun e => e.obsId == id)).bind fun site =>
      if site.nativeOff.toNat < buf.size ∧ entry < buf.size then some ⟨buf,entry,site⟩ else none

def artifact (isa : ISA) (id : UInt32) (a : CodeSlab) :=
  a[id.toNat]?.bind (emitNative isa id)

def Artifact.Valid (a : Artifact) (id : UInt32) :=
  a.site ∈ a.buf.obs ∧ a.site.obsId = id ∧ a.site.nativeOff.toNat < a.buf.size ∧ a.entry < a.buf.size

theorem artifact_valid {isa : ISA} {id : UInt32} {slab : CodeSlab} {a : Artifact}
    (h : artifact isa id slab = some a) : a.Valid id := by
  obtain ⟨b,_,ok⟩ := Option.bind_eq_some_iff.mp h
  unfold emitNative at ok
  obtain ⟨⟨buf,entry⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨site,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i bounds
    cases ok
    exact ⟨Array.mem_of_find?_eq_some found,beq_iff_eq.mp (Array.find?_some
      (p := fun e : ObserveEntry => e.obsId == id) found),bounds⟩
  · contradiction

/-- Only emit a replacement if the actual write log touched this declaration. -/
def rebuild (isa : ISA) (pool : Store) (s : Snapshot) (ds : List ΔEdit) (id : UInt32) :=
  let ws := liveLog pool s (ds.flatMap flatten)
  if ws.any (fun w => w.1 == id.toNat) then artifact isa id (ws.foldl write s.slab) else none

theorem rebuild_fresh {isa : ISA} {pool : Store} {s : Snapshot} {ds : List ΔEdit}
    {id : UInt32} {buf : Artifact} (h : rebuild isa pool s ds id = some buf) :
    (∃ b, (id.toNat,b) ∈ audit s.graph (ds.flatMap flatten)) ∧
    artifact isa id (compile ((ds.flatMap flatten).foldl edit s.graph)) = some buf := by
  unfold rebuild at h
  dsimp only at h
  split at h
  · rename_i dirty
    rw [log_eq,List.any_eq_true] at dirty
    obtain ⟨⟨i,b⟩,mem,eq⟩ := dirty
    have e : i = id.toNat := beq_iff_eq.mp eq
    subst i
    rw [replay_live,stream_fresh] at h
    exact ⟨⟨b,mem⟩,h⟩
  · contradiction

structure Version where
  base : Nat
  code : Artifact

def Version.entry (v : Version) := v.base + v.code.entry
def Version.limit (v : Version) := v.base + v.code.buf.size
def Version.word (v : Version) (off : Nat) := CodeBuf.readU32LE v.code.buf.bytes off
def Version.octet (v : Version) (off : Nat) := v.code.buf.bytes.get! off

structure Edit (isa : ISA) where
  pool : Store
  s : Snapshot
  changes : List ΔEdit
  id : UInt32
  old : Version
  new : Version
  table : Cell
  before : artifact isa id s.slab = some old.code
  after : rebuild isa pool s changes id = some new.code
  inactive : old.limit ≤ new.base ∨ new.limit ≤ old.base
  aligned : table % 8 = 0

variable {isa : ISA}
def Edit.slot (d : Edit isa) := d.table + 8*d.id.toNat

theorem Edit.sites (d : Edit isa) : d.old.code.Valid d.id ∧ d.new.code.Valid d.id :=
  ⟨artifact_valid d.before,artifact_valid (rebuild_fresh d.after).2⟩

theorem Edit.distinct (d : Edit isa) : d.old.entry ≠ d.new.entry := by
  have u := d.sites.1.2.2.2
  have v := d.sites.2.2.2.2
  have p := d.inactive
  unfold Version.entry
  unfold Version.limit at p
  omega

def Edit.Fresh (d : Edit isa) :=
  (∃ b, (d.id.toNat,b) ∈ audit d.s.graph (d.changes.flatMap flatten)) ∧
  artifact isa d.id (compile ((d.changes.flatMap flatten).foldl edit d.s.graph)) = some d.new.code

/-- Eight equal little-endian byte observations determine the pointer.
The scalar atomicity premise below is uniform source identity, not
value equality. The byte model alone allows different sources. -/
private theorem octets {u v : Event} (addr : u.addr = v.addr)
    (bu : u.value < 2^64) (bv : v.value < 2^64)
    (eq : ∀ j, j < 8 → u.byte (u.addr+j) = v.byte (u.addr+j)) : u.value = v.value := by
  have digit (j : Nat) (lt : j < 8) :
      (u.value / 2^(8*j)) % 256 = (v.value / 2^(8*j)) % 256 := by
    have p := congrArg UInt8.toNat (eq j lt)
    simp only [Event.byte,← addr,Nat.add_sub_cancel_left,Nat.shiftRight_eq_div_pow] at p
    exact p
  have rem (fuel n : Nat) (le : n + fuel = 8) : u.value / 2^(8*n) = v.value / 2^(8*n) := by
    induction fuel generalizing n with
    | zero =>
      have e : n = 8 := by omega
      subst n
      exact (Nat.div_eq_of_lt bu).trans (Nat.div_eq_of_lt bv).symm
    | succ fuel ih =>
      have next := ih (n+1) (by omega)
      rw [Nat.mul_succ, Nat.pow_add, ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at next
      have p := digit n (by omega)
      omega
  simpa using rem 8 0 rfl

variable {E : Type} {g : ImmExec E} {d : Edit isa}

structure Publication (g : ImmExec E) (slot : Cell) (v : Version) (pub : E) : Prop where
  release : g.L pub
  address : (g.ev pub).addr = slot
  width : (g.ev pub).width = .b8
  pointer : (g.ev pub).value = v.entry

structure Table (g : ImmExec E) (d : Edit isa) where
  old : E
  new : E
  previous : Publication g d.slot d.old old
  publish : Publication g d.slot d.new new
  exclusive : ∀ w, g.Write d.slot w → w = old ∨ w = new
  order : g.coAt d.slot old new

structure Reader (g : ImmExec E) (slot : Cell) (load : E) : Prop where
  acquire : g.A load
  address : (g.ev load).addr = slot
  width : (g.ev load).width = .b8
  bounded : (g.ev load).value < 2^64
  scalar : ∀ j, j < 8 → g.src (slot+j) load = g.src slot load
  remote : ¬g.same (g.src slot load) load

variable {r : E}

theorem Reader.read {slot : Cell} (a : Reader g slot r) (j : Nat) (lt : j < 8) :
    g.Read (slot+j) r :=
  ⟨a.acquire.1,by simp [Event.covers,Event.byteWidth,a.address,a.width,Width.bytes,lt]⟩

theorem Reader.select (t : Table g d) (a : Reader g d.slot r) (wf : g.WF)
    (small : d.old.entry < 2^64 ∧ d.new.entry < 2^64) :
    ((g.ev r).value = d.old.entry ∧ g.rfe t.old r) ∨
    ((g.ev r).value = d.new.entry ∧ g.rfe t.new r) := by
  have first : g.Read d.slot r := a.read 0 (by decide)
  have select {v : Version} {p : E} (pub : Publication g d.slot v p)
      (fit : v.entry < 2^64) (src : g.src d.slot r = p) :
      (g.ev r).value = v.entry ∧ g.rfe p r := by
    refine ⟨Eq.trans ?_ pub.pointer,⟨d.slot,first,src⟩,src ▸ a.remote⟩
    apply octets (a.address.trans pub.address.symm) a.bounded (pub.pointer.symm ▸ fit)
    intro j lt
    rw [a.address]
    exact (wf.rf (show g.rfAt (d.slot+j) p r from ⟨a.read j lt,(a.scalar j lt).trans src⟩)).2.symm
  rcases t.exclusive _ (wf.reads d.slot r first).1 with u|u
  · exact .inl (select t.previous small.1 u)
  · exact .inr (select t.publish small.2 u)

end Sinter.Memory.Splice

namespace Sinter.Memory.Splice
open ImmExec Sinter.Core.Delta
variable {E : Type}

namespace Arm

/-- One complete image installation. DC/IC are indexed by cache line,
so several words can share one pair. The writer uses one pair of DSBs
for the entire image. Finality forbids reuse while a reader can be live. -/
structure Install (a : FetchExec E) (v : Version) (pub : E) where
  write : Nat → E
  dc : Nat → E
  ic : Nat → E
  first : E
  second : E
  dsb1 : a.g.isK .dsb first
  dsb2 : a.g.isK .dsb second
  publish : a.g.po second pub
  image : v.base % 4 = 0 ∧ v.code.buf.size % 4 = 0
  words : ∀ off, off % 4 = 0 → off+4 ≤ v.code.buf.size →
    let w := write off
    let line := (v.base + off) >>> a.lineBits
    a.g.W w ∧ (a.g.ev w).addr = v.base + off ∧ (a.g.ev w).width = .b4 ∧
    (a.g.ev w).value = (v.word off).toNat ∧
    a.g.isK .dc (dc line) ∧ a.g.isK .ic (ic line) ∧
    (a.g.ev (dc line)).addr >>> a.lineBits = line ∧
    (a.g.ev (ic line)).addr >>> a.lineBits = line ∧
    a.g.po w (dc line) ∧ a.g.po (dc line) first ∧ a.g.po first (ic line) ∧ a.g.po (ic line) second
  retained : ∀ off, off % 4 = 0 → off+4 ≤ v.code.buf.size →
    ∀ w, a.g.W w → (a.g.ev w).addr = v.base + off → w = write off ∨ a.g.co w (write off)

structure Worker (a : FetchExec E) (slot : Cell) where
  load : E
  sync : E
  enter : E
  reader : Reader a.g slot load
  isb : a.g.isK .isb sync
  test : a.g.ctrl load sync
  branch : a.fpo sync enter
  target : a.pc enter = (a.g.ev load).value

variable {a : FetchExec E} {slot : Cell} {v : Version} {pub : E}

/-- The choice of generation is outside both quantifiers. All subsequent
fetches within the chosen image see its exact installed words. -/
def Complete (a : FetchExec E) (worker : Worker a slot) (v : Version) : Prop :=
  a.pc worker.enter = v.entry ∧
  ∀ j off, a.fpo worker.sync j → a.pc j = v.base + off → off < v.code.buf.size →
    ∃ w, a.irf w j ∧ (a.g.ev w).width = .b4 ∧ (a.g.ev w).value = (v.word off).toNat

private theorem within (off size : Nat) (a : off % 4 = 0) (b : size % 4 = 0)
    (i : off < size) : off + 4 ≤ size := by omega

theorem installed (h : IfetchConsistent a) (ins : Install a v pub) (p : Publication a.g slot v pub)
    (worker : Worker a slot) (ptr : (a.g.ev worker.load).value = v.entry)
    (edge : a.g.rfe pub worker.load) : Complete a worker v := by
  refine ⟨worker.target.trans ptr,?_⟩
  intro j off resumed pc inside
  have wordPC := h.aligned j
  obtain ⟨base,size⟩ := ins.image
  rw [pc,Nat.add_mod,base,Nat.zero_add,Nat.mod_mod] at wordPC
  have aligned : off % 4 = 0 := wordPC
  have fits := within off v.code.buf.size aligned size inside
  obtain ⟨w,addr,width,word,dc,ic,line1,line2,b,c,d,e⟩ := ins.words off aligned fits
  let line := (v.base + off) >>> a.lineBits
  have s : a.HotSplice (ins.write off) j :=
    ⟨ins.dc line,ins.first,ins.ic line,ins.second,pub,worker.load,worker.sync,w,
      addr.trans pc.symm,dc,ins.dsb1,ic,ins.dsb2,p.release,worker.reader.acquire,worker.isb,
      by unfold FetchExec.scl; rw [addr]; exact line1.symm,
      line1.trans line2.symm,b,c,d,e,ins.publish,edge,worker.test,resumed⟩
  refine ⟨ins.write off,hotSplice_fetches_patch h s ?_,width,word⟩
  exact fun u wr atPc => ins.retained off aligned fits u wr (atPc.trans pc)

theorem Complete.entryWord {worker : Worker a slot} {id : UInt32} (h : Complete a worker v)
    (valid : v.code.Valid id) :
    ∃ w, a.irf w worker.enter ∧ (a.g.ev w).width = .b4 ∧
      (a.g.ev w).value = (v.word v.code.entry).toNat :=
  h.2 _ _ worker.branch h.1 valid.2.2.2

/-- No assumption that the worker saw the latest publication. In
particular, a worker can still enter the retained old arena. -/
theorem hotSplice_end_to_end (d : Edit .arm64) (h : IfetchConsistent a)
    (t : Table a.g d) (old : Install a d.old t.old) (new : Install a d.new t.new)
    (fit : d.old.entry < 2^64 ∧ d.new.entry < 2^64) :
    d.Fresh ∧ ∀ w : Worker a d.slot, Complete a w d.old ∨ Complete a w d.new := by
  refine ⟨rebuild_fresh d.after,?_⟩
  intro w
  rcases w.reader.select t h.wf fit with ⟨p,e⟩|⟨p,e⟩
  · exact .inl (installed h old t.previous w p e)
  · exact .inr (installed h new t.publish w p e)

theorem after_publication (d : Edit .arm64) (h : IfetchConsistent a)
    (t : Table a.g d) (old : Install a d.old t.old) (new : Install a d.new t.new)
    (fit : d.old.entry < 2^64 ∧ d.new.entry < 2^64) (w : Worker a d.slot)
    (target : a.pc w.enter = d.new.entry) : Complete a w d.new := by
  rcases (hotSplice_end_to_end d h t old new fit).2 w with stale|fresh
  · exact False.elim (d.distinct (stale.1.symm.trans target))
  · exact fresh

end Arm

namespace X86
variable {g : ImmExec E} {slot : Cell} {v : Version} {pub : E}

/-- The store-buffer model has no speculative instruction fetch. At a
serialized dispatch we model instruction bytes as coherent reads. Each
byte can have a different writer. -/
structure Install (g : ImmExec E) (v : Version) (pub : E) where
  write : Nat → E
  image : ∀ j, j < v.code.buf.size →
    g.Write (v.base+j) (write j) ∧ (g.ev (write j)).byte (v.base+j) = v.octet j ∧
    g.po (write j) pub
  retained : ∀ j, j < v.code.buf.size → ∀ i, g.Write (v.base+j) i →
    i = write j ∨ g.coAt (v.base+j) i (write j)

structure Worker (g : ImmExec E) (slot : Cell) where
  load : E
  enter : E
  reader : Reader g slot load
  target : (g.ev enter).addr = (g.ev load).value
  fetch : g.Read (g.ev enter).addr enter
  resume : g.po load enter

def Complete (g : ImmExec E) (w : Worker g slot) (v : Version) : Prop :=
  (g.ev w.enter).addr = v.entry ∧
    ∀ j i, j < v.code.buf.size → g.po w.load i → g.Read (v.base+j) i →
      (g.ev i).byte (v.base+j) = v.octet j

theorem Complete.entryByte {w : Worker g slot} {id : UInt32} (h : Complete g w v)
    (valid : v.code.Valid id) :
    (g.ev w.enter).byte v.entry = v.octet v.code.entry :=
  h.2 _ _ valid.2.2.2 w.resume (show g.Read v.entry w.enter from h.1 ▸ w.fetch)

theorem installed (tr : TsoMachine.Trace g) (ins : Install g v pub) (p : Publication g slot v pub)
    (w : Worker g slot) (ptr : (g.ev w.load).value = v.entry)
    (edge : g.rfe pub w.load) : Complete g w v := by
  refine ⟨w.target.trans ptr,?_⟩
  intro j i bound resumed read
  obtain ⟨source,value,prior⟩ := ins.image j bound
  obtain ⟨write,eq⟩ := tr.labels.reads _ _ read
  rcases ins.retained j bound _ write with e|e
  · rw [← eq,e,value]
  · have fr : g.fr i (ins.write j) := ⟨v.base+j,_,⟨read,rfl⟩,e⟩
    exact False.elim (tr.global.square
      (.inl (.inl (.inl ⟨prior,.inr (.inl p.release.1)⟩))) (.inl (.inl (.inr edge)))
      (.inl (.inl (.inl (Tso.readFirst w.reader.acquire.1 resumed)))) (.inl (.inr fr)))

theorem hotSplice_end_to_end (d : Edit .x64) (tr : TsoMachine.Trace g)
    (t : Table g d) (old : Install g d.old t.old) (new : Install g d.new t.new)
    (fit : d.old.entry < 2^64 ∧ d.new.entry < 2^64) :
    d.Fresh ∧ ∀ w : Worker g d.slot, Complete g w d.old ∨ Complete g w d.new := by
  refine ⟨rebuild_fresh d.after,?_⟩
  intro w
  rcases w.reader.select t tr.labels fit with ⟨p,e⟩|⟨p,e⟩
  · exact .inl (installed tr old t.previous w p e)
  · exact .inr (installed tr new t.publish w p e)

theorem after_publication (d : Edit .x64) (tr : TsoMachine.Trace g)
    (t : Table g d) (old : Install g d.old t.old) (new : Install g d.new t.new)
    (fit : d.old.entry < 2^64 ∧ d.new.entry < 2^64) (w : Worker g d.slot)
    (target : (g.ev w.enter).addr = d.new.entry) : Complete g w d.new := by
  rcases (hotSplice_end_to_end d tr t old new fit).2 w with stale|fresh
  · exact False.elim (d.distinct (stale.1.symm.trans target))
  · exact fresh

end X86
end Sinter.Memory.Splice
