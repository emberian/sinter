/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.DirectHeap
import Sinter.Cert.UpfrontRelocationSound
import Sinter.Cert.CfgX86Memory

/-! Word capabilities, native address refinement, and local code layout.
    The two pointer kinds deliberately have different introduction rules. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Sinter.Core
open Sinter.Ir Sinter.Ir.Slab Sinter.Backend

structure TypedHeapPtr (arenaBase arenaLen : UInt64) (minSize : Nat) where
  offset : UInt64
  fits : offset.toNat + minSize ≤ arenaLen.toNat
  aligned : offset.toNat % 8 = 0
  baseAligned : arenaBase.toNat % 8 = 0
  noWrap : arenaBase.toNat + arenaLen.toNat ≤ 2^64

def typedPtr? (b n : UInt64) (size : Nat) (x : UInt64) : Option (TypedHeapPtr b n size) :=
  if h : x.toNat + size ≤ n.toNat ∧ x.toNat % 8 = 0 ∧
      b.toNat % 8 = 0 ∧ b.toNat + n.toNat ≤ 2^64 then
    some ⟨x,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

structure GuestSfiSlice (viewId : UInt16) where
  views : Array ArenaView
  view : ArenaView
  lookup : views[viewId.toNat]? = some view
  wf : view.wf = true

inductive MemCap where
  | heap {v : ArenaView} {size : Nat} (ptr : TypedHeapPtr v.basePtr v.byteLen size)
      (wf : v.wf = true) (mask : ∃ k : Nat, v.maskPow2Minus1.toNat = 2^k - 1)
  | guest {id : UInt16} (slice : GuestSfiSlice id)

theorem GuestSfiSlice.confined {id : UInt16} (s : GuestSfiSlice id) (i : UInt64)
    (d : UInt32) (w : MemWidth) :
    s.view.maskedOff i d + w.bytes ≤ s.view.bytes.size :=
  s.view.maskedOff_in_bounds s.wf i d w

/-- A capability applies to the bound virtual register, at the selected
    arena in the input state. Numeric coincidence of view IDs is insufficient. -/
def MemCap.bound (st : ExecState) (idx : VReg) : MemCap → Prop
  | .heap (v := v) p _ _ => st.arenas[0]? = some v ∧ idx.toNat < st.regs.size ∧
      rdReg st.regs idx = p.offset
  | .guest g => st.arenas = g.views

/-- Arm's public heap encoder uses an indexed load at displacement
    zero. For a certified header access split that addressing mode
    across ADD and an unsigned-offset memory instruction. -/
def armHeader (plan : AllocPlan) (reg idx : VReg) (store : Bool) : Option Encoding := do
  let .physGpr i := plan.locOf idx | none
  let .physGpr j := plan.locOf reg | none
  let data := Arm64.physGprOf j
  return Encoding.word (Arm64.encAddReg true 13 Arm64.heapBase (Arm64.physGprOf i)) ++
    Encoding.word (if store then Arm64.encStr64UOff data 13 0 else Arm64.encLdr64UOff data 13 0)

/-- The private entry point is reachable only through a heap witness.
    Even guest view zero uses the normal sandbox entry point. -/
def MemCap.emitWord (cap : MemCap) (arm store : Bool) (fn : SinterFunc)
    (plan : AllocPlan) (reg idx tok next : VReg) (d : UInt32)
    {st : ExecState} (_bound : cap.bound st idx) : Option Encoding :=
  let slot := fun id => if store then SinterSlot.sliceStore .w64 next id idx reg tok d
    else .sliceLoad .w64 true reg id idx tok d
  match cap with
  | .heap (size := n) _ _ _ =>
    if preservesPin arm plan ∧ d.toNat + 8 ≤ n ∧ d.toNat % 8 = 0 ∧ d < 32768 then
      if arm && d == 0 then armHeader plan reg idx store
      else if arm then Arm64.heapBodySlot? fn plan #[] 0 (slot 0)
      else X64.heapBodySlot? fn plan #[] 0 (slot 0)
    else none
  | .guest (id := id) _ =>
    if arm then Arm64.emitBodySlot? fn plan #[] 0 (slot id)
    else X64.emitBodySlot? fn plan #[] 0 (slot id)

theorem guest_emit {id : UInt16} (g : GuestSfiSlice id) (arm store : Bool) (fn : SinterFunc)
    (plan : AllocPlan) (reg idx tok next : VReg) (d : UInt32)
    {st : ExecState} (h : (MemCap.guest g).bound st idx) :
    let slot := if store then SinterSlot.sliceStore .w64 next id idx reg tok d
      else .sliceLoad .w64 true reg id idx tok d
    (MemCap.guest g).emitWord arm store fn plan reg idx tok next d h =
      if arm then Arm64.emitBodySlot? fn plan #[] 0 slot
      else X64.emitBodySlot? fn plan #[] 0 slot := rfl

structure HeapWord (v : ArenaView) (d : UInt32) where
  size : Nat
  ptr : TypedHeapPtr v.basePtr v.byteLen size
  field : d.toNat + 8 ≤ size
  aligned : d.toNat % 8 = 0
  wf : v.wf = true
  mask : ∃ k : Nat, v.maskPow2Minus1.toNat = 2^k - 1

namespace HeapWord
variable {v : ArenaView} {d : UInt32} (p : HeapWord v d)

def off := p.ptr.offset.toNat + d.toNat
def addr := v.basePtr.toBitVec + p.ptr.offset.toBitVec + d.toUInt64.toBitVec

theorem bytes (value : UInt64) :
    v.maskedOff p.ptr.offset d = p.off ∧ p.off + 8 ≤ v.bytes.size ∧
    v.readMasked .w64 true p.ptr.offset d = baReadU64LE v.bytes p.off ∧
    v.writeMasked .w64 p.ptr.offset d value =
      {v with bytes := baWriteU64LE v.bytes p.off value} := by
  obtain ⟨_,hm⟩ := p.mask
  exact Cert.DirectHeap.direct_word _ _ _ _ p.wf hm
    (by have := p.ptr.fits; have := p.field; omega)

theorem addr_valid : p.addr.toNat = v.basePtr.toNat + p.off ∧
    p.addr.toNat + 8 ≤ 2^64 ∧ p.addr.toNat % 8 = 0 := by
  have := p.ptr.noWrap
  have := p.ptr.fits
  have := p.field
  have := p.ptr.aligned
  have := p.ptr.baseAligned
  have := p.aligned
  simp only [addr,off,BitVec.toNat_add,UInt64.toNat_toBitVec,UInt32.toNat_toUInt64]
  omega

theorem masked : v.basePtr.toBitVec +
    ((p.ptr.offset.toBitVec + d.toUInt64.toBitVec) &&& v.maskPow2Minus1.toBitVec) = p.addr := by
  rw [addr,BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  change v.maskedOff p.ptr.offset d = _
  rw [(p.bytes 0).1]
  have := p.ptr.fits
  have := p.field
  have := v.byteLen.toNat_lt
  simp only [off,BitVec.toNat_add,UInt64.toNat_toBitVec,UInt32.toNat_toUInt64]
  omega

end HeapWord

namespace Layout

theorem canonical {ks : List Key} {i j : Nat} {k : Key}
    (a : ks[i]? = some k) (b : ks[j]? = some k) :
    (entries ks)[i]? = some (offset k ks.eraseDups) ∧
    (entries ks)[i]? = (entries ks)[j]? ∧ (blocks ks)[i]? = (blocks ks)[j]? := by
  simp [entries,blocks,a,b]

/-- Changing a call target to an alias preserves the actual patched word,
    including range checks and the place-dependent displacement. -/
theorem alias_field {ks : List Key} {i j : Nat} {k : Key}
    (a : ks[i]? = some k) (b : ks[j]? = some k) (site : Nat) (kind : Reloc) (val : UInt32) :
    CodeBuf.Field (entries ks) (blocks ks) ⟨site,.func i,kind⟩ val ↔
    CodeBuf.Field (entries ks) (blocks ks) ⟨site,.func j,kind⟩ val := by
  simp only [CodeBuf.Field,(canonical a b).2.1]

theorem link_patches {ks : List Key} {out : CodeBuf} (ok : link ks = some out) :
    CodeBuf.Patches (entries ks) (blocks ks) {pack ks with fixups := #[]}
      (pack ks).fixups.toList out :=
  CodeBuf.resolve_patches ok

theorem packed_size (ks : List Key) :
    (pack ks).size = (ks.eraseDups.map (·.bytes.length)).sum := by
  suffices ∀ (xs : List Key) (b : CodeBuf),
      (xs.foldl (appendKey ks) b).size = b.size + (xs.map (·.bytes.length)).sum by
    simpa [pack,CodeBuf.empty,CodeBuf.size] using this ks.eraseDups (CodeBuf.empty 0)
  intro xs
  induction xs with
  | nil => simp
  | cons k t ih =>
    intro b
    rw [List.foldl_cons,ih]
    simp [appendKey,CodeBuf.size,Nat.add_assoc]
    exact List.size_toArray

theorem linked_size {ks : List Key} {out : CodeBuf} (ok : link ks = some out) :
    out.size = (ks.eraseDups.map (·.bytes.length)).sum :=
  (CodeBuf.resolve_preserves ok).1.trans (packed_size ks)


/-- Redirecting the symbolic indices as well as their logical entries
    gives the very same ordered patch trace (including internal jumps). -/
def representative (ks : List Key) (i : Nat) : Nat :=
  match ks[i]? with
  | some k => ks.idxOf k
  | none => i

def redirect (ks : List Key) (f : Fixup) : Fixup :=
  {f with target := match f.target with
    | .func i => .func (representative ks i)
    | .block i j => .block (representative ks i) j}

theorem representative_eq (ks : List Key) (i : Nat) :
    (entries ks)[representative ks i]? = (entries ks)[i]? ∧
    (blocks ks)[representative ks i]? = (blocks ks)[i]? := by
  unfold representative
  cases eq : ks[i]? with
  | none => exact ⟨rfl,rfl⟩
  | some k =>
    have h := List.idxOf_lt_length_iff.mpr (List.mem_of_getElem? eq)
    exact (canonical (by rw [List.getElem?_eq_getElem h,List.getElem_idxOf]) eq).2

theorem redirect_patches {ks : List Key} {a out : CodeBuf} {fs : List Fixup}
    (p : CodeBuf.Patches (entries ks) (blocks ks) a fs out) :
    CodeBuf.Patches (entries ks) (blocks ks) a (fs.map (redirect ks)) out := by
  induction p with
  | nil => exact .nil _
  | @cons b f fs out v fits field rest ih =>
    exact .cons v fits (by
      cases f with
      | mk site target kind =>
        cases target <;> simp only [redirect,CodeBuf.Field,(representative_eq ks _).1,
          (representative_eq ks _).2] at * <;> exact field) ih

theorem packed_bytes (ks : List Key) :
    (pack ks).bytes.data.toList = ks.eraseDups.flatMap Key.bytes := by
  suffices ∀ (xs : List Key) (b : CodeBuf), (xs.foldl (appendKey ks) b).bytes.data.toList =
      b.bytes.data.toList ++ xs.flatMap Key.bytes by
    simpa [pack,CodeBuf.empty] using this ks.eraseDups (CodeBuf.empty 0)
  intro xs
  induction xs with
  | nil => simp
  | cons k t ih =>
    intro b
    rw [List.foldl_cons,ih]
    simp [appendKey,List.append_assoc]

theorem body_at {ks : List Key} {i : Nat} {k : Key} (h : ks[i]? = some k) :
    ∃ pre post : List UInt8, (entries ks)[i]? = some pre.length ∧
      (pack ks).bytes.data.toList = pre ++ k.bytes ++ post := by
  rw [(canonical h h).1,packed_bytes]
  have mem := List.mem_eraseDups.mpr (List.mem_of_getElem? h)
  generalize ks.eraseDups = xs at mem ⊢
  induction xs with
  | nil => contradiction
  | cons p ps ih =>
    by_cases eq : k = p
    · subst p; exact ⟨[],_,by simp [offset],rfl⟩
    · obtain ⟨pre,post,pos,bytes⟩ := ih ((List.mem_cons.mp mem).resolve_left eq)
      refine ⟨p.bytes ++ pre,post,?_,?_⟩
      · simp [offset,eq,Option.some.inj pos]
      · simp [bytes,List.append_assoc]

/-- Successful folding exposes a partition witness for every original
    entry and the patch trace with every call redirected to a first owner. -/
theorem fold_sound {ps : Array (CodeBuf × List Nat)} {f : Folded}
    (h : foldIdenticalProcs ps = some f) :
    ∃ ks, ps.toList.zipIdx.mapM (fun ((b,ls),i) => normalize i b ls) = some ks ∧
      f.addresses = entries ks ∧
      f.code.size = (ks.eraseDups.map (·.bytes.length)).sum ∧
      f.saved = (ks.map (·.bytes.length)).sum - f.code.size ∧
      CodeBuf.Patches f.addresses (blocks ks) {pack ks with fixups := #[]}
        ((pack ks).fixups.toList.map (redirect ks)) f.code ∧
      ∀ (i : Nat) (k : Key), ks[i]? = some k → ∃ pre post : List UInt8,
        f.addresses[i]? = some pre.length ∧ (pack ks).bytes.data.toList = pre ++ k.bytes ++ post := by
  simp only [foldIdenticalProcs,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨ks,hn,out,hl,rfl⟩ := h
  exact ⟨ks,hn,rfl,linked_size hl,rfl,redirect_patches (link_patches hl),fun _ _ e => body_at e⟩

/-- Each chunk ends just before the conditional bounds trap (carry set
    on x86, carry clear on Arm). The final RET prevents fall-through.
    Work backwards so the short branch always knows its exact distance. -/
def ret (arm : Bool) := if arm then Encoding.word Arm64.encRet else X64.encRet
def pad (arm : Bool) := if arm then Encoding.word Arm64.encBrk else X64.encUd2

open Cert.Cfg

def jb (off : X.Rel) :=
  ((X.jcc .b off).map UInt8.ofBitVec).encode Encoding.one

def blo (k : BitVec 19) : UInt32 := .ofBitVec (0x54000003#32 ||| (k.setWidth 32 <<< 5))

def branch11 (arm : Bool) (n : Nat) : Option Encoding :=
  if arm then
    if n % 4 = 0 ∧ n + 4 < 1048576 then
      some (Encoding.word (blo (.ofNat 19 ((n+4)/4))))
    else none
  else if n < 128 then some (jb (.inl (.ofInt n)))
  else if n < 2147483648 then some (jb (.inr (.ofInt n)))
  else none

def hot (arm : Bool) : List (List UInt8) → Option Encoding
  | [] => some (ret arm)
  | chunk :: more => do
    guard (!arm || chunk.length % 4 == 0)
    let tail ← hot arm more
    let jump ← branch11 arm tail.length
    return chunk.encode Encoding.one ++ jump ++ tail

def shareTrap11 (arm : Bool) (chunks : List (List UInt8)) : Option CodeBuf := do
  let body ← hot arm chunks
  return (if chunks.isEmpty then body else body ++ pad arm).write (CodeBuf.empty 0)

inductive ToPad (arm : Bool) : List (List UInt8) → List UInt8 → Prop
  | last : ToPad arm [] (ret arm).view
  | cons {c cs tail j} (atPad : branch11 arm tail.length = some j)
      (rest : ToPad arm cs tail) : ToPad arm (c :: cs) (c ++ j.view ++ tail)

theorem hot_sound {a : Bool} {cs : List (List UInt8)} {e : Encoding}
    (ok : hot a cs = some e) : ToPad a cs e.view := by
  induction cs generalizing e with
  | nil => cases ok; exact .last
  | cons c cs ih =>
    simp only [hot,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,t,ht,j,hj,rfl⟩ := ok
    have eq : (c.encode Encoding.one).view = c := by
      rw [Encoding.view_encode]
      change c.flatMap (fun x => [x]) = c
      simp
    rw [Encoding.view_append,Encoding.view_append,eq]
    exact .cons (by rw [Encoding.view_length]; exact hj) (ih ht)

theorem shared_tail {a : Bool} {c : List UInt8} {cs : List (List UInt8)} {out : CodeBuf}
    (ok : shareTrap11 a (c::cs) = some out) :
    ∃ body, ToPad a (c::cs) body ∧ out.bytes.data.toList = body ++ (pad a).view := by
  obtain ⟨e,h,he⟩ := Option.bind_eq_some_iff.mp ok
  cases he
  exact ⟨_,hot_sound h,Encoding.view_append e (pad a)⟩

/-- The caller supplies the fall-through chunks between known trap-11
    sites. Matching the whole input keeps an opcode in an immediate from
    being mistaken for a trap. Chunks must be position independent. -/
def inline11 (arm : Bool) (chunks : List (List UInt8)) : List UInt8 :=
  let skip := if arm then Encoding.word 0x54000042 else X64.encJcc 3 true 2
  chunks.flatMap (· ++ (skip ++ pad arm).view) ++ (ret arm).view

def outlineTrap11 (arm : Bool) (b : CodeBuf) (chunks : List (List UInt8)) : Option CodeBuf :=
  if b.fixups.isEmpty && b.obs.isEmpty && !chunks.isEmpty &&
      b.bytes.data.toList == inline11 arm chunks then
    (shareTrap11 arm chunks).filter (fun out => out.size < b.size)
  else none

theorem outline_sound {a : Bool} {b out : CodeBuf} {cs : List (List UInt8)}
    (ok : outlineTrap11 a b cs = some out) :
    b.bytes.data.toList = inline11 a cs ∧ out.size < b.size ∧
      ∃ body, ToPad a cs body ∧ out.bytes.data.toList = body ++ (pad a).view := by
  unfold outlineTrap11 at ok
  split at ok
  · rename_i check
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at check
    cases cs with
    | nil => simp at check
    | cons c cs =>
      cases h : shareTrap11 a (c::cs) with
      | none => simp [h] at ok
      | some t =>
        simp [h,Option.filter] at ok
        obtain ⟨smaller,rfl⟩ := ok
        exact ⟨check.2,smaller,shared_tail h⟩
  · contradiction

end Layout
export Layout (foldIdenticalProcs shareTrap11 outlineTrap11)
end Sinter.Core

namespace Sinter.Core.Native
open Sinter.Cert Sinter.Cert.Cfg Sinter.Ir Sinter.Backend ZellicX86
open ZellicX86.Decode Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

abbrev Word := BitVec 64
abbrev Bytes := List Byte
def feed (f : Nat → Option Byte) (xs : Bytes) := fun i =>
  if h : i < xs.length then some xs[i] else f i

theorem feed_eq {f : Nat → Option Byte} {xs : Bytes} (h : FetchMatches f xs) :
    feed f xs = f := by
  funext i
  unfold feed
  split
  · exact (h _ _).symm
  · rfl

def XRun (s : State) (n : Nat) (P : State → Prop) :=
  ∀ o t, ∃ u k, runX64Steps X.prof o n s t = some (u,k) ∧ P u

theorem consX {s : State} {n : Nat} {P Q : State → Prop} (h : X.One s P)
    (rest : ∀ u, P u → XRun u n Q) : XRun s (1+n) Q := by
  intro o k
  obtain ⟨u,i,hu,pu⟩ := h o k
  obtain ⟨v,j,hv,pv⟩ := rest u pu o i
  exact ⟨v,j,by rw [runX64Steps_add,hu]; exact hv,pv⟩

abbrev AtX (s : State) := BytesAt X.prof.feat s s.cpu.rip

theorem moreX {s t : State} {g : Gprs} {xs ys : Bytes}
    (h : StateAt s t (s.cpu.rip.add xs.length) g) (bs : AtX s (xs ++ ys)) : AtX t ys := by
  unfold AtX
  rw [h.rip_eq]
  exact h.bytesAt bs.append_right

theorem permX {s t : State} {pc : Word} {g : Gprs} {a : Word} {acc : Access}
    (h : StateAt s t pc g) (ok : X.Access8 s a acc) : X.Access8 t a acc := by
  unfold X.Access8
  rw [h.proc_eq,h.pkru_eq]
  exact ok

/-- Destination/source R12. The scaled form takes RBX as object base
    and RSI as element number. The heap form uses the private ABI. -/
inductive Mode where
  | field | header | array | masked
  deriving DecidableEq

def sibBytes (m : Mode) (store : Bool) : Bytes :=
  let op : Byte := if store then 0x89 else 0x8b
  match m with
  | .header => [0x4d,op,0x24,0x1b]
  | .field => [0x4d,op,0x64,0x1b,8]
  | .array => [0x4c,op,0x64,0xf3,24]
  | .masked => [0x4c,op,0x24,0x02]

def Mode.parts : Mode → Nat × Nat × Nat × Nat
  | .header => (11,3,1,0)
  | .field => (11,3,1,8)
  | .array => (3,6,8,24)
  | .masked => (2,0,1,0)

def Mode.addr (m : Mode) (s : State) : Word :=
  let (b,i,k,d) := m.parts
  s.cpu.gpr.get (regOf b) + s.cpu.gpr.get (regOf i) * BitVec.ofNat 64 k + BitVec.ofNat 64 d

def dataOp (m : Mode) : Opd :=
  let (b,i,k,d) := m.parts
  .mem ⟨none,some b,some i,k,d,false,false,64⟩

def sibInst (m : Mode) (store : Bool) : Inst :=
  let reg := Opd.reg ⟨64,12,false⟩
  ⟨.mov,64,if store then [dataOp m,reg] else [reg,dataOp m],
    (sibBytes m store).length,none,false,none,false,0⟩

theorem sibDecode (m : Mode) (w : Bool) (f : Nat → Option Byte)
    (h : FetchMatches f (sibBytes m w)) : decode X.prof.feat f = .ok (sibInst m w) := by
  rw [← feed_eq h]
  cases m <;> cases w <;> rfl

def resultX (s : State) (w : Bool) (a pc : Word) (t : State) :=
  t.cpu.rip = pc ∧ t.cpu.rflags.tf = false ∧
  t.cpu.gpr = (if w then s.cpu.gpr else s.cpu.gpr.set r12 (X.word s.proc.mm.mem a)) ∧
  t.proc.mm.mem = (if w then writeBytes s.proc.mm.mem a (toBytesLE s.cpu.gpr.r12 8)
    else s.proc.mm.mem)

def accessKind (w : Bool) : Access := if w then .write else .read

theorem sibStep {s : State} (m : Mode) (w : Bool) (tf : s.cpu.rflags.tf = false)
    (ac : s.cpu.rflags.ac = false) (ok : X.Access8 s (m.addr s) (accessKind w))
    (bs : AtX s (sibBytes m w)) :
    X.One s (resultX s w (m.addr s) (s.cpu.rip.add (sibBytes m w).length)) := by
  refine X.decodeStep tf bs (sibDecode m w) ?_
  cases m <;> cases w <;>
    dsimp only [sibInst,dataOp,Mode.parts,Bool.false_eq_true,↓reduceIte,
      exec,Sem.mov,readOp,writeOp,memRef,effOffset,Prog.read,Prog.write] <;>
    trjitt_x86_req
  all_goals
    rw [show (64 / 8 : Nat) = 8 from rfl]
    rw [X.access _ _ _ _ (by exact ac) (by exact ok)]
    trjitt_x86_req
    refine ⟨_,rfl,rfl,tf,?_,?_⟩ <;>
      simp [Mode.addr,Mode.parts,X.word,State.withMem] <;> rfl

theorem tableStep {s : State} (d : Int32) (tf : s.cpu.rflags.tf = false)
    (ac : s.cpu.rflags.ac = false)
    (ok : X.Access8 s (s.cpu.gpr.r15 + d.toBitVec.signExtend 64) .read)
    (bs : AtX s (mov64rm rdx r15 d)) :
    X.Update s (mov64rm rdx r15 d) rdx
      (X.word s.proc.mm.mem (s.cpu.gpr.r15 + d.toBitVec.signExtend 64)) := by
  refine X.decodeStep tf bs (fun f => decode_mov64rm _ f rdx r15 d) ?_
  dsimp only [exec,Sem.mov,readOp,memRef,effOffset,Prog.read]
  trjitt_x86_req
  have ea : s.cpu.gpr.get r15 + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 d.toUInt32.toNat) =
      s.cpu.gpr.r15 + d.toBitVec.signExtend 64 := by
    simp [decode_sext32_64_toNat]
    rfl
  rw [ea,show (64 / 8 : Nat) = 8 from rfl,X.access _ _ _ _ (by exact ac) (by exact ok)]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [X.word]

open Sinter.Ir.Slab

def slowX (w : Bool) : Bytes :=
  lea64Disp rax rbx 8 ++ (mov64rm rdx r15 8 ++ (alu64rr .and rax rdx ++
    (mov64rm rdx r15 0 ++ sibBytes .masked w)))

structure TableX (s : State) (v : ArenaView) : Prop where
  maskOK : X.Access8 s (s.cpu.gpr.r15 + 8) .read
  mask : X.word s.proc.mm.mem (s.cpu.gpr.r15 + 8) = v.maskPow2Minus1.toBitVec
  baseOK : X.Access8 s (s.cpu.gpr.r15 + 0) .read
  base : X.word s.proc.mm.mem (s.cpu.gpr.r15 + 0) = v.basePtr.toBitVec

def fieldX (s : State) (w : Bool) (a : Word) (t : State) :=
  t.cpu.gpr.r12 = (if w then s.cpu.gpr.r12 else X.word s.proc.mm.mem a) ∧
  t.proc.mm.mem = (if w then writeBytes s.proc.mm.mem a (toBytesLE s.cpu.gpr.r12 8)
    else s.proc.mm.mem)

theorem projectX {s t : State} {w : Bool} {a pc : Word} (h : resultX s w a pc t) :
    fieldX s w a t := by
  refine ⟨?_,h.2.2.2⟩
  rw [h.2.2.1]
  cases w <;> rfl

theorem fastFieldX {s : State} {v : ArenaView} (p : HeapWord v 8) (w : Bool)
    (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (ok : X.Access8 s p.addr (accessKind w)) (idx : s.cpu.gpr.rbx = p.ptr.offset.toBitVec)
    (pin : s.cpu.gpr.r11 = v.basePtr.toBitVec) (bs : AtX s (sibBytes .field w)) :
    XRun s 1 (fieldX s w p.addr) := by
  have ea : Mode.field.addr s = p.addr := by
    change s.cpu.gpr.r11 + s.cpu.gpr.rbx * 1#64 + 8 = _
    rw [BitVec.mul_one,idx,pin]
    rfl
  rw [← ea] at ok ⊢
  intro o k
  obtain ⟨u,l,h,g⟩ := sibStep .field w tf ac ok bs o k
  exact ⟨u,l,h,projectX g⟩

theorem slowFieldX {s : State} {v : ArenaView} (p : HeapWord v 8) (w : Bool)
    (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (ok : X.Access8 s p.addr (accessKind w)) (idx : s.cpu.gpr.rbx = p.ptr.offset.toBitVec)
    (tab : TableX s v) (bs : AtX s (slowX w)) :
    XRun s 5 (fieldX s w p.addr) := by
  unfold slowX AtX at bs
  refine consX (n := 4) (X.lea tf rax rbx 8 bs.append_left) ?_
  intro u hu
  have bu := moreX hu bs
  have m : X.Access8 u (u.cpu.gpr.r15 + (8 : Int32).toBitVec.signExtend 64) .read := by
    rw [hu.gprs_eq]
    exact permX hu tab.maskOK
  refine consX (n := 3) (tableStep 8 hu.tf_false (hu.ac_eq.trans ac) m bu.append_left) ?_
  intro r hr
  have br := moreX hr bu
  refine consX (n := 2) (X.binary hr.tf_false .and (by decide) rax rdx br.append_left) ?_
  intro q hq
  have bq := moreX hq br
  have hsq := hu.trans (hr.trans hq)
  have b : X.Access8 q (q.cpu.gpr.r15 + (0 : Int32).toBitVec.signExtend 64) .read := by
    rw [hq.gprs_eq,hr.gprs_eq,hu.gprs_eq]
    exact permX hsq tab.baseOK
  refine consX (n := 1) (tableStep 0 hq.tf_false (hsq.ac_eq.trans ac) b bq.append_left) ?_
  intro z hz
  have bz := moreX hz bq
  have hsz := hsq.trans hz
  have ea : Mode.masked.addr z = p.addr := by
    change z.cpu.gpr.rdx + z.cpu.gpr.rax * 1#64 + 0#64 = _
    rw [BitVec.mul_one,BitVec.add_zero,hz.gprs_eq,hq.gprs_eq,hr.gprs_eq,hu.gprs_eq,
        hsq.proc_eq,hu.proc_eq]
    change X.word s.proc.mm.mem (s.cpu.gpr.r15 + 0) +
      ((s.cpu.gpr.rbx + 8) &&& X.word s.proc.mm.mem (s.cpu.gpr.r15 + 8)) = _
    rw [tab.base,idx,tab.mask]
    exact p.masked
  have data : z.cpu.gpr.r12 = s.cpu.gpr.r12 := by
    rw [hz.gprs_eq,hq.gprs_eq,hr.gprs_eq,hu.gprs_eq]
    rfl
  intro o k
  obtain ⟨u,l,h,g⟩ := sibStep .masked w hz.tf_false (hsz.ac_eq.trans ac)
    (by rw [ea]; exact permX hsz ok) bz o k
  have fx := projectX g
  rw [ea] at fx
  unfold fieldX at fx
  rw [data,hsz.proc_eq] at fx
  exact ⟨u,l,h,fx⟩

/-- Relate the actual final word of a private mapping to the interpreter,
    including the read-back after a store. -/
theorem arenaX {s t : State} {v : ArenaView} {d : UInt32} (p : HeapWord v d) (w : Bool)
    (h : fieldX s w p.addr t)
    (input : X.word s.proc.mm.mem p.addr = (baReadU64LE v.bytes p.off).toBitVec)
    (privatePages : X.Private s.proc.mm.mem) (ok : X.Access8 s p.addr (accessKind w)) :
    if w then X.word t.proc.mm.mem p.addr =
        (baReadU64LE (v.writeMasked .w64 p.ptr.offset d (.ofBitVec s.cpu.gpr.r12)).bytes p.off).toBitVec
    else t.cpu.gpr.r12 = (v.readMasked .w64 true p.ptr.offset d).toBitVec := by
  obtain ⟨_,bound,rd,wr⟩ := p.bytes (.ofBitVec s.cpu.gpr.r12)
  cases w
  · rw [rd]; exact h.1.trans input
  · rw [wr,h.2]
    simp only [↓reduceIte,baReadU64LE_write_self _ _ _ bound]
    exact X.readWritten ok privatePages p.addr_valid.2.1 _

abbrev Words := List UInt32
abbrev gpr (s : ArmState) (i : BitVec 5) : Word := r (.GPR i) s

def loadedA (s : ArmState) (pc : Word) : Words → Prop
  | [] => True
  | x :: xs => fetch_inst pc s = some x.toBitVec ∧ loadedA s (pc + 4) xs

def AtA (s : ArmState) (xs : Words) := read_err s = .None ∧ loadedA s (read_pc s) xs

def runA (s : ArmState) (xs : Words) := _root_.run xs.length s

theorem nextA {s : ArmState} {x : UInt32} {xs : Words} {i : ArmInst}
    (h : AtA s (x::xs)) (d : decode_raw_inst x.toBitVec = some i)
    (err : read_err (exec_inst i s) = read_err s)
    (pc : read_pc (exec_inst i s) = read_pc s + 4)
    (pr : (exec_inst i s).program = s.program) :
    runA s (x::xs) = runA (exec_inst i s) xs ∧ AtA (exec_inst i s) xs := by
  have b := h.2
  rw [loadedA] at b
  have e := stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ h.1 rfl b.1 d
  refine ⟨by unfold runA; rw [List.length_cons,run_opener_general,e],err.trans h.1,?_⟩
  rw [pc]
  suffices ∀ ys a, loadedA s a ys → loadedA (exec_inst i s) a ys from this _ _ b.2
  intro ys
  induction ys with
  | nil => exact fun _ _ => trivial
  | cons y ys ih =>
    intro a h
    rw [loadedA] at h ⊢
    exact ⟨by unfold fetch_inst; rw [pr]; simpa only [fetch_inst] using h.1,ih _ h.2⟩

theorem lastA {s : ArmState} {x : UInt32} {i : ArmInst}
    (h : AtA s [x]) (d : decode_raw_inst x.toBitVec = some i) :
    runA s [x] = exec_inst i s := by
  have b := h.2
  rw [loadedA] at b
  exact stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ h.1 rfl b.1 d

def addA (rn rm shift : BitVec 5) : ArmInst :=
  .DPR (.Add_sub_shifted_reg {sf := 1,op := 0,S := 0,shift := 0, Rm := rm,imm6 := shift.setWidth 6,Rn := rn,Rd := 13})

def memA (w : Bool) (rt rn : BitVec 5) (n : BitVec 12) : ArmInst :=
  .LDST (.Reg_unsigned_imm {size := 3,V := 0,opc := if w then 0 else 1, imm12 := n,Rn := rn,Rt := rt})

def wordA (w : Bool) (n : Nat) :=
  if w then Arm64.encStr64UOff 2 13 n else Arm64.encLdr64UOff 2 13 n

def fastA (array w : Bool) : Words :=
  if array then [0x8b030c2d,wordA w 24] else [Arm64.encAddReg true 13 16 1,wordA w 8]

def resultA (s : ArmState) (w : Bool) (a : Word) (t : ArmState) :=
  read_err t = .None ∧
  gpr t 2#5 = (if w then gpr s 2#5 else s.mem.read_bytes 8 a) ∧
  t.mem = (if w then s.mem.write_bytes 8 a (gpr s 2#5) else s.mem)

def eaA (s : ArmState) (array : Bool) :=
  if array then gpr s 1#5 + (gpr s 3#5 <<< 3) + 24 else gpr s 16#5 + gpr s 1#5 + 8

theorem memWrite (n : Nat) (a : Word) (v : BitVec (n * 8)) (s : ArmState) :
    (write_mem_bytes n a v s).mem = s.mem.write_bytes n a v := by
  rw [Memory.write_mem_bytes_eq_mem_write_bytes]

local macro "preserveA" : tactic =>
  `(tactic| (simp [addA,memA,exec_inst,state_simp_rules,minimal_theory,bitvec_rules] <;> rfl))

theorem fastStepA {s : ArmState} (array w : Bool) (bs : AtA s (fastA array w)) :
    resultA s w (eaA s array) (runA s (fastA array w)) ∧
    read_pc (runA s (fastA array w)) = read_pc s + 8 := by
  have he := bs.1
  unfold read_err at he
  cases array
  case' false =>
    obtain ⟨e,h⟩ := nextA (x := Arm64.encAddReg true 13 16 1) (xs := [wordA w 8])
      (i := addA 16 1 0) bs rfl (by preserveA) (by preserveA) (by preserveA)
    rw [show fastA false w = [Arm64.encAddReg true 13 16 1,wordA w 8] from rfl,e,lastA (i := memA w 2 13 1) h (by cases w <;> rfl)]
  case' true =>
    obtain ⟨e,h⟩ := nextA (x := 0x8b030c2d) (xs := [wordA w 24])
      (i := addA 1 3 3) bs rfl (by preserveA) (by preserveA) (by preserveA)
    rw [show fastA true w = [0x8b030c2d,wordA w 24] from rfl,e,lastA (i := memA w 2 13 3) h (by cases w <;> rfl)]
  all_goals
    cases w <;> simp [resultA,eaA,gpr,addA,memA,exec_inst,state_simp_rules,
      minimal_theory,bitvec_rules,Memory.State.read_mem_bytes_eq_mem_read_bytes,
      memWrite,he,BitVec.add_assoc] <;> rfl

def headerA (w : Bool) : Words := [Arm64.encAddReg true 13 16 1,wordA w 0]

theorem headerStepA {s : ArmState} (w : Bool) (bs : AtA s (headerA w)) :
    resultA s w (gpr s 16#5 + gpr s 1#5) (runA s (headerA w)) ∧
    read_pc (runA s (headerA w)) = read_pc s + 8 := by
  have he := bs.1
  unfold read_err at he
  unfold headerA at bs ⊢
  obtain ⟨e,h⟩ := nextA (i := addA 16 1 0) bs rfl (by preserveA) (by preserveA) (by preserveA)
  rw [e,lastA (i := memA w 2 13 0) h (by cases w <;> rfl)]
  cases w <;> simp [resultA,gpr,addA,memA,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,
    Memory.State.read_mem_bytes_eq_mem_read_bytes,memWrite,he,BitVec.add_assoc] <;> rfl

def pairA (store : Bool) (base lo hi : BitVec 5) (d : BitVec 7) : ArmInst :=
  .LDST (.Reg_pair_signed_offset {opc := 2,V := 0,L := if store then 0 else 1,imm7 := d,Rt2 := hi,Rn := base,Rt := lo})

def plus8 : ArmInst :=
  .DPI (.Add_sub_imm {sf := 1,op := 0,S := 0,sh := 0,imm12 := 8,Rn := 1,Rd := 13})

def mask13 : ArmInst :=
  .DPR (.Logical_shifted_reg {sf := 1,opc := 0,shift := 0,N := 0,Rm := 14,imm6 := 0,Rn := 13,Rd := 13})

/-- Fetch base and mask together. Register-offset LDR/STR is absent from
    this Arm decoder, so use ADD followed by a zero-offset access. -/
def slowA (w : Bool) : Words :=
  [Arm64.encLdp64 2 15 14 19 0,Arm64.encAddSubImm true false 13 1 8,
   Arm64.encAndReg true 13 13 14,Arm64.encAddReg true 13 15 13,wordA w 0]

structure TableA (s : ArmState) (v : ArenaView) : Prop where
  base : (s.mem.read_bytes 16 (gpr s 19#5)).extractLsb' 0 64 = v.basePtr.toBitVec
  mask : (s.mem.read_bytes 16 (gpr s 19#5)).extractLsb' 64 64 = v.maskPow2Minus1.toBitVec

theorem fastFieldA {s : ArmState} {v : ArenaView} (p : HeapWord v 8) (w : Bool)
    (idx : gpr s 1#5 = p.ptr.offset.toBitVec) (pin : gpr s 16#5 = v.basePtr.toBitVec)
    (bs : AtA s (fastA false w)) : resultA s w p.addr (runA s (fastA false w)) := by
  have h := (fastStepA false w bs).1
  change resultA s w (gpr s 16#5 + gpr s 1#5 + 8) _ at h
  rw [idx,pin] at h
  exact h

theorem advanceA {s : ArmState} {x : UInt32} {xs : Words} {i : ArmInst}
    (h : AtA s (x::xs)) (d : decode_raw_inst x.toBitVec = some i)
    (next : ∀ a, read_err (exec_inst i a) = read_err a ∧
      read_pc (exec_inst i a) = read_pc a + 4 ∧ (exec_inst i a).program = a.program) :
    runA s (x::xs) = runA (exec_inst i s) xs ∧ AtA (exec_inst i s) xs :=
  nextA h d (next s).1 (next s).2.1 (next s).2.2

set_option maxHeartbeats 500000 in
theorem slowFieldA {s : ArmState} {v : ArenaView} (p : HeapWord v 8) (w : Bool)
    (idx : gpr s 1#5 = p.ptr.offset.toBitVec) (tab : TableA s v) (bs : AtA s (slowA w)) :
    resultA s w p.addr (runA s (slowA w)) := by
  have hb := tab.base
  have hm := tab.mask
  unfold gpr at idx hb hm
  unfold slowA at bs ⊢
  obtain ⟨e₁,h₁⟩ := advanceA (i := pairA false 19 15 14 0) bs rfl
    (by intro a; simp [pairA,exec_inst,state_simp_rules,minimal_theory,bitvec_rules])
  rw [e₁]
  generalize u₁ : exec_inst (pairA false 19 15 14 0) s = a at h₁ ⊢
  obtain ⟨e₂,h₂⟩ := advanceA (i := plus8) h₁ rfl
    (by intro a; simp [plus8,exec_inst,state_simp_rules,minimal_theory,bitvec_rules])
  rw [e₂]
  generalize u₂ : exec_inst plus8 a = b at h₂ ⊢
  obtain ⟨e₃,h₃⟩ := advanceA (i := mask13) h₂ rfl
    (by intro a; simp [mask13,exec_inst,state_simp_rules,minimal_theory,bitvec_rules])
  rw [e₃]
  generalize u₃ : exec_inst mask13 b = c at h₃ ⊢
  obtain ⟨e₄,h₄⟩ := advanceA (i := addA 15 13 0) h₃ rfl (by intro a; preserveA)
  rw [e₄]
  generalize u₄ : exec_inst (addA 15 13 0) c = z at h₄ ⊢
  have hz := h₄.1
  unfold read_err at hz
  rw [lastA (i := memA w 2 13 0) h₄ (by cases w <;> rfl),← p.masked]
  have reg : gpr z 13#5 = v.basePtr.toBitVec +
      ((p.ptr.offset.toBitVec + 8#64) &&& v.maskPow2Minus1.toBitVec) ∧
      z.mem = s.mem ∧ gpr z 2#5 = gpr s 2#5 := by
    rw [← u₄]
    simp [gpr,addA,exec_inst,state_simp_rules,minimal_theory,bitvec_rules]
    rw [← u₃]
    simp [mask13,exec_inst,state_simp_rules,minimal_theory,bitvec_rules]
    rw [← u₂]
    simp [plus8,exec_inst,state_simp_rules,minimal_theory,bitvec_rules]
    rw [← u₁]
    simp [pairA,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,
      Memory.State.read_mem_bytes_eq_mem_read_bytes,idx,hb,hm] <;> rfl
  unfold gpr at reg
  cases w <;> simp [resultA,gpr,memA,exec_inst,state_simp_rules,minimal_theory,
    bitvec_rules,Memory.State.read_mem_bytes_eq_mem_read_bytes,memWrite,hz,reg.1,reg.2.1,
    reg.2.2] <;> rfl

theorem readAfterStoreA {n : Nat} (m : _root_.Memory) (base : BitVec 64) (v : BitVec (n * 8))
    (hBound : base.toNat + n ≤ 2 ^ 64) :
    (m.write_bytes n base v).read_bytes n base = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hSmall : (BitVec.ofNat 64 (i / 8)).toNat = i / 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAddr : (base + BitVec.ofNat 64 (i / 8)).toNat = base.toNat + i / 8 := by
    rw [BitVec.toNat_add, hSmall, Nat.mod_eq_of_lt (by omega)]
  rw [Memory.getLsbD_read_bytes (by omega),
      Memory.write_bytes_eq_extractLsByte (by omega) (by omega) hBound,
      BitVec.add_comm base, BitVec.add_sub_cancel, hSmall]
  simp [hi, BitVec.getLsbD_extractLsByte, show i % 8 ≤ 7 by omega, show i / 8 * 8 + i % 8 = i by omega]

theorem arenaA {s t : ArmState} {v : ArenaView} {d : UInt32} (p : HeapWord v d) (w : Bool)
    (h : resultA s w p.addr t)
    (input : s.mem.read_bytes 8 p.addr = (baReadU64LE v.bytes p.off).toBitVec) :
    if w then t.mem.read_bytes 8 p.addr =
        (baReadU64LE (v.writeMasked .w64 p.ptr.offset d (.ofBitVec (gpr s 2#5))).bytes p.off).toBitVec
    else gpr t 2#5 = (v.readMasked .w64 true p.ptr.offset d).toBitVec := by
  obtain ⟨_,bound,rd,wr⟩ := p.bytes (.ofBitVec (gpr s 2#5))
  cases w
  · rw [rd]; exact h.2.1.trans input
  · rw [wr,h.2.2]
    simp only [↓reduceIte,baReadU64LE_write_self _ _ _ bound]
    exact readAfterStoreA (n := 8) _ _ _ p.addr_valid.2.1


/-! The regular emitters fuse the x86 mask read into AND, and perform
    two separate table loads on Arm. Prove those windows too. -/

def andMask : Bytes := [0x49,0x23,0x47,8]

theorem andStep {s : State} (tf : s.cpu.rflags.tf = false)
    (ac : s.cpu.rflags.ac = false) (ok : X.Access8 s (s.cpu.gpr.r15 + 8) .read)
    (bs : AtX s andMask) : X.Update s andMask rax
      (s.cpu.gpr.rax &&& X.word s.proc.mm.mem (s.cpu.gpr.r15 + 8)) := by
  refine X.decodeStep (i := ⟨.and,64,[.reg ⟨64,0,false⟩,
    .mem ⟨none,some 15,none,1,8,false,false,64⟩],4,none,false,none,false,0⟩) tf bs ?_ ?_
  · intro f h; rw [← feed_eq h]; rfl
  · dsimp only [exec,Sem.and,alu,readOp,memRef,effOffset,Prog.read]
    trjitt_x86_req
    have ea : s.cpu.gpr.get (regOf 15) + 0 * 1#64 + 8#64 = s.cpu.gpr.r15 + 8 := by
      simp; rfl
    rw [ea,show (64 / 8 : Nat) = 8 from rfl,X.access _ _ _ _ (by exact ac) (by exact ok)]
    trjitt_x86_req
    refine ⟨_,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩ <;> simp [Rflags.arith,tf,X.word] <;> rfl

def guestX (w : Bool) : Bytes :=
  lea64Disp rax rbx 8 ++ (andMask ++ (mov64rm rdx r15 0 ++ sibBytes .masked w))

def guestAddr (v : ArenaView) (i : Word) :=
  v.basePtr.toBitVec + ((i + 8#64) &&& v.maskPow2Minus1.toBitVec)

theorem guestXRun {s : State} {v : ArenaView} (w : Bool)
    (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (ok : X.Access8 s (guestAddr v s.cpu.gpr.rbx) (accessKind w))
    (tab : TableX s v) (bs : AtX s (guestX w)) :
    XRun s 4 (fieldX s w (guestAddr v s.cpu.gpr.rbx)) := by
  unfold guestX AtX at bs
  refine consX (n := 3) (X.lea tf rax rbx 8 bs.append_left) ?_
  intro u hu
  have bu := moreX hu bs
  have m : X.Access8 u (u.cpu.gpr.r15 + 8) .read := by
    rw [hu.gprs_eq]
    exact permX hu tab.maskOK
  refine consX (n := 2) (andStep hu.tf_false (hu.ac_eq.trans ac) m bu.append_left) ?_
  intro q hq
  have bq := moreX hq bu
  have hsq := hu.trans hq
  have b : X.Access8 q (q.cpu.gpr.r15 + (0 : Int32).toBitVec.signExtend 64) .read := by
    rw [hq.gprs_eq,hu.gprs_eq]
    exact permX hsq tab.baseOK
  refine consX (n := 1) (tableStep 0 hq.tf_false (hsq.ac_eq.trans ac) b bq.append_left) ?_
  intro z hz
  have bz := moreX hz bq
  have hsz := hsq.trans hz
  have ea : Mode.masked.addr z = guestAddr v s.cpu.gpr.rbx := by
    change z.cpu.gpr.rdx + z.cpu.gpr.rax * 1#64 + 0#64 = _
    rw [BitVec.mul_one,BitVec.add_zero,hz.gprs_eq,hq.gprs_eq,hu.gprs_eq,hsq.proc_eq,hu.proc_eq]
    change X.word s.proc.mm.mem (s.cpu.gpr.r15 + 0) +
      ((s.cpu.gpr.rbx + 8) &&& X.word s.proc.mm.mem (s.cpu.gpr.r15 + 8)) = _
    rw [tab.base,tab.mask]; rfl
  have data : z.cpu.gpr.r12 = s.cpu.gpr.r12 := by
    rw [hz.gprs_eq,hq.gprs_eq,hu.gprs_eq]; rfl
  intro o k
  obtain ⟨u,l,h,g⟩ := sibStep .masked w hz.tf_false (hsz.ac_eq.trans ac)
    (by rw [ea]; exact permX hsz ok) bz o k
  have fx := projectX g
  rw [ea] at fx
  unfold fieldX at fx
  rw [data,hsz.proc_eq] at fx
  exact ⟨u,l,h,fx⟩

def guestA (w : Bool) : Words :=
  [Arm64.encAddSubImm true false 13 1 8,Arm64.encLdr64UOff 14 19 8,
    Arm64.encAndReg true 13 13 14,Arm64.encLdr64UOff 15 19 0,Arm64.encAddReg true 15 15 13,
    if w then Arm64.encStr64UOff 2 15 0 else Arm64.encLdr64UOff 2 15 0]

def add15 : ArmInst :=
  .DPR (.Add_sub_shifted_reg {sf := 1,op := 0,S := 0,shift := 0,Rm := 13,imm6 := 0,Rn := 15,Rd := 15})

theorem guestARun {s : ArmState} {v : ArenaView} (w : Bool)
    (hb : s.mem.read_bytes 8 (gpr s 19#5) = v.basePtr.toBitVec)
    (hm : s.mem.read_bytes 8 (gpr s 19#5 + 8#64) = v.maskPow2Minus1.toBitVec)
    (bs : AtA s (guestA w)) :
    resultA s w (guestAddr v (gpr s 1#5)) (runA s (guestA w)) := by
  unfold gpr at hb hm
  unfold guestA at bs ⊢
  obtain ⟨e₁,h₁⟩ := advanceA (i := plus8) bs rfl
    (by intro a; simp [plus8,exec_inst,state_simp_rules,minimal_theory,bitvec_rules])
  rw [e₁]
  generalize u₁ : exec_inst plus8 s = a at h₁ ⊢
  obtain ⟨e₂,h₂⟩ := advanceA (i := memA false 14 19 1) h₁ rfl (by intro a; preserveA)
  rw [e₂]
  generalize u₂ : exec_inst (memA false 14 19 1) a = b at h₂ ⊢
  obtain ⟨e₃,h₃⟩ := advanceA (i := mask13) h₂ rfl
    (by intro a; simp [mask13,exec_inst,state_simp_rules,minimal_theory,bitvec_rules])
  rw [e₃]
  generalize u₃ : exec_inst mask13 b = c at h₃ ⊢
  obtain ⟨e₄,h₄⟩ := advanceA (i := memA false 15 19 0) h₃ rfl (by intro a; preserveA)
  rw [e₄]
  generalize u₄ : exec_inst (memA false 15 19 0) c = d at h₄ ⊢
  obtain ⟨e₅,h₅⟩ := advanceA (i := add15) h₄ rfl
    (by intro a; simp [add15,exec_inst,state_simp_rules,minimal_theory,bitvec_rules])
  rw [e₅]
  generalize u₅ : exec_inst add15 d = z at h₅ ⊢
  have hz := h₅.1
  unfold read_err at hz
  rw [lastA (i := memA w 2 15 0) h₅ (by cases w <;> rfl)]
  have reg : gpr z 15#5 = guestAddr v (gpr s 1#5) ∧ z.mem = s.mem ∧ gpr z 2#5 = gpr s 2#5 := by
    rw [← u₅]
    simp [gpr,guestAddr,add15,exec_inst,state_simp_rules,minimal_theory,bitvec_rules]
    rw [← u₄]
    simp [memA,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,Memory.State.read_mem_bytes_eq_mem_read_bytes]
    rw [← u₃]
    simp [mask13,exec_inst,state_simp_rules,minimal_theory,bitvec_rules]
    rw [← u₂]
    simp [memA,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,Memory.State.read_mem_bytes_eq_mem_read_bytes]
    rw [← u₁]
    simp [plus8,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,hb,hm]
  unfold gpr at reg
  cases w <;> simp [resultA,gpr,memA,exec_inst,state_simp_rules,minimal_theory,
    bitvec_rules,Memory.State.read_mem_bytes_eq_mem_read_bytes,memWrite,hz,reg.1,reg.2.1,reg.2.2]

theorem guestAddr_masked (v : ArenaView) (i : Word) :
    guestAddr v i = maskedAddress v (.ofBitVec i) 8 := by
  unfold guestAddr maskedAddress Addr.add
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  · rfl
  · exact (i + 8#64 &&& v.maskPow2Minus1.toBitVec).isLt

theorem guestAddr_heap {v : ArenaView} (p : HeapWord v 8) :
    guestAddr v p.ptr.offset.toBitVec = p.addr := p.masked

end Sinter.Core.Native

namespace Sinter.Core.Layout
open Sinter.Backend Sinter.Cert.Cfg Sinter.Core.Native ZellicX86

theorem jbView (d : X.Rel) : (jb d).view.map UInt8.toBitVec = X.jcc .b d := by
  rw [jb,Encoding.view_encode]
  generalize X.jcc .b d = xs
  change ((xs.map UInt8.ofBitVec).flatMap fun b => [b]).map UInt8.toBitVec = xs
  simp [show UInt8.toBitVec ∘ UInt8.ofBitVec = id from rfl]

theorem jb_target {n : Nat} {j : Encoding} (ok : branch11 false n = some j) :
    ∃ d : X.Rel, j.view.map UInt8.toBitVec = X.jcc .b d ∧ X.delta d = BitVec.ofNat 64 n := by
  simp only [branch11,Bool.false_eq_true,↓reduceIte] at ok
  split at ok
  · cases ok
    refine ⟨_,jbView _,?_⟩
    change BitVec.ofInt 64 (BitVec.ofInt 8 n).toInt = _
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    simp
  · split at ok
    · cases ok
      refine ⟨_,jbView _,?_⟩
      change BitVec.ofInt 64 (BitVec.ofInt 32 n).toInt = _
      rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
      simp
    · contradiction

theorem jb_step {s : State} {n : Nat} {j : Encoding} (ok : branch11 false n = some j)
    (tf : s.cpu.rflags.tf = false)
    (fetch : AtX s (j.view.map UInt8.toBitVec))
    (can : ((s.cpu.rip.add j.length).add n).canonical X.prof.feat.la57 = true) :
    X.One s fun t => t.cpu.rip =
      if s.cpu.rflags.cf then (s.cpu.rip.add j.length).add n else s.cpu.rip.add j.length := by
  obtain ⟨d,h,e⟩ := jb_target ok
  have len : (X.jcc .b d).length = j.length := by rw [← h,List.length_map,Encoding.view_length]
  rw [h] at fetch
  intro o k
  obtain ⟨t,i,ht,g⟩ := X.conditional tf .b d fetch (by rw [len,e]; exact can) o k
  rw [len,e] at g
  exact ⟨t,i,ht,g.rip_eq⟩

theorem blo_decode (d : BitVec 19) :
    decode_raw_inst (blo d).toBitVec = some (.BR (.Cond_branch_imm {imm19 := d,o0 := 0,cond := 3})) := by
  change decode_raw_inst (0x54000003#32 ||| (d.setWidth 32 <<< 5)) = _
  trjitt_lnsym_decode

theorem blo_target {n : Nat} {j : Encoding} (ok : branch11 true n = some j) :
    ∃ d, j = Encoding.word (blo d) ∧
      (d ++ 0#2).signExtend 64 = BitVec.ofNat 64 (n+4) := by
  simp only [branch11,↓reduceIte] at ok
  split at ok
  · rename_i bound
    cases ok
    refine ⟨_,rfl,?_⟩
    have eq : BitVec.ofNat 19 ((n+4)/4) ++ 0#2 = BitVec.ofInt 21 (n+4 : Nat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_append,BitVec.toNat_ofNat,BitVec.toNat_ofInt,
        show 0 % 2^2 = 0 from rfl,Nat.or_zero,Nat.shiftLeft_eq]
      omega
    rw [eq]
    change BitVec.ofInt 64 (BitVec.ofInt 21 (n+4 : Nat)).toInt = _
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt,BitVec.toNat_ofNat]
    omega
  · contradiction

theorem blo_step {n : Nat} {j : Encoding} (ok : branch11 true n = some j) :
    ∃ raw, j = Encoding.word raw ∧ ∀ s : ArmState, AtA s [raw] →
      stepi s = write_pc (if read_flag .C s = 1#1 then read_pc s + 4
        else read_pc s + BitVec.ofNat 64 (n+4)) s := by
  obtain ⟨d,eq,imm⟩ := blo_target ok
  refine ⟨_,eq,?_⟩
  intro s fetch
  have h : stepi s = _ := lastA fetch (blo_decode d)
  rw [h]
  by_cases flag : read_flag .C s = 1#1 <;>
    simp [exec_inst,BR.exec_cond_branch_imm,BR.Cond_branch_imm_inst.condition_holds,
      BR.Cond_branch_imm_inst.branch_taken_pc,BitVec.lsb,flag,imm]

end Sinter.Core.Layout

namespace Sinter.Core.Native
open Sinter.Cert Sinter.Cert.Cfg ZellicX86

/-- The process-level step adds one scheduler request before every
    instruction. Leave undefined flag answers arbitrary. -/
def Quiet (o : Oracle) := ∀ i, (o i (.between X.prof.cpus)).val = []

def quieted (o : Oracle) : Oracle := fun i r =>
  match r with
  | .between _ => ⟨[],by simp⟩
  | r => o i r

theorem quieted_ok (o : Oracle) : Quiet (quieted o) := fun _ => rfl

theorem step_quiet (s : State) {o : Oracle} (q : Quiet o) (i : Nat) :
    (ZellicX86.step X.prof s).runStream o i = (ZellicX86.instruction X.prof s).runStream o (i+1) := by
  change (match envEvents X.prof.feat s (o i (.between X.prof.cpus)).val with
    | .running t _ => ZellicX86.instruction X.prof t
    | r => Req.pure r).runStream o (i+1) = _
  rw [q]
  rfl

/-- A request tree only reads the finite interval it consumes. Place
    those answers at any offset in an instruction-only stream. -/
private theorem replay {α : Type} (req : Req α) (o : Oracle) (i t : Nat) :
    ∃ k, i ≤ k ∧ ∀ p : Oracle, (∀ j, i ≤ j → j < k → p j = o (t + (j-i))) →
      req.runStream p i = ((req.runStream o t).1,k) := by
  induction req generalizing i t with
  | pure a => exact ⟨i,Nat.le_refl i,fun _ _ => rfl⟩
  | ask r f ih =>
    obtain ⟨k,le,h⟩ := ih (o t r) (i+1) (t+1)
    refine ⟨k,by omega,?_⟩
    intro p hp
    have eq : p i = o t := by simpa using hp i (Nat.le_refl i) (by omega)
    rw [Req.runStream,eq,Req.runStream]
    apply h
    intro j a b
    rw [hp j (by omega) b,show t+(j-i) = t+1+(j-(i+1)) by omega]

private theorem processSim (n : Nat) (s : State) (o : Oracle) (q : Quiet o) (i t : Nat) :
    ∃ p : Oracle, ∀ p' : Oracle, (∀ j, i ≤ j → p' j = p j) →
      ∀ u l, runX64Steps X.prof p' n s i = some (u,l) →
        ∃ j, ZellicX86.run X.prof o n s t = (.running u,[],j) := by
  induction n generalizing s i t with
  | zero =>
    refine ⟨o,?_⟩
    intro p hp u l h
    simp [runX64Steps] at h
    rw [← h.1]
    exact ⟨t,rfl⟩
  | succ n ih =>
    obtain ⟨k,le,first⟩ := replay (ZellicX86.instruction X.prof s) o i (t+1)
    cases eq : (ZellicX86.instruction X.prof s).runStream o (t+1) with
    | mk r v =>
      let next := match r with | .running a _ => a | _ => s
      obtain ⟨tail,rest⟩ := ih next k v
      refine ⟨fun j => if j < k then o (t+1+(j-i)) else tail j,?_⟩
      intro p hp u l h
      have e := first p (by intro j hj lt; rw [hp j hj]; simp [lt])
      rw [eq] at e
      rw [show n + 1 = 1 + n by omega,runX64Steps_add] at h
      change (match (ZellicX86.instruction X.prof s).runStream p i with
        | (.running a none,b) => some (a,b)
        | _ => none).bind (fun (a,b) => runX64Steps X.prof p n a b) = _ at h
      rw [e] at h
      cases r with
      | stopped => contradiction
      | running a event =>
        cases event with
        | some => contradiction
        | none =>
          obtain ⟨j,run⟩ := rest p (by
            intro m hm
            rw [hp m (by omega)]
            simp [Nat.not_lt.mpr hm]) u l h
          change ZellicX86.run X.prof o n a v = _ at run
          exact ⟨j,by rw [ZellicX86.run,step_quiet s q,eq]; simp [run]⟩

theorem XRun.process {n : Nat} {s : State} {P : State → Prop} (checked : XRun s n P)
    (o : Oracle) (q : Quiet o) (i : Nat) :
    ∃ u j, ZellicX86.run X.prof o n s i = (.running u,[],j) ∧ P u := by
  obtain ⟨p,h⟩ := processSim n s o q 0 i
  obtain ⟨u,l,run,post⟩ := checked p 0
  obtain ⟨j,hj⟩ := h p (fun _ _ => rfl) u l run
  exact ⟨u,j,hj,post⟩

end Sinter.Core.Native
