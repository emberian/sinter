/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64StackStep
import Sinter.Cert.ModuleEntry

/-! The private stack page and executable mapping at the Sinter x86 entry. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace X64Stack
variable {s t : State}

def top (n : Nat) : Addr := 0x12000 - BitVec.ofNat 64 (8*n)

theorem top_succ (n : Nat) : top (n+1) = top n - 8 := by
  rw [top,top,Nat.mul_succ,BitVec.ofNat_add]
  rw [BitVec.sub_sub]
  rfl

theorem top_nat {n : Nat} (h : n ≤ 512) : (top n).toNat = 73728 - 8*n := by
  have e : (BitVec.ofNat 64 (8*n)).toNat = 8*n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have lt : BitVec.ofNat 64 (8*n) ≤ (0x12000 : Addr) := by
    change (BitVec.ofNat 64 (8*n)).toNat ≤ 73728
    rw [e]; omega
  rw [top,BitVec.toNat_sub_of_le lt,e]
  rfl

theorem top_byte {n i : Nat} (lo : 0 < n) (hi : n ≤ 512) (lt : i < 8) :
    ((top n).add i).toNat = 73728 - 8*n + i := by
  rw [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat,top_nat hi,
    Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

def StackAt (mem : ZellicX86.Memory) : List Addr → Prop
  | [] => True
  | x :: xs => word mem (top (xs.length+1)) = x ∧ StackAt mem xs

theorem StackAt.below {xs : List Addr} {n : Nat} {mem : ZellicX86.Memory}
    (h : StackAt mem xs) (priv : Private mem) (v : Addr) (lt : xs.length < n) (hi : n ≤ 512) :
    StackAt (writeBytes mem (top n) (toBytesLE v 8)) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at lt
    refine ⟨?_, ih h.2 (by omega)⟩
    rw [readOther priv _ v]
    · exact h.1
    intro i h₁ j h₂ eq
    have e := congrArg BitVec.toNat eq
    rw [top_byte (by omega) (by omega) h₁,top_byte (by omega) hi h₂] at e
    omega

/-- Restrict byte and permission comparisons to the scalar certificate's
    mapped pages. Module entries also map the table and supplied payloads. -/
def original (code : ByteArray) (a : Addr) : Prop :=
  let p := (pageOf a).toNat
  (17 ≤ p ∧ p < 19) ∨ (32 ≤ p ∧ p < 32 + CallImage.pages code.size)

/-- Fetch permissions and the bytes in the code mapping survive every push. -/
structure World (code : ByteArray) (s : State) : Prop where
  tf : s.cpu.rflags.tf = false
  ac : s.cpu.rflags.ac = false
  sh : s.thread.shstk = none
  pk : s.cpu.pkru = 0
  priv : Private s.proc.mm.mem
  checks : ∀ a acc, original code a → s.proc.mm.mem.check prof.feat 0 acc a =
    (x64CallEntry code []).proc.mm.mem.check prof.feat 0 acc a
  text : ∀ a : Addr, 0x20000 ≤ a.toNat → original code a →
    s.proc.mm.mem.readByte a = (x64CallEntry code []).proc.mm.mem.readByte a

variable {code : ByteArray} {pc v : Addr} {g : Gprs}

theorem World.entry (code : ByteArray) (args : List UInt64) : World code (x64CallEntry code args) := by
  refine ⟨rfl,rfl,rfl,rfl,⟨?_,?_⟩,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  · intro p e he
    simp only [x64CallEntry,mapOn] at he ⊢
    split at he <;> try contradiction
    cases he
    split <;> exact ⟨_,rfl⟩
  · intro p q e d he hd eq
    simp only [x64CallEntry,mapOn] at he hd
    split at he <;> try contradiction
    split at hd <;> try contradiction
    cases he; cases hd
    exact BitVec.eq_of_toNat_eq eq

theorem World.moduleEntry (m : SinterModule) (code : ByteArray) (wit : X64.X64ModWitness)
    (args : List UInt64) (ar : Array ArenaView) :
    World code (x64ModuleCallEntry m code wit args ar) := by
  let s := x64ModuleCallEntry m code wit args ar
  have priv : Private s.proc.mm.mem := by
    constructor
    · intro p e he
      simp only [s,x64ModuleCallEntry,mapOn] at he ⊢
      split at he <;> try contradiction
      cases he
      exact ⟨_,rfl⟩
    · intro p q e d he hd eq
      simp only [s,x64ModuleCallEntry,mapOn] at he hd
      split at he <;> try contradiction
      split at hd <;> try contradiction
      cases he; cases hd
      exact BitVec.eq_of_toNat_eq eq
  have maps (a : Addr) (ha : original code a) :
      s.proc.mm.mem.map (pageOf a) = (x64CallEntry code []).proc.mm.mem.map (pageOf a) := by
    rcases ha with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · have low : (pageOf a).toNat < 32 := by omega
      simp [s,x64ModuleCallEntry,x64CallEntry,mapOn,inRuns,lo,hi,Nat.not_le.mpr low]
    · simp [s,x64ModuleCallEntry,x64CallEntry,mapOn,inRuns,lo,hi,← show
        CallImage.pages code.size = (code.size + 4095) / 4096 from rfl]
  refine ⟨rfl,rfl,rfl,rfl,priv,?_,?_⟩
  · intro a acc range
    rw [priv.check,(World.entry code []).priv.check,maps a range]
  · intro a lo range
    have high : 32 ≤ (pageOf a).toNat := by
      change 32 ≤ a.toNat >>> 12 % 2^52
      rw [Nat.shiftRight_eq_div_pow]
      have := a.isLt
      omega
    have bound : (pageOf a).toNat < 32 + CallImage.pages code.size := by
      rcases range with h|h <;> omega
    unfold ZellicX86.Memory.readByte
    rw [maps a range]
    have n17 : (pageOf a).toNat ≠ 17 := by omega
    have n18 : (pageOf a).toNat ≠ 18 := by omega
    simp [x64ModuleCallEntry,x64CallEntry,mapOn,inRuns,high,bound,n17,n18,Backing.frame,← show
      CallImage.pages code.size = (code.size + 4095) / 4096 from rfl]

theorem World.next (h : World code s) (post : StateAt s t pc g) : World code t := by
  refine ⟨post.tf_false,post.ac_eq.trans h.ac,by rw [post.thread_eq,h.sh],
    post.pkru_eq.trans h.pk,?_,?_,?_⟩ <;> rw [post.proc_eq]
  · exact h.priv
  · exact h.checks
  · exact h.text

theorem World.pushed (h : World code s) (post : Pushed s t pc v)
    (bound : (s.cpu.gpr.rsp - 8).toNat + 8 ≤ 0x12000) : World code t := by
  refine ⟨post.tf,post.ac,by rw [post.thread,h.sh],post.pk.trans h.pk,?_,?_,?_⟩
  · rw [post.mem]; exact (stable h.priv _ _).priv
  · intro a acc range; rw [post.mem,writeCheck h.priv,h.checks a acc range]
  · intro a ha range
    rw [post.mem,untouched h.priv,h.text a ha range]
    intro i hi eq
    simp only [ZellicX86.toBytesLE,List.length_map,List.length_range] at hi
    rw [eq,Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat] at ha
    omega

theorem World.stack (h : World code s) {n : Nat} (lo : 0 < n) (hi : n ≤ 512)
    {a : Access} (kind : a = .read ∨ a = .write) : Access8 s (top n) a := by
  intro i lt
  have b := top_byte lo hi lt
  have page : pageOf ((top n).add i) = 17 := by
    apply BitVec.eq_of_toNat_eq
    change ((top n).add i).toNat >>> 12 % 2^52 = 17
    rw [Nat.shiftRight_eq_div_pow,b,show (73728 - 8*n+i) / 2^12 = 17 from
      Nat.div_eq_of_lt_le (by omega) (by omega)]
  constructor
  · have z : ((top n).add i >>> 47) = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,b]
      exact Nat.div_eq_of_lt (by omega)
    change ((((top n).add i >>> 47) == 0) || _) = true
    rw [z]; rfl
  · have range : original code ((top n).add i) := by
      unfold original
      rw [page]
      exact .inl (by decide)
    rw [h.pk,h.checks _ _ range,(World.entry code []).priv.check,page]
    rcases kind with rfl | rfl <;> rfl

def inText (code : ByteArray) (pc : Addr) (bs : List Byte) : Bool :=
  loaded code pc bs && decide (0x20000 ≤ pc.toNat ∧ pc.toNat + bs.length ≤ 2^64)

theorem World.fetch (w : World code s) (atPc : s.cpu.rip = pc) {bs : List Byte}
    (ok : inText code pc bs = true) : BytesAt prof.feat s s.cpu.rip bs := by
  obtain ⟨ok,range⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo,hi⟩ := of_decide_eq_true range
  intro i lt
  have a := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.getElem?_eq_getElem lt,Option.some.injEq] at a
  have inside : original code (pc.add i) := by
    have allowed := a.1.2
    rw [(World.entry code []).priv.check] at allowed
    simp only [x64CallEntry,mapOn] at allowed
    split at allowed
    · next h => simpa [inRuns,original,CallImage.pages] using h
    · contradiction
  rw [atPc,w.pk,w.checks _ _ inside,w.text _ _ inside]
  · exact ⟨a.1.1,a.1.2,a.2.symm⟩
  · rw [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat]; omega

end X64Stack
end Sinter.Assurance
