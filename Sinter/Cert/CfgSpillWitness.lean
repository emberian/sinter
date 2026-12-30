/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgX86Body

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

namespace Sinter.Cert.Cfg.X
open Sinter.Ir Sinter.Backend Compositional ZellicX86
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Spill

/-- The witness starts after frame setup with one writable slot at RBP-48.
    The two byte strings come from the Sinter backend for a pair of moves. -/
def fn := SinterFunc.ofSlots "roundtrip" 1 .i64 #[.i64,.tok,.i64,.i64]
  #[⟨0,3,0,1,1⟩] #[.mov .i64 2 0,.mov .i64 3 2,.ret .i64 3 1] #[0]

def plan : AllocPlan :=
  { numPhysUsed := 10, numSpills := 1, locs := #[.physGpr 4,.erased,.spill 0,.physGpr 9], liveAtObs := [] }

def putBytes := (X64.emitBodySlot fn plan #[] 0 (.mov .i64 2 0)).view
def getBytes := (X64.emitBodySlot fn plan #[] putBytes.length (.mov .i64 3 2)).view
def code := ByteArray.mk (putBytes ++ getBytes).toArray

theorem checked :
    checkModuleWf {funcs := #[fn],entryFunc := 0} = true ∧
    checkAllocNonAliasing fn plan 10 = true ∧
    supports fn plan #[] 0 ⟨0,0⟩ (.mov .i64 2 0) [] = true ∧
    supports fn plan #[] putBytes.length ⟨0,1⟩ (.mov .i64 3 2) [] = true ∧
    putBytes.map UInt8.toBitVec = mov64mr rbp (displacement 0) rsi ∧
    getBytes.map UInt8.toBitVec = mov64rm 11 rbp (displacement 0) := by decide +kernel

def start (v : UInt64) : State :=
  (x64CallEntry code [v]).modCpu fun c =>
    { c with gpr := { c.gpr with rbp := 0x11ff0, rsp := 0x11fb0 } }

theorem privatePages (v : UInt64) : Private (start v).proc.mm.mem := by
  have backing : ∀ p m, (start v).proc.mm.mem.map p = some m → m.backing = p.toNat := by
    intro p m h
    dsimp only [start,State.modCpu,x64CallEntry] at h
    unfold mapOn at h
    split at h <;> try contradiction
    cases h
    rfl
  constructor
  · intro p m hm
    rw [backing _ _ hm]
    dsimp only [start,State.modCpu,x64CallEntry]
    split <;> exact ⟨_,rfl⟩
  · intro a b x y hx hy eq
    rw [backing _ _ hx,backing _ _ hy] at eq
    exact BitVec.eq_of_toNat_eq eq

theorem frame (v : UInt64) : Frame 1 (start v) := by
  refine ⟨rfl,rfl,privatePages v,?_,?_,?_⟩
  · intro i hi
    have eq : i = 0 := by
      apply UInt16.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change i.toNat < 1 at hi
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    intro j hj
    have h : ∀ k : Fin 8, (address 0x11ff0 0 |>.add k.val).canonical prof.feat.la57 = true ∧
        (start 0).proc.mm.mem.check prof.feat 0 .read ((address 0x11ff0 0).add k.val) = none := by
      decide +kernel
    exact h ⟨j,hj⟩
  · intro i hi
    have eq : i = 0 := by
      apply UInt16.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change i.toNat < 1 at hi
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    intro j hj
    have h : ∀ k : Fin 8, (address 0x11ff0 0 |>.add k.val).canonical prof.feat.la57 = true ∧
        (start 0).proc.mm.mem.check prof.feat 0 .write ((address 0x11ff0 0).add k.val) = none := by
      decide +kernel
    exact h ⟨j,hj⟩
  · intro i hi
    have eq : i = 0 := by
      apply UInt16.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change i.toNat < 1 at hi
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    exact (by decide +kernel : (address 0x11ff0 0).toNat + 8 ≤ 2^64)

theorem roundtrip (v : UInt64) (o : Oracle) (k : Nat) :
    ∃ t u, runX64Steps prof o 2 (start v) k = some (t,u) ∧
      t.cpu.gpr.get 11 = v.toBitVec ∧ t.cpu.rip = 0x20008 ∧
      t.cpu.gpr.rsp = 0x11fb0 ∧ t.cpu.gpr.rbp = 0x11ff0 ∧
      word t.proc.mm.mem 0x11fc0 = v.toBitVec ∧ word t.proc.mm.mem 0x11ff8 = 0x100 := by
  have ready : Ready code (x64CallEntry code []) 0x20000 :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have image : loaded code 0x20000 (putBytes.map UInt8.toBitVec ++ getBytes.map UInt8.toBitVec) =
      true := by decide +kernel
  rw [checked.2.2.2.2.1,checked.2.2.2.2.2] at image
  have fetch := (ready.bytes image).of_same_mem_pkru (s2 := start v) rfl rfl
  have f := frame v
  obtain ⟨s,j,first,pc,g,tf,ac,pk,_,mem⟩ :=
    store f.tf f.ac rsi 0 (f.write 0 (by decide)) fetch.append_left o k
  change s.cpu.rip = 0x20004 at pc
  have ea : address (start v).cpu.gpr.rbp 0 = 0x11fc0 := by
    change address 0x11ff0 0 = _
    decide +kernel
  have src : (start v).cpu.gpr.get rsi = v.toBitVec := by rfl
  rw [ea,src] at mem
  have next : BytesAt prof.feat s s.cpu.rip (mov64rm 11 rbp (displacement 0)) := by
    intro i hi
    have h := fetch.append_right i hi
    have lt : i < 4 := hi
    rw [pc,mem,pk,writeCheck f.privatePages,
      untouched f.privatePages _ _ _ (by
        intro l hl
        simp only [ZellicX86.toBytesLE,List.length_map,List.length_range] at hl
        intro eq
        have e := congrArg BitVec.toNat eq
        simp only [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat,show (0x11fc0 : Addr).toNat = 0x11fc0 from rfl,
          show (0x11ff8 : Addr).toNat = 0x11ff8 from rfl,show (0x20004 : Addr).toNat = 0x20004 from rfl] at e
        omega)]
    exact h
  have perm : Access8 s (address s.cpu.gpr.rbp 0) .read := by
    intro i hi
    rw [g]
    simp only [mem,pk,writeCheck f.privatePages]
    exact f.read 0 (by decide) _ hi
  obtain ⟨t,u,second,h⟩ := load tf ac 11 0 perm next o j
  have value : word s.proc.mm.mem 0x11fc0 = v.toBitVec := by
    rw [mem]
    have hw := readWritten (f.write 0 (by decide)) f.privatePages (f.bound 0 (by decide)) v.toBitVec
    rw [ea] at hw
    exact hw
  have saved : word s.proc.mm.mem 0x11ff8 = 0x100 := by
    have sep : Apart 0x11fc0 0x11ff8 := by
      intro a ha b hb eq
      have e := congrArg BitVec.toNat eq
      simp only [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat,show (0x11fc0 : Addr).toNat = 0x11fc0 from rfl,
          show (0x11ff8 : Addr).toNat = 0x11ff8 from rfl,show (0x20004 : Addr).toNat = 0x20004 from rfl] at e
      omega
    rw [mem,readOther f.privatePages sep]
    have bs : readBytes (start v).proc.mm.mem 0x11ff8 8 = [0,1,0,0,0,0,0,0] := by rfl
    rw [word,bs]
    decide +kernel
  refine ⟨t,u,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show 2 = 1 + 1 from rfl,runX64Steps_add,first]
    exact second
  · rw [h.gprs_eq,gprs_get_set_self,g,ea]
    exact value
  · rw [h.rip_eq,pc]; rfl
  · rw [h.gprs_eq,g]; rfl
  · rw [h.gprs_eq,g]; rfl
  · rw [h.proc_eq]; exact value
  · rw [h.proc_eq]; exact saved

#trjitt_verify_axioms checked
#trjitt_verify_axioms frame
#trjitt_verify_axioms roundtrip
end Spill
end Sinter.Cert.Cfg.X
