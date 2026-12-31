/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Infer

/-! Infer and check the SysV transfer sequence and the scalar body graph
once. At invocation time only the addresses of the incoming words need
checking, independently of the size of the unused reservation. -/
set_option autoImplicit false
namespace Sinter.Assurance.Native.Incoming
open Sinter.Ir Sinter.Backend Sinter.Cert ZellicX86
open Trjitt.Emit.X64Encoder

/-- Replay the register shuffle and then the stack loads of X64.incoming.
An unsupported location cannot justify a transfer. The independent
symbolic checker requires every live input at its actual use. -/
def transfers (m : SinterModule) (w : X64.X64ModWitness) : List Transfer :=
  let args := entryFormals m.funcs[m.entryFunc.toNat]!
  let plan := w.funcs[m.entryFunc.toNat]!.alloc
  let regs := (args.take 5).zipIdx.filterMap fun (v,i) =>
    match plan.locOf v with
    | .physGpr p => some ((X64.abiArgReg i).toUInt16,(X64.physGprOf p).toUInt16)
    | _ => none
  let bank := {plan with locs := ((List.range 16).map fun i => RegLoc.physGpr i.toUInt8).toArray}
  let moves := scheduleParallelMoves bank bank (regs.map Prod.fst) (regs.map Prod.snd) false
  let copies : List Transfer := moves.map fun
    | .copy src dst => ⟨regOf dst.toNat,.copy (regOf src.toNat)⟩
    | .save src => ⟨rax,.copy (regOf src.toNat)⟩
    | .restore dst => ⟨regOf dst.toNat,.copy rax⟩
  copies ++ (args.drop 5).zipIdx.filterMap fun (v,i) =>
    match plan.locOf v with
    | .physGpr p => some ⟨regOf (X64.physGprOf p).toNat,.stack (i+5).toUInt16⟩
    | _ => none

def validate (m : SinterModule) (code : ByteArray) (w : X64.X64ModWitness) : Bool :=
  (RegGraph.inferGraph m w).any
    (check m code w.funcs[m.entryFunc.toNat]!.entryOff (transfers m w))

def accessible (sp : Addr) (ts : List Transfer) : Bool :=
  sp.canonical profile.feat.la57 && ts.all fun t =>
    match t.src with
    | .copy _ => true
    | .stack i => (address sp i).canonical profile.feat.la57

/-- SysV enforces eight-byte slot alignment. All lanes in a loaded word
share the same high address bits, even at the canonical boundaries. -/
private theorem aligned {sp : Addr} (align : sp.toNat % 16 = 8) (i : VReg) :
    (address sp i).canonical profile.feat.la57 = true ↔
      ∀ j < 8, ((address sp i).add j).canonical profile.feat.la57 = true := by
  constructor
  · intro can j hj
    have low : (address sp i).toNat % 8 = 0 := by
      rw [address,BitVec.toNat_add,BitVec.toNat_ofNat,offset]
      omega
    have eq : ((address sp i).add j >>> 47) = address sp i >>> 47 := by
      have bound := (address sp i).isLt
      apply BitVec.eq_of_toNat_eq
      rw [Addr.add,BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    change ((((address sp i).add j >>> 47) == 0) ||
      (((address sp i).add j >>> 47) == BitVec.ofNat 64 (2^17-1))) = true
    rw [eq]
    exact can
  · intro h
    simpa [Addr.add] using h 0 (by decide)

theorem accessible_iff {sp : Addr} {ts : List Transfer} (align : sp.toNat % 16 = 8) :
    accessible sp ts = true ↔ RegGraph.ReturnSlot sp ∧ Inputs sp ts := by
  rw [accessible,Bool.and_eq_true,RegGraph.returnSlot_iff align,List.all_eq_true]
  apply and_congr_right
  intro _
  unfold Inputs
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  unfold Transfer.readable
  cases t.src with
  | copy => simp
  | stack i => exact aligned align i

/-- One placement bound suffices for every possible input bank.
The largest stack index fits in a UInt16, irrespective of allocation.
No walk over the transfers is needed to apply this rule. -/
theorem accessible_low {sp : Addr} (low : sp.toNat + 2^19 ≤ 2^47) (ts : List Transfer) :
    accessible sp ts = true := by
  have can (a : Addr) (h : a.toNat < 2^47) : a.canonical profile.feat.la57 = true := by
    have z : a >>> 47 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt h
    change ((a >>> 47 == 0) || _) = true
    rw [z]; rfl
  rw [accessible,Bool.and_eq_true,List.all_eq_true]
  refine ⟨can sp (by omega),?_⟩
  intro t _
  cases t.src with
  | copy => rfl
  | stack i =>
    apply can
    have bound := i.toNat_lt
    rw [address,BitVec.toNat_add,BitVec.toNat_ofNat,offset]
    omega

theorem validate_sound {m code w origin img args vs k out reserve table sp}
    (ok : validate m code w = true)
    (mapped : XMapping code w.funcs[m.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 origin img code args vs reserve table sp)
    (can : accessible sp (transfers m w) = true)
    (ev : evalModule k m args vs = some out) :
    ∃ s : State, Placement.x64 origin img code args vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs out s := by
  unfold validate at ok
  obtain ⟨slot,reads⟩ := (accessible_iff placed.1).mp can
  cases h : RegGraph.inferGraph m w with
  | none => rw [h] at ok; contradiction
  | some g =>
    rw [h] at ok
    exact RegGraph.incoming (g := g) ok mapped iso placed slot reads ev

end Sinter.Assurance.Native.Incoming
