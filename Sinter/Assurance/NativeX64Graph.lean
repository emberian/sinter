/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Incoming
import Sinter.Assurance.NativeX64Boundary

/-! Discharge the scalar control-flow family of the x86 contract.
The graph is checked once, before choosing arguments, arenas, placement,
source fuel, oracle, or monitor budget. -/
set_option autoImplicit false
namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert ZellicX86

namespace Native.RegGraph

def check (m : SinterModule) (code : ByteArray) (entry : Nat) (g : Cfg.Graph Cfg.X.Ins) :=
  decide (entry < code.size) && Cfg.supportedCfgFragmentWith 255 (arch entry) code g m

/-- RET reads exactly these eight bytes. No address in the unused
reservation below RSP needs to be canonical. -/
def ReturnSlot (sp : Addr) :=
  ∀ a : Addr, sp.toNat ≤ a.toNat → a.toNat < sp.toNat + 8 →
    a.canonical profile.feat.la57 = true

/-- With the SysV alignment, the return word cannot straddle the
canonical boundary. Both low and high canonical addresses work. -/
theorem returnSlot_iff {sp : Addr} (align : sp.toNat % 16 = 8) :
    ReturnSlot sp ↔ sp.canonical profile.feat.la57 = true := by
  constructor
  · exact fun slot => slot sp (Nat.le_refl _) (by omega)
  intro can a lo hi
  have eq : a >>> 47 = sp >>> 47 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega
  change ((a >>> 47 == 0) || (a >>> 47 == BitVec.ofNat 64 (2^17-1))) = true
  rw [eq]
  exact can

theorem incoming {m : SinterModule} {code entry ts g origin img args vs k out reserve table sp}
    (ok : Incoming.check m code entry ts g = true)
    (mapped : XMapping code entry origin img) (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 origin img code args vs reserve table sp)
    (slot : ReturnSlot sp) (reads : Incoming.Inputs sp ts)
    (ev : evalModule k m args vs = some out) :
    ∃ s : State, Placement.x64 origin img code args vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code entry args vs out s := by
  let L : Loader.Layout := ⟨origin,img,code,entry,args,vs,0,table,sp⟩
  exact ⟨L.state,placed,Incoming.execution (L := L) ok (placed.shrink (Nat.zero_le _))
    mapped iso slot reads ev⟩

theorem simulation {m : SinterModule} {code entry g origin img args vs k out reserve table sp}
    (ok : check m code entry g = true)
    (mapped : XMapping code entry origin img) (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 origin img code args vs reserve table sp)
    (slot : ReturnSlot sp) (ev : evalModule k m args vs = some out) :
    ∃ s : State, Placement.x64 origin img code args vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code entry args vs out s :=
  incoming (ts := []) (g := g) ok mapped iso placed slot (by simp [Incoming.Inputs]) ev

/-- A decidable, input-independent graph certificate with a usable return
slot, or an immediate UD2 exit, which needs no stack access. -/
def Covered (m : SinterModule) (code : ByteArray) (entry origin : Nat)
    (img : ByteArray) (args : AbiWords) (vs : Arenas) (reserve : Nat) (out : StepOutcome) :=
  (∃ ts g, Incoming.check m code entry ts g = true ∧
    ∃ table sp, Placement.x64 origin img code args vs reserve table sp ∧ ReturnSlot sp ∧
      Incoming.Inputs sp ts) ∨
  (code[entry]? = some 0x0f ∧ code[entry+1]? = some 0x0b ∧ ∃ n sn, out = .trapped n vs sn)

theorem Covered.run {m code entry origin img args vs k out reserve}
    (done : Covered m code entry origin img args vs reserve out)
    (mapped : XMapping code entry origin img) (iso : LogicalRelation.Isolated vs)
    (place : ∃ table sp, Placement.x64 origin img code args vs reserve table sp)
    (ev : evalModule k m args vs = some out) :
    ∃ s : State, Placement.x64 origin img code args vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code entry args vs out s := by
  rcases done with ⟨ts,g,ok,table,sp,h,slot,reads⟩ | ⟨first,next,n,sn,rfl⟩
  · exact incoming ok mapped iso h slot reads ev
  · exact Loader.entry_trap mapped iso place first next

end Native.RegGraph

structure X64Remaining : Prop where
  simulate : ∀ {m code w}, checkModuleWf m = true → X64.emitModuleX64 m = some (code,w) →
    ∀ {origin img}, XMapping code w.funcs[m.entryFunc.toNat]!.entryOff origin img →
      ∀ {args vs k o reserve}, LogicalRelation.Isolated vs →
        (∃ table sp, Placement.x64 origin img code args vs reserve table sp) →
        evalModule k m args vs = some o →
        ¬ Native.RegGraph.Covered m code w.funcs[m.entryFunc.toNat]!.entryOff origin img args vs reserve o →
        ∃ s : State, Placement.x64 origin img code args vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
          XExecutionFrom origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs o s

theorem x64_remaining : X64UniversalIsaSound ↔ X64Remaining := by
  constructor
  · intro full
    constructor
    intro m code w wf emit origin img mapped args vs k o reserve iso placed ev _
    exact full.simulate wf emit mapped iso placed ev
  intro rest
  constructor
  intro m code w wf emit origin img mapped args vs k o reserve iso placed ev
  by_cases done : Native.RegGraph.Covered m code w.funcs[m.entryFunc.toNat]!.entryOff
      origin img args vs reserve o
  · exact done.run mapped iso placed ev
  · exact rest.simulate wf emit mapped iso placed ev done

end Sinter.Assurance
