/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.TmcAndLayout
import Sinter.Runtime.Allocator

/-! Execution certificates for the destination loop used in the Perceus gate. -/
set_option autoImplicit false
namespace Sinter.Perceus
open Sinter.Ir

namespace Tmc
open Trjitt.FastByteSlab

/-- List.map (· + 1) on a monomorphic list. Physical Cons fields are
    [tail | head]. Perceus, not the fixture, selects reset and reuse. -/
def mapSucc : AnfModule :=
  let step := AnfExp.letVal 3 (.prim .add (.var 2) (.scalar 1))
    (.letVal 4 (.directCall 0 [.var 1])
      (.letVal 5 (.ctorBox 1 [.var 4, .var 3]) (.ret (.var 5))))
  ⟨[{ name := "mapSucc", params := [(0,.owned)],
      layout := {rawCounts := [(5,1)], rawReads := [2]},
      body := .cases 0 [.mk 0 true [] (.ret (.scalar 0)), .mk 1 false [1,2] step] none }], 0⟩

def mapSsa := lower (perceusCompileModule mapSucc) Runtime.runtimeFuncs

def mapInput (rc : UInt32 := 1) : Array ArenaView :=
  let bs : List UInt8 :=
    [152,0,0,0,0,0,0,0, 0,1,0,0,0,0,0,0] ++ List.replicate 112 0 ++
    [rc.toUInt8,0,0,0,1,0,1,1, 1,0,0,0,0,0,0,0, 128,0,0,0,0,0,0,0] ++ List.replicate 120 0
  #[{ basePtr := 0x100000, maskPow2Minus1 := 255, byteLen := 256, bytes := ByteArray.mk { toList := bs } },
    { basePtr := 0x200000, maskPow2Minus1 := 31, byteLen := 64, bytes := ByteArray.mk { toList := List.replicate 64 0 } }]

/-- Check every small step, including steps between observation points.
    An exhausted run, trap, or transient call frame fails the check. -/
private def frameFree (m : SinterModule) : Nat → ExecState → Bool
  | 0, _ => false
  | fuel+1, s =>
    s.frames.length == 0 && match stepState m s with
      | some (.next next) => frameFree m fuel next
      | some (.returned ..) => true
      | _ => false

def mapWitness : Bool :=
  let m := mapSsa
  let fn := m.funcs[m.entryFunc.toNat]!
  let regs := (Array.replicate fn.numRegs.toNat (0 : UInt64)).set! 0 128
  let s : ExecState := {
    funcId := m.entryFunc, blkId := 0, pc := 0, regs, frames := [], arenas := mapInput 1, snaps := [] }
  fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt == some [0] &&
    frameFree m 120 s &&
    match evalModule 120 m [128] (mapInput 1) with
    | some (.returned root ars _) =>
      let b := ars[0]!.bytes
      root == 128 && baReadU64LE b 24 == 0 && baReadU64LE b 32 == 1 &&
        baReadU64LE b 136 == tagScalar 0 && baReadU64LE b 144 == 129
    | _ => false


/-- Inject a forged pending destination at the generated worker's loop
    header. Even if an earlier pass supplied an alias, the machine must
    trap before writing the base case through that alias. -/
private def sharedDestinationTrap : Bool :=
  let m := mapSsa
  let fn := m.funcs[m.entryFunc.toNat]!
  let header := fn.blocks[1]!
  let params := (fn.getArgs header.paramsOff header.paramsCnt).getD []
  let args : List UInt64 := [128,128,8,tagScalar 0]
  let regs := (params.zip args).foldl (fun rs (r,w) => rs.set! r.toNat w)
    (Array.replicate fn.numRegs.toNat (0 : UInt64))
  let s : ExecState := {
    funcId := m.entryFunc, blkId := 1, pc := header.startOp, regs,
    frames := [], arenas := mapInput 2, snaps := [] }
  match runSteps 80 m s with
  | some (.trapped 92 ars _) =>
    baReadU64LE ars[0]!.bytes 136 == 1 &&
    baReadU64LE ars[0]!.bytes 128 == packSplitObjHdr 2 1 1 1
  | _ => false

end Tmc

set_option maxRecDepth 65536 in
open Tmc in
/-- #tooth An unchecked write would change the value visible through a
    second reference. The checked destination operation refuses the store. -/
theorem tooth_tmc_shared_dst_refused :
    let c : Cell := ⟨2, ⟨1, [.scalar 7], []⟩, .value (.scalar 0)⟩
    let h := put (fun _ => none) 0 c
    let bad := put h 0 { c with hole := .value (.scalar 9) }
    readSpine h 1 0 = some (.ctor 1 [.scalar 7, .scalar 0]) ∧
    readSpine bad 1 0 = some (.ctor 1 [.scalar 7, .scalar 9]) ∧
    fill h 0 (.value (.scalar 9)) = none ∧ sharedDestinationTrap = true :=
  ⟨rfl, rfl, rfl, by decide +kernel⟩

#trjitt_verify_axioms tooth_tmc_shared_dst_refused


set_option maxHeartbeats 3200000 in
set_option maxRecDepth 131072 in
theorem tmc_list_map_constant_stack_witness : Tmc.mapWitness = true := by decide +kernel

#trjitt_verify_axioms tmc_list_map_constant_stack_witness

end Sinter.Perceus
