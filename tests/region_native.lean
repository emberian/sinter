/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionBuild
import Sinter.Core.RegionMiddle

open Sinter.Ir Sinter.Core

namespace NativeRegions

def diamond : SinterFunc :=
  SinterFunc.ofSlots "choose" 2 .i64
    #[.i64,.i64,.tok,.i64,.tok,.i64,.i64,.tok,.i64,.i64,.tok]
    #[⟨0,1,0,2,2⟩,⟨1,3,2,1,4⟩,⟨3,5,3,1,7⟩,⟨5,6,4,1,10⟩]
    #[.brCond 0 1 1 1 2 1 1 2,.aluImm .add64 5 3 1,.br 3 5 1 4,
      .aluImm .sub64 8 6 1,.br 3 6 1 7,.ret .i64 9 10] #[0,1,3,6,9,5,8]

def loop : SinterFunc :=
  SinterFunc.ofSlots "square" 2 .i64
    #[.i64,.i64,.tok,.i64,.tok,.tok,.i64,.i64,.tok]
    #[⟨0,1,0,2,2⟩,⟨1,5,2,1,4⟩,⟨5,7,0,0,5⟩,⟨7,8,0,0,8⟩]
    #[.br 1 1 1 2,.observePt 9 4,.alu .mul64 6 0 0,.aluImm .sub64 7 3 1,
      .brCond 3 2 0 0 3 0 0 4,.observePt 10 5,.br 1 3 1 5,.ret .i64 6 8] #[0,1,3,7]

/-- The arena can be absent when the latch is never reached. -/
def latent : SinterFunc :=
  SinterFunc.ofSlots "latent" 2 .i64 (loop.regTypes.push .i64) loop.blocks
    #[.br 1 1 1 2,.observePt 9 4,.alu .mul64 6 0 0,.aluImm .sub64 7 3 1,
      .brCond 3 2 0 0 3 0 0 4,.viewLen 9 0 5,.br 1 3 1 5,.ret .i64 6 8] #[0,1,3,7]

def single (f : SinterFunc) : SinterModule := { funcs := #[f], entryFunc := 0 }

def answers (f : SinterFunc) (args : List UInt64) (v : UInt64) : Bool :=
  match evalModule 100 (single f) args #[] with
  | some (.returned r _ _) => r == v
  | _ => false

/-- Computing the same low word twice must leave the second high word alone. -/
def duplicate : SinterFunc :=
  SinterFunc.ofSlots "duplicate" 1 .i64 #[.i64,.tok,.i64,.i64]
    #[⟨0,4,0,1,1⟩]
    #[.alu .mul64 2 0 0,.alu .mul64 3 0 0,.observePt 8 1,.ret .i64 3 1] #[0]

set_option maxRecDepth 65536 in
theorem duplicate_compiled :
    let m := RegionLower.middle 0 (single duplicate)
    checkModuleWf m = true ∧ m.funcs[0]!.getSlot? 1 = some (.aluImm .add64 3 2 0) := by
  decide +kernel

theorem duplicate_all_inputs (fuel : Nat) (args : List UInt64) (mem : Array ArenaView) :
    evalModule fuel (RegionLower.lowerFrom 0 (single duplicate)) args mem =
    evalModule fuel (single duplicate) args mem :=
  (RegionLower.link 0 _).eval fuel args mem

/-- The snapshot includes the complete register bank, even unused slots.
This prevents extending the bank of a previously published procedure. -/
def observed (extra : Bool) : SinterModule :=
  single (SinterFunc.ofSlots "observed" 1 .i64
    (if extra then #[.i64,.tok,.i64] else #[.i64,.tok])
    #[⟨0,2,0,1,1⟩] #[.observePt 1 1,.ret .i64 0 1] #[0])

def snapSize (m : SinterModule) : Nat :=
  match evalModule 2 m [7] #[] with
  | some (.returned 7 _ [s]) => s.regs.size
  | _ => 0

theorem snapshot_width :
    checkModuleWf (observed false) = true ∧ checkModuleWf (observed true) = true ∧
    snapSize (observed false) = 2 ∧ snapSize (observed true) = 3 := by decide +kernel

/-- A pair producer is legal even with an i64 destination. A replacement
move would copy the source high half and change the result to 7. -/
def upper : SinterFunc :=
  SinterFunc.ofSlots "upper" 1 .i64 #[.i64,.tok,.i64,.i64,.i64]
    #[⟨0,4,0,1,1⟩]
    #[.fpSimd Sinter.Isa.FloatSimd.FpSimdOp.v128FromPair64.code 2 0 0 noReg 0,
      .aluImm .add64 3 2 0,
      .fpSimd Sinter.Isa.FloatSimd.FpSimdOp.v128Extract64.code 4 3 noReg noReg 1,
      .ret .i64 4 1] #[0]

/-- The add in block zero must survive as an available expression on
the unique edge. Inspect the actual packed slots consumed by the backend. -/
def adjacent (op : AluOp) (j k : UInt32) : SinterFunc :=
  SinterFunc.ofSlots "chain" 1 .i64 #[.i64,.tok,.i64,.tok,.i64]
    #[⟨0,2,0,1,1⟩,⟨2,4,0,0,3⟩]
    #[.aluImm op 2 0 j,.br 1 0 0 1,.aluImm op 4 2 k,.ret .i64 4 3] #[0]

def inspect : IO Unit := do
  for (op,j,k,combined) in ([(.add64,16,24,40),(.and64,255,15,15),(.shl64,7,12,19)] : List (AluOp × UInt32 × UInt32 × UInt32)) do
    let g := buildNative (adjacent op j k)
    unless checkModuleWf (single g) && g.getSlot? 2 == some (.aluImm op 4 0 combined) do
      throw (IO.userError s!"missing cross-block fold {repr op}")
  let mux := buildNative diamond
  let cached := buildNative loop
  let guarded := buildNative latent
  let upper' := (RegionLower.middle 0 (single upper)).funcs[0]!
  for f in [diamond,mux,loop,cached,duplicate,latent,guarded,upper,upper'] do
    unless checkModuleWf (single f) do throw (IO.userError s!"ill-formed {f.name}")
  unless mux.blocks.size == 2 && mux.numRegs == diamond.numRegs + 1 &&
    mux.decodeAllSlots.any (fun ops => ops.any (fun | .select .. => true | _ => false)) do
    throw (IO.userError "missing diamond select")
  unless cached.numRegs == loop.numRegs + 1 &&
    cached.getSlot? 0 == some (.alu .mul64 9 0 0) do
    throw (IO.userError "missing preheader")
  unless cached.getSlot? 3 == some (.aluImm .add64 6 9 0) do
    throw (IO.userError "loop does not use the preheader register")
  unless answers upper' [7] 0 do throw (IO.userError "changed SIMD high word")
  unless answers guarded [4,0] 16 do throw (IO.userError "speculative arena trap")
  let some (.trapped 2 _ _) := evalModule 100 (single guarded) [4,1] #[]
    | throw (IO.userError "lost arena trap")
  for c in [0,1,3,7] do
    for x in [0,1,123,0xffffffffffffffff] do
      let v := if c == 0 then x-1 else x+1
      unless answers mux [c,x] v && answers diamond [c,x] v &&
        answers loop [x,c] (x*x) && answers cached [x,c] (x*x) do
        throw (IO.userError "wrong result")
  IO.println "PASS region diamonds and loop preheaders"

end NativeRegions

def main : IO Unit := NativeRegions.inspect
