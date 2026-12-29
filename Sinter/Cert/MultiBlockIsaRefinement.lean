/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgFlags
import Sinter.Cert.CfgSpillWitness

/-!
# From a native partition to execution of a control-flow graph

The extra certificate contains finite lists of instruction operands and
live-register names. It never contains a machine state or a runtime value.
The same certificate covers every execution, including unboundedly many
visits to one vertex. The graph is checked against the reconstructed image.
The native partition theorem transfers the result to the supplied bytes.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

namespace Sinter.Cert
open Sinter.Ir Sinter.Backend Compositional ZellicX86 Cfg

abbrev XInstruction := Flags.Ins X.Ins X.Rel
abbrev AInstruction := Flags.Ins A.Ins (BitVec 19)
def xIsa := Flags.isa Flags.xOps
def aIsa := Flags.isa Flags.aOps

def ordinary {I D : Type} (g : Graph I) : Graph (Flags.Ins I D) :=
  { prologue := g.prologue.map .ordinary
    nodes := g.nodes.map fun n => ⟨n.pos,n.addr,n.live,n.no.map .ordinary,n.yes.map .ordinary⟩ }

/-- The native checker accepts a supplied allocation and layout. Validate
    this particular image so alternate allocations of the same source
    function do not inherit an unrelated machine proof. -/
def checkGraph {I : Type} (a : ISA I) (g : Graph I) (m : SinterModule)
    (layout : Option NativeLayout) : Bool :=
  layout.any fun l => supportedCfgFragment a (ByteArray.mk l.bytes.toArray) g m

private theorem checked_image {I : Type} {a : ISA I} {g : Graph I} {m : SinterModule}
    {layout : Option NativeLayout} {code : ByteArray} {table : Array ObserveEntry}
    (part : NativePartition layout code table) (ck : checkGraph a g m layout = true) :
    supportedCfgFragment a code g m = true := by
  obtain ⟨l,rfl,eq,_,_⟩ := part
  have he : ByteArray.mk l.bytes.toArray = code := by rw [← eq]
  change supportedCfgFragment a (ByteArray.mk l.bytes.toArray) g m = true at ck
  rw [he] at ck
  exact ck

/-- All input and oracle quantifiers are downstream of the two static checks.
    The stack starts at 0x11ff8 with the caller's return address on top.
    RET pops eight bytes, restoring the caller's RSP to 0x12000. -/
theorem simulates_multiblock_cfg_x64 {m : SinterModule} {code : ByteArray}
    {w : X64.X64ModWitness} {g : Graph XInstruction}
    (cert : checkNativeModuleX64 m code w = true)
    (frag : checkGraph xIsa g m (layoutX64 m w) = true)
    (o : Oracle) {args : List UInt64} {fuel : Nat} {v : UInt64}
    {ar : Array ArenaView} {sn : List ObserveSnap}
    (ev : evalModule fuel m args #[] = some (.returned v ar sn)) :
    ∃ steps s k, runX64Steps Scalar.baseProfile o steps (x64CallEntry code args) 0 = some (s,k) ∧
      s.cpu.gpr.rax = v.toBitVec ∧ s.cpu.gpr.rsp = 0x12000 ∧ s.cpu.rip = 0x100 := by
  have ok := checked_image (checkNativeModuleX64_partition cert) frag
  obtain ⟨⟨s,k⟩,⟨steps,run⟩,pc,sp,reg⟩ :=
    simulate (Flags.lift (a := Flags.xOps) (X.machine code o) (Flags.xEffects code o)) ok ev
  exact ⟨steps,s,k,run,reg,sp,pc⟩

theorem simulates_multiblock_cfg_arm64 {m : SinterModule} {code : ByteArray}
    {w : Arm64.Arm64ModWitness} {g : Graph AInstruction}
    (cert : checkNativeModuleArm64 m code w = true)
    (frag : checkGraph aIsa g m (layoutArm64 m w) = true)
    {args : List UInt64} {fuel : Nat} {v : UInt64}
    {ar : Array ArenaView} {sn : List ObserveSnap}
    (ev : evalModule fuel m args #[] = some (.returned v ar sn)) :
    ∃ steps s, runArm64Steps steps (armCallEntry code 0 args) = s ∧
      read_err s = .None ∧ read_gpr 64 0 s = v.toBitVec ∧ read_gpr 64 31 s = armStackTop ∧
      read_pc s = 0x100 := by
  obtain ⟨_,_,_,_,_,_,part,_⟩ := checkNativeModuleArm64_sound _ _ _ cert
  obtain ⟨s,⟨steps,run⟩,err,pc,sp,reg⟩ :=
    simulate (Flags.lift (a := Flags.aOps) (A.machine code) (Flags.aEffects code)) (checked_image part frag) ev
  exact ⟨steps,s,run,err,reg,sp,pc⟩

#trjitt_verify_axioms simulates_multiblock_cfg_x64
#trjitt_verify_axioms simulates_multiblock_cfg_arm64

namespace Swap

/-- Loop header parameters are (count, a, b). When count is nonzero the
    back-edge takes (count-1, b, a). The exit reads a, making a lost save
    observable even when the loop is taken just once. -/
def swapFn : SinterFunc :=
  SinterFunc.ofSlots "swap_countdown" 1 .i64
    #[.i64, .tok, .i64, .i64, .i64, .i64, .i64, .tok, .i64, .tok]
    #[⟨0,3,0,1,1⟩, ⟨3,6,4,3,7⟩, ⟨6,7,0,0,9⟩]
    #[.const64 .i64 2 1, .const64 .i64 3 2, .br 1 1 3 1,
      .observePt 0 7, .aluImm .sub64 8 4 1, .brCond 4 1 7 3 2 0 0 7,
      .ret .i64 5 9]
    #[0,0,2,3,4,5,6,8,6,5]
def swap : SinterModule := { funcs := #[swapFn], entryFunc := 0 }

def xResult := (X64.emitModuleX64 swap).getD (ByteArray.empty,default)
def aResult := (Arm64.emitModuleArm64 swap).getD (ByteArray.empty,default)

def nx (b : UInt16) (pc : UInt32) (off : Nat) (l : List (Reg × VReg))
    (is : List X.Ins) : Node X.Ins :=
  {pos := ⟨b,pc⟩, addr := Addr.add 0x20000 off, live := l, no := is}

def na (b : UInt16) (pc : UInt32) (off : Nat) (l : List (Reg × VReg))
    (is : List A.Ins) : Node A.Ins :=
  {pos := ⟨b,pc⟩, addr := BitVec.ofNat 64 off, live := l, no := is}

def xMoves : List X.Ins :=
  (scheduled xCopies xResult.2.funcs[0]!.alloc [8,6,5] [4,5,6]).getD []

def aMoves : List A.Ins :=
  (scheduled aCopies aResult.2.funcs[0]!.alloc [8,6,5] [4,5,6]).getD []

def xEdge : Edge X.Ins :=
  { before := [.branchZero 6 false false (.inl 14)], after := [.go (.inl (-23))]
    pc := 0x2000f, offsets := xResult.2.funcs[0]!.blkOffs, dest := 1
    live := [(9,8),(6,4),(7,5),(8,6)], cond := some (4,true) }

def aEdge : Edge A.Ins :=
  { before := [.branchZero 1 false false 6], after := [.go (-6)]
    pc := 12, offsets := aResult.2.funcs[0]!.blkOffs, dest := 1
    live := [(4,8),(1,4),(2,5),(3,6)], cond := some (4,true) }

theorem back_edge :
    checkTransfer xCopies xResult.1 xResult.2.funcs[0]!.alloc [8,6,5] [4,5,6] xEdge = true ∧
    checkTransfer aCopies aResult.1 aResult.2.funcs[0]!.alloc [8,6,5] [4,5,6] aEdge = true := by
  decide +kernel

#trjitt_verify_axioms back_edge

theorem observation_slot :
    X.supports swapFn xResult.2.funcs[0]!.alloc #[] 11 ⟨1,3⟩
      (.observePt 0 7) [4,5,6] = true := by decide +kernel

#trjitt_verify_axioms observation_slot

def xGraph : Graph XInstruction := ordinary (I := X.Ins) <|
  let head := [(6,4),(7,5),(8,6)]
  { prologue := [], nodes := [
    nx 0 0 0 [(6,0)] [.set 7 (.li32 1)],
    nx 0 1 5 [(6,0),(7,2)] [.set 8 (.li32 2)],
    nx 0 2 11 [(6,0),(7,2),(8,3)] [],
    nx 1 3 11 head [],
    nx 1 4 11 head [.set 9 (.dec 6)],
    { nx 1 5 15 ((9,8)::head) [.branchZero 6 false true (.inl 14)] with
      yes := [.branchZero 6 false false (.inl 14)] ++ xMoves ++ [.go (.inl (-23))] },
    nx 2 6 34 [(7,5)] [.set 0 (.mov 7)]] }

def aGraph : Graph AInstruction := ordinary (I := A.Ins) <|
  let head := [(1,4),(2,5),(3,6)]
  { prologue := [], nodes := [
    na 0 0 0 [(1,0)] [.set 2 (.li 1)],
    na 0 1 4 [(1,0),(2,2)] [.set 3 (.li 2)],
    na 0 2 8 [(1,0),(2,2),(3,3)] [],
    na 1 3 8 head [],
    na 1 4 8 head [.set 4 (.imm true 1 1)],
    { na 1 5 12 ((4,8)::head) [.branchZero 1 false true 6] with
      yes := [.branchZero 1 false false 6] ++ aMoves ++ [.go (-6)] },
    na 2 6 36 [(2,5)] [.set 0 (.mov 2)]] }

theorem emitted :
    checkModuleWf swap = true ∧ X64.emitModuleX64 swap = some xResult ∧
    Arm64.emitModuleArm64 swap = some aResult ∧
    checkNativeModuleX64 swap xResult.1 xResult.2 = true ∧
    checkNativeModuleArm64 swap aResult.1 aResult.2 = true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> with_unfolding_all rfl

theorem xValid : checkGraph xIsa xGraph swap (layoutX64 swap xResult.2) = true := by
  decide +kernel

theorem aValid : checkGraph aIsa aGraph swap (layoutArm64 swap aResult.2) = true := by
  decide +kernel

#trjitt_verify_axioms emitted
#trjitt_verify_axioms xValid
#trjitt_verify_axioms aValid

theorem machines (n : UInt64) (o : Oracle) {fuel : Nat} {v : UInt64}
    {ar : Array ArenaView} {sn : List ObserveSnap}
    (ev : evalModule fuel swap [n] #[] = some (.returned v ar sn)) :
    (∃ steps s k, runX64Steps Scalar.baseProfile o steps (x64CallEntry xResult.1 [n]) 0 = some (s,k) ∧
      s.cpu.gpr.rax = v.toBitVec ∧ s.cpu.gpr.rsp = 0x12000 ∧ s.cpu.rip = 0x100) ∧
    (∃ steps s, runArm64Steps steps (armCallEntry aResult.1 0 [n]) = s ∧
      read_err s = .None ∧ read_gpr 64 0 s = v.toBitVec ∧ read_gpr 64 31 s = armStackTop ∧
      read_pc s = 0x100) :=
  ⟨simulates_multiblock_cfg_x64 emitted.2.2.2.1 xValid o ev,
   simulates_multiblock_cfg_arm64 emitted.2.2.2.2 aValid ev⟩

private def header (orig n a b last : UInt64) (hi : Array UInt64) (sn : List ObserveSnap) : ExecState :=
  { funcId := 0, blkId := 1, pc := 3, frames := [], arenas := #[], snaps := sn
    regs := #[orig,0,1,2,n,a,b,0,last,0], regsHi := hi }

private theorem blocks : swapFn.blocks =
    #[⟨0,3,0,1,1⟩, ⟨3,6,4,3,7⟩, ⟨6,7,0,0,9⟩] := rfl

private theorem args4 : swapFn.getArgs 4 3 = some [4,5,6] := by decide +kernel
private theorem args7 : swapFn.getArgs 7 3 = some [8,6,5] := by decide +kernel
private theorem obs : swapFn.getSlot? 3 = some (.observePt 0 7) := by decide +kernel
private theorem sub : swapFn.getSlot? 4 = some (.aluImm .sub64 8 4 1) := by decide +kernel
private theorem br : swapFn.getSlot? 5 = some (.brCond 4 1 7 3 2 0 0 7) := by decide +kernel

private theorem enter (k : Nat) (n : UInt64) :
    ∃ hi, evalModule (k+3) swap [n] #[] = runSteps k swap (header n n 1 2 0 hi []) := by
  have h0 : swapFn.getSlot? 0 = some (.const64 .i64 2 1) := by decide +kernel
  have h1 : swapFn.getSlot? 1 = some (.const64 .i64 3 2) := by decide +kernel
  have h2 : swapFn.getSlot? 2 = some (.br 1 1 3 1) := by decide +kernel
  have args1 : swapFn.getArgs 1 3 = some [0,2,3] := by decide +kernel
  have args0 : swapFn.getArgs 0 1 = some [0] := by decide +kernel
  have sz : swapFn.numRegs = 10 := rfl
  simp [evalModule,runSteps,stepState,swap,header,blocks,sz,h0,h1,h2,args1,args0,args4,
    bindParams,rdReg,wrReg]
  exact ⟨_,rfl⟩

private theorem back (k : Nat) (orig n a b last : UInt64) (hi : Array UInt64) (sn : List ObserveSnap)
    (nz : n ≠ 0) :
    ∃ hi' snap, runSteps (k+3) swap (header orig n a b last hi sn) =
      runSteps k swap (header orig (n-1) b a (n-1) hi' (sn ++ [snap])) := by
  have one : ((Int32.ofBitVec (1 : UInt32).toBitVec).toBitVec.signExtend 64) = (1:UInt64).toBitVec := rfl
  simp [runSteps,stepState,swap,header,blocks,obs,sub,br,args4,args7,bindParams,rdReg,wrReg,
    evalAlu,one,nz]
  exact ⟨_,_,rfl⟩

private theorem leave (orig a b last : UInt64) (hi : Array UInt64) (sn : List ObserveSnap) :
    ∃ snap, runSteps 4 swap (header orig 0 a b last hi sn) =
      some (.returned a #[] (sn ++ [snap])) := by
  have ret : swapFn.getSlot? 6 = some (.ret .i64 5 9) := by decide +kernel
  have empty : swapFn.getArgs 0 0 = some [] := by decide +kernel
  simp [runSteps,stepState,swap,header,blocks,obs,sub,br,ret,empty,bindParams,rdReg,wrReg,evalAlu]

private theorem iterations (i : Nat) (orig n a b last : UInt64) (hi : Array UInt64)
    (sn : List ObserveSnap) (len : n.toNat = i) :
    ∃ out, runSteps (3*i+4) swap (header orig n a b last hi sn) =
      some (.returned (if i % 2 = 0 then a else b) #[] out) ∧ out.length = sn.length + i + 1 := by
  induction i generalizing n a b last hi sn with
  | zero =>
    have hn : n = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq len)
    subst n
    obtain ⟨snap,h⟩ := leave orig a b last hi sn
    exact ⟨_,h,by simp⟩
  | succ i ih =>
    have nz : n ≠ 0 := by intro h; rw [h] at len; simp at len
    have pred : (n-1).toNat = i := by
      have bound : n.toNat < 2^64 := n.toBitVec.isLt
      rw [UInt64.toNat_sub,show (1:UInt64).toNat = 1 from rfl]
      omega
    obtain ⟨hi',snap,h⟩ := back (3*i+4) orig n a b last hi sn nz
    obtain ⟨out,ev,sz⟩ := ih (n-1) b a (n-1) hi' (sn ++ [snap]) pred
    refine ⟨out,?_,?_⟩
    · rw [show 3*(i+1)+4 = 3*i+4+3 by omega,h,ev]
      by_cases even : i % 2 = 0
      · rw [ite_eq_left even,ite_eq_right (by omega : (i+1)%2 ≠ 0)]
      · rw [ite_eq_right even,ite_eq_left (by omega : (i+1)%2 = 0)]
    · simp only [List.length_append,List.length_cons,List.length_nil] at sz
      omega

/-- The witness terminates for every input with exactly one observation
    per visit to the loop header, including the final visit at zero. -/
theorem terminates (n : UInt64) :
    ∃ sn, evalModule (3*n.toNat+7) swap [n] #[] =
      some (.returned (if n.toNat % 2 = 0 then 1 else 2) #[] sn) ∧ sn.length = n.toNat + 1 := by
  obtain ⟨hi,entry⟩ := enter (3*n.toNat+4) n
  rw [show 3*n.toNat+7 = 3*n.toNat+4+3 by omega,entry]
  simpa using iterations n.toNat n n 1 2 0 hi [] rfl

def parity (n : UInt64) : UInt64 := if n.toNat % 2 = 0 then 1 else 2

theorem all_inputs (n : UInt64) (o : Oracle) :
    (∃ steps s k, runX64Steps Scalar.baseProfile o steps
      (x64CallEntry xResult.1 [n]) 0 = some (s,k) ∧
      s.cpu.gpr.rax = (parity n).toBitVec ∧ s.cpu.gpr.rsp = 0x12000 ∧ s.cpu.rip = 0x100) ∧
    (∃ steps s, runArm64Steps steps
      (armCallEntry aResult.1 0 [n]) = s ∧
      read_err s = .None ∧ read_gpr 64 0 s = (parity n).toBitVec ∧
      read_gpr 64 31 s = armStackTop ∧ read_pc s = 0x100) := by
  obtain ⟨_,ev,_⟩ := terminates n
  exact machines n o ev

#trjitt_verify_axioms terminates
#trjitt_verify_axioms all_inputs

def observations (n : UInt64) (fuel : Nat) :=
  match evalModule fuel swap [n] #[] with
  | some (.returned _ _ sn) => sn
  | _ => []

theorem three_back_edges :
    evalModule 16 swap [3] #[] = some (.returned 2 #[] (observations 3 16)) ∧
    (observations 3 16).length = 4 ∧ evalModule 15 swap [3] #[] = none := by
  exact ⟨by with_unfolding_all rfl,by with_unfolding_all rfl,by with_unfolding_all rfl⟩

def moves : List ParallelMove := [.copy 8 4, .save 6, .copy 5 6, .restore 5]

theorem rotation :
    let x := xResult.2.funcs[0]!.alloc
    let a := aResult.2.funcs[0]!.alloc
    scheduleParallelMoves x x [8,6,5] [4,5,6] false = moves ∧
    scheduleParallelMoves a a [8,6,5] [4,5,6] false = moves ∧
    (xResult.1.data.toList.drop 20).take 12 = X64.emitParallelMoves x x [8,6,5] [4,5,6] ∧
    (aResult.1.data.toList.drop 16).take 16 = Arm64.emitParallelMoves a a [8,6,5] [4,5,6] := by
  decide +kernel

private def overwrite (code : ByteArray) (atByte : Nat) (bytes : List UInt8) : ByteArray :=
  ByteArray.mk (code.data.toList.take atByte ++ bytes ++ code.data.toList.drop (atByte+bytes.length)).toArray

/-- #tooth. Redirect JE by the length of MOV RAX,RDI and CBZ by one word.
    Both now skip the copy into the ABI result register. -/
theorem tooth_branch_displacement :
    let x := overwrite xResult.1 19 [17]
    let a := overwrite aResult.1 12 [225]
    x.size = xResult.1.size ∧ a.size = aResult.1.size ∧
    checkNativeModuleX64 swap x xResult.2 = false ∧
    checkNativeModuleArm64 swap a aResult.2 = false ∧
    supportedCfgFragment xIsa x xGraph swap = false ∧
    supportedCfgFragment aIsa a aGraph swap = false := by
  decide +kernel

/-- #tooth. Replace only the cycle temporary instructions with equal-size
    NOPs. The copies, displacements, offsets and image lengths are unchanged. -/
theorem tooth_missing_temporary :
    let nopX : List UInt8 := [0x90,0x90,0x90]
    let nopA := Arm64.wBytes 0xD503201F
    let x := overwrite (overwrite xResult.1 23 nopX) 29 nopX
    let a := overwrite (overwrite aResult.1 20 nopA) 28 nopA
    x.size = xResult.1.size ∧ a.size = aResult.1.size ∧
    checkNativeModuleX64 swap x xResult.2 = false ∧
    checkNativeModuleArm64 swap a aResult.2 = false ∧
    supportedCfgFragment xIsa x xGraph swap = false ∧
    supportedCfgFragment aIsa a aGraph swap = false := by
  decide +kernel

/-- #tooth. Give the validator *matching* descriptions of two faulty
    back-edges. Both paths decode, execute their jumps and hit the correct
    header. The value of a is still the old a, so the SSA transfer fails. -/
theorem tooth_wrong_symbols :
    let badX := X64.encMov64rr X64.rdx X64.rsi
    let badA := Arm64.encMov64 14 1
    let x := overwrite (overwrite xResult.1 23 badX) 29 badX
    let a := overwrite (overwrite aResult.1 20 badA) 28 badA
    let xs : List X.Ins := [.set 6 (.mov 9),.set 2 (.mov 6),.set 8 (.mov 7),.set 2 (.mov 6)]
    let as' : List A.Ins := [.set 1 (.mov 4),.set 14 (.mov 1),.set 3 (.mov 2),.set 14 (.mov 1)]
    let xPath := (xEdge.before ++ xs ++ xEdge.after).map (@Flags.Ins.ordinary X.Ins X.Rel)
    let aPath := (aEdge.before ++ as' ++ aEdge.after).map (@Flags.Ins.ordinary A.Ins (BitVec 19))
    let back := SinterSlot.brCond 4 1 7 3 2 0 0 7
    (match walk xIsa x xEdge.cond ⟨xEdge.pc,inputs xEdge.live⟩ xPath,
        walk aIsa a aEdge.cond ⟨aEdge.pc,inputs aEdge.live⟩ aPath,
        target swapFn ⟨1,5⟩ true back with
    | some vx, some va, some goal =>
      vx.addr == 0x2000b && va.addr == 8 &&
      decide (vx.bank 7 = some (.var 5)) && decide (va.bank 2 = some (.var 5)) &&
      !passes xIsa x xGraph vx goal && !passes aIsa a aGraph va goal
    | _,_,_ => false) = true := by
  decide +kernel

#trjitt_verify_axioms tooth_wrong_symbols
#trjitt_verify_axioms machines
#trjitt_verify_axioms three_back_edges
#trjitt_verify_axioms rotation
#trjitt_verify_axioms tooth_branch_displacement
#trjitt_verify_axioms tooth_missing_temporary
end Swap

namespace Fused

def eqFn := SinterFunc.ofSlots "eq_gate" 2 .i64
  #[.i64,.i64,.tok,.i64,.tok,.tok,.i64,.i64]
  #[⟨0,2,0,2,2⟩,⟨2,4,0,0,4⟩,⟨4,6,0,0,5⟩]
  #[.cmp .eq false 3 0 1,.brCond 3 1 0 0 2 0 0 2,
    .const64 .i64 6 1,.ret .i64 6 4,.const64 .i64 7 2,.ret .i64 7 5] #[0,1]
def gate : SinterModule := { funcs := #[eqFn], entryFunc := 0 }
def xOut := (X64.emitModuleX64 gate).getD (ByteArray.empty,default)
def aOut := (Arm64.emitModuleArm64 gate).getD (ByteArray.empty,default)

def xNode (b : UInt16) (pc : UInt32) (off : Nat) (l : List (Reg × VReg))
    (is : List XInstruction) : Node XInstruction :=
  { pos := ⟨b,pc⟩, addr := Addr.add 0x20000 off, live := l, no := is }

def aNode (b : UInt16) (pc : UInt32) (off : Nat) (l : List (Reg × VReg))
    (is : List AInstruction) : Node AInstruction :=
  { pos := ⟨b,pc⟩, addr := BitVec.ofNat 64 off, live := l, no := is }

/-- Compare the two runtime arguments. Both compilers remove the explicit
    boolean result. A false comparison jumps directly to the last block. -/
def xGraph : Graph XInstruction :=
  { prologue := [.ordinary (.set 7 (.mov 6)),.ordinary (.set 6 (.mov 2))]
    nodes := [
      xNode 0 0 6 [(7,0),(6,1)] [.cmp 7 6],
      { xNode 0 1 9 [(15,3)] [.jump false true (.inl 9)] with yes := [.jump false false (.inl 9)] },
      xNode 1 2 11 [] [.ordinary (.set 7 (.li32 1))],
      xNode 1 3 16 [(7,6)] [.ordinary (.set 0 (.mov 7))],
      xNode 2 4 20 [] [.ordinary (.set 7 (.li32 2))],
      xNode 2 5 25 [(7,7)] [.ordinary (.set 0 (.mov 7))]] }

def aGraph : Graph AInstruction :=
  { prologue := [.ordinary (.set 13 (.mov 1)),.ordinary (.set 1 (.mov 2)),.ordinary (.set 2 (.mov 13))]
    nodes := [
      aNode 0 0 12 [(2,0),(1,1)] [.cmp 2 1],
      { aNode 0 1 16 [(15,3)] [.jump false true 4] with yes := [.jump false false 4] },
      aNode 1 2 20 [] [.ordinary (.set 2 (.li 1))],
      aNode 1 3 24 [(2,6)] [.ordinary (.set 0 (.mov 2))],
      aNode 2 4 32 [] [.ordinary (.set 2 (.li 2))],
      aNode 2 5 36 [(2,7)] [.ordinary (.set 0 (.mov 2))]] }

theorem valid :
    checkNativeModuleX64 gate xOut.1 xOut.2 = true ∧
    checkNativeModuleArm64 gate aOut.1 aOut.2 = true ∧
    checkGraph xIsa xGraph gate (layoutX64 gate xOut.2) = true ∧
    checkGraph aIsa aGraph gate (layoutArm64 gate aOut.2) = true := by
  decide +kernel

private def initial (x y : UInt64) : ExecState :=
  { funcId := 0, blkId := 0, pc := 0, regs := #[x,y,0,0,0,0,0,0], frames := [], arenas := #[], snaps := [] }

private theorem first (x y : UInt64) :
    stepState gate (initial x y) = some (.next {initial x y with pc := 1, regs := #[x,y,0,if x == y then 1 else 0,0,0,0,0]}) := by
  have h0 : eqFn.getSlot? 0 = some (.cmp .eq false 3 0 1) := by decide +kernel
  have hb : 0 < eqFn.blocks.size := by decide +kernel
  simp [stepState,gate,initial,h0,hb,evalCmp,rdReg,wrReg]

theorem source (x y : UInt64) :
    evalModule 4 gate [x,y] #[] = some (.returned (if x == y then 1 else 2) #[] []) := by
  change runSteps 4 gate (initial x y) = _
  rw [runSteps,first]
  have h1 : eqFn.getSlot? 1 = some (.brCond 3 1 0 0 2 0 0 2) := by decide +kernel
  have h2 : eqFn.getSlot? 2 = some (.const64 .i64 6 1) := by decide +kernel
  have h3 : eqFn.getSlot? 3 = some (.ret .i64 6 4) := by decide +kernel
  have h4 : eqFn.getSlot? 4 = some (.const64 .i64 7 2) := by decide +kernel
  have h5 : eqFn.getSlot? 5 = some (.ret .i64 7 5) := by decide +kernel
  have blocks : eqFn.blocks = #[⟨0,2,0,2,2⟩,⟨2,4,0,0,4⟩,⟨4,6,0,0,5⟩] := rfl
  have empty : eqFn.getArgs 0 0 = some [] := by decide +kernel
  cases h : x == y <;> simp [runSteps,stepState,gate,initial,h1,h2,h3,h4,h5,blocks,empty,
    rdReg,wrReg,bindParams,bindParamsHi]

theorem machines (x y : UInt64) (o : Oracle) :
    (∃ n t k, runX64Steps Scalar.baseProfile o n (x64CallEntry xOut.1 [x,y]) 0 = some (t,k) ∧
      t.cpu.gpr.rax = (if x == y then 1 else 2 : UInt64).toBitVec ∧
      t.cpu.gpr.rsp = 0x12000 ∧ t.cpu.rip = 0x100) ∧
    (∃ n t, runArm64Steps n (armCallEntry aOut.1 0 [x,y]) = t ∧ read_err t = .None ∧
      read_gpr 64 0 t = (if x == y then 1 else 2 : UInt64).toBitVec ∧
      read_gpr 64 31 t = armStackTop ∧ read_pc t = 0x100) :=
  ⟨simulates_multiblock_cfg_x64 valid.1 valid.2.2.1 o (source x y),
   simulates_multiblock_cfg_arm64 valid.2.1 valid.2.2.2 (source x y)⟩

#trjitt_verify_axioms valid
#trjitt_verify_axioms machines
end Fused
end Sinter.Cert
