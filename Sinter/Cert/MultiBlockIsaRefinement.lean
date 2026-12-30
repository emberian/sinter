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
  { prologue := g.prologue.map .ordinary, sites := g.sites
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

private theorem emit_eq_getD {α : Type} [Inhabited α] (o : Option α) (h : o.isSome = true) :
    o = some (o.getD default) := by
  cases o with
  | none => cases h
  | some _ => rfl

theorem emitted :
    checkModuleWf swap = true ∧ X64.emitModuleX64 swap = some xResult ∧
    Arm64.emitModuleArm64 swap = some aResult ∧
    checkNativeModuleX64 swap xResult.1 xResult.2 = true ∧
    checkNativeModuleArm64 swap aResult.1 aResult.2 = true :=
  ⟨by decide +kernel,
   emit_eq_getD _ (by decide +kernel),
   emit_eq_getD _ (by decide +kernel),
   by decide +kernel,
   by decide +kernel⟩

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
    (xResult.1.data.toList.drop 20).take 12 = (X64.emitParallelMoves x x [8,6,5] [4,5,6]).view ∧
    (aResult.1.data.toList.drop 16).take 16 = (Arm64.emitParallelMoves a a [8,6,5] [4,5,6]).view := by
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
    let nopA := (Encoding.word 0xD503201F).view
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
    let badX := (X64.encMov64rr X64.rdx X64.rsi).view
    let badA := (Arm64.encMov64 14 1).view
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
      { xNode 0 1 9 [(15,3)] [.jump false true (.inr 9)] with yes := [.jump false false (.inr 9)] },
      xNode 1 2 15 [] [.ordinary (.set 6 (.li32 1))],
      xNode 1 3 20 [(6,6)] [.ordinary (.set 0 (.mov 6))],
      xNode 2 4 24 [] [.ordinary (.set 6 (.li32 2))],
      xNode 2 5 29 [(6,7)] [.ordinary (.set 0 (.mov 6))]] }

def aGraph : Graph AInstruction :=
  { prologue := [.ordinary (.set 13 (.mov 1)),.ordinary (.set 1 (.mov 2)),.ordinary (.set 2 (.mov 13))]
    nodes := [
      aNode 0 0 12 [(2,0),(1,1)] [.cmp 2 1],
      { aNode 0 1 16 [(15,3)] [.jump false true 4] with yes := [.jump false false 4] },
      aNode 1 2 20 [] [.ordinary (.set 1 (.li 1))],
      aNode 1 3 24 [(1,6)] [.ordinary (.set 0 (.mov 1))],
      aNode 2 4 32 [] [.ordinary (.set 1 (.li 2))],
      aNode 2 5 36 [(1,7)] [.ordinary (.set 0 (.mov 1))]] }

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

/-- #tooth. Corrupt the fused `CMP` in `Fused.gate` (flipping `JE`/`JNE` opcode bit on x64 and
    inverting `B.NE` to `B.EQ` on ARM64) without changing image lengths. Both the structural
    native checkers and the fused-flag CFG validator must refuse the mutated binaries. -/
private def overwriteFused (code : ByteArray) (atByte : Nat) (bytes : List UInt8) : ByteArray :=
  ByteArray.mk (code.data.toList.take atByte ++ bytes ++ code.data.toList.drop (atByte + bytes.length)).toArray

theorem tooth_fused_condition_flip :
    let badX := overwriteFused xOut.1 10 [0x84] -- JNE (0F 85) to JE (0F 84)
    let badA := overwriteFused aOut.1 16 [0x80] -- B.NE (cond=1 -> 0x81) -> B.EQ (cond=0 -> 0x80)
    badX.size = xOut.1.size ∧ badA.size = aOut.1.size ∧
    checkNativeModuleX64 gate badX xOut.2 = false ∧
    checkNativeModuleArm64 gate badA aOut.2 = false ∧
    supportedCfgFragment xIsa badX xGraph gate = false ∧
    supportedCfgFragment aIsa badA aGraph gate = false := by
  decide +kernel

#trjitt_verify_axioms tooth_fused_condition_flip
end Fused

/-! ## Automatic CFG Machine-Refinement Certificate Generator (`buildGraphX64` / `buildGraphArm64`)

Synthesizes `Graph XInstruction` and `Graph AInstruction` certificates automatically from
`(m : SinterModule)` and its backend witness `(X64ModWitness / Arm64ModWitness)`. The generator
sits completely outside the trust boundary: every generated graph is checked independently by
`checkGraph` before invoking `simulates_multiblock_cfg_x64` / `simulates_multiblock_cfg_arm64`. -/
namespace AutoGraph

private def xRegOf? (plan : AllocPlan) (r : VReg) : Option Reg :=
  match plan.locOf r with
  | .physGpr p => if p < 10 then some (regOf (X64.physGprOf p).toNat) else none
  | _ => none

private def aRegOf? (plan : AllocPlan) (r : VReg) : Option Reg :=
  match plan.locOf r with
  | .physGpr p => if p < 12 then some (regOf (Arm64.physGprOf p).toNat) else none
  | _ => none

private def blockLiveBefore (fn : SinterFunc) (flow : TreeScan.Flow) (bi : Nat) : List (List VReg) :=
  let slots := flow.bodies[bi]!
  (slots.foldr (init := (flow.outs[bi]!, ([] : List (List VReg)))) fun sl (after, acc) =>
    let before := (slotUses fn sl ++ after.filter (fun r => !(slotDefs sl).contains r)).eraseDups
    (before, before :: acc)).2

private def livePairs (regOf? : VReg → Option Reg) (info : BranchInfo) (sl : SinterSlot)
    (rs : List VReg) : Option (List (Reg × VReg)) :=
  let fusedCond? : Option VReg :=
    match sl with
    | .brCond c .. => if info.atReg c == .flags .eq none then some c else none
    | _ => none
  rs.foldrM (init := []) fun r acc =>
    if fusedCond? == some r then some ((15, r) :: acc)
    else match regOf? r with
      | some reg => some ((reg, r) :: acc)
      | none => none

/-- Generate the instruction boundaries for effects that need a machine
    memory image. In particular the PC following CALL is computed from the
    *whole* call template (including restores), not the BL/rel32 instruction. -/
private def buildSites (base : Addr) (m : SinterModule)
    (get : Nat → Option (AllocPlan × Array Nat))
    (flowInfo : SinterFunc → AllocPlan → BranchInfo)
    (body : SinterFunc → AllocPlan → BranchInfo → Nat → SinterSlot → Option Encoding) :
    Option (List Site) := do
  let mut sites := []
  for fi in List.range m.funcs.size do
    let fn ← m.funcs[fi]?
    let (plan,offs) ← get fi
    let info := flowInfo fn plan
    let flow := TreeScan.analyze fn
    let emit := body fn plan info
    for bi in List.range fn.blocks.size do
      let blk ← fn.blocks[bi]?
      let mut off ← offs[bi]?
      let mut pc := blk.startOp.toNat
      for sl in flow.bodies[bi]!, live in blockLiveBefore fn flow bi do
        -- Branch fusion can replace a temporary with flags or an immediate.
        let live := live.filter fun r => info.atReg r == .ordinary
        sites := (⟨fi,bi,pc,Addr.add base off,plan,live⟩ : Site) :: sites
        if !sl.isTerminator then
          let bs ← emit off sl
          off := off + bs.length
        pc := pc + 1
  return sites.reverse

private def xSites (m : SinterModule) (w : X64.X64ModWitness) :=
  let entries := w.funcs.map (·.entryOff)
  buildSites 0x20000 m (fun i => w.funcs[i]?.map fun fw => (fw.alloc,fw.blkOffs))
    (fun f p => X64.flow f p false)
    (fun f p => X64.bodyTemplate false (callLiveTable f) f p entries)

private def aSites (m : SinterModule) (w : Arm64.Arm64ModWitness) :=
  let entries := w.funcs.map (·.entryOff)
  buildSites 0 m (fun i => w.funcs[i]?.map fun fw => (fw.alloc,fw.blkOffs))
    (fun f p => Arm64.flow f p false)
    (fun f p => Arm64.bodyTemplate false (callLiveTable f) f p entries)

private def needsSites (m : SinterModule) (p : AllocPlan) : Bool :=
  m.funcs.size != 1 || p.numSpills != 0 ||
    (m.funcs[0]!.decodeAllSlots.getD []).any fun
      | .select .. => true
      | s => slotUsesTable s

private def xRel (short : Bool) (d : Int) : X.Rel :=
  if short then .inl (Int8.ofInt d) else .inr (Int32.ofInt d)

private def xMov (d s : Reg) : List XInstruction :=
  if d == s then [] else [.ordinary (.set d (.mov s))]

private def xPrologue? (fn : SinterFunc) (plan : AllocPlan) : Option (List XInstruction) := do
  guard (plan.numSpills == 0 && plan.numSpill128 == 0 && !usesTable fn && !hasCalls fn &&
    (savedGprs plan [0, 1, 2, 3]).isEmpty)
  let args := entryFormals fn
  guard (args.length ≤ 5)
  let incoming := args.zipIdx.filter fun (f,_) => plan.locOf f != .erased
  let regs ← incoming.mapM fun (f, i) => do
    match plan.locOf f with
    | .physGpr p =>
      guard (p < 10)
      some ((X64.abiArgReg i).toUInt16, (X64.physGprOf p).toUInt16)
    | _ => none
  let bank := { plan with locs := ((List.range 16).map fun i => RegLoc.physGpr i.toUInt8).toArray }
  let moves := scheduleParallelMoves bank bank (regs.map Prod.fst) (regs.map Prod.snd) false
  return moves.flatMap fun
    | .copy a f => xMov (regOf f.toNat) (regOf a.toNat)
    | .save a => xMov 0 (regOf a.toNat)
    | .restore f => xMov (regOf f.toNat) 0

private def xBodySlot? (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo)
    (sl : SinterSlot) : Option (List XInstruction) := do
  let reg := xRegOf? plan
  match sl with
  | .observePt .. => some []
  | .const64 _ d v =>
    if info.atReg d == .omit then some []
    else if plan.locOf d == .erased then some []
    else do
      let rD ← reg d
      some [.ordinary (.set rD (X.literalOp v))]
  | .mov _ d a =>
    if plan.locOf d == .erased then some []
    else do
      let rD ← reg d
      let rA ← reg a
      some (xMov rD rA)
  | .aluImm .sub64 d a 1 =>
    if plan.locOf d == .erased then some []
    else if fn.blocks.size > 1 then
      return [.ordinary (.set (← reg d) (.dec (← reg a)))]
    else
      return xMov (← reg d) (← reg a) ++ [.ordinary (.set (← reg d) (.ri .sub 1))]
  | .alu op d .. | .aluImm op d .. =>
    guard (allowed op)
    let prog := X.describe plan sl
    guard prog.dest.isNone
    prog.ops.mapM fun u => match u.src with
      | .dataOp i => some (.ordinary (.set u.d i))
      | _ => none
  | .cmp .eq false d a b =>
    if info.atReg d == .flags .eq none then do
      let rA ← reg a
      let rB ← reg b
      some [.cmp rA rB]
    else none
  | _ => none

private def xTerm? (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo) (bi : Nat)
    (offs : Array Nat) (pc : Nat) (s1 s2 : Bool) (term : SinterSlot) :
    Option (List XInstruction × List XInstruction) := do
  let edgeMoves := fun (t o : UInt16) (n : UInt8) => do
    let blk ← fn.blocks[t.toNat]?
    let actuals ← fn.getArgs o n
    let formals ← fn.getArgs blk.paramsOff blk.paramsCnt
    let bs := X64.emitParallelMoves plan plan actuals formals
    let ms ← scheduled xCopies plan actuals formals
    return (bs, ms.map Flags.Ins.ordinary)
  let jumpIns := fun (t : UInt16) (atPc : Nat) (short fall : Bool) =>
    if fall && t.toNat == bi + 1 then [] else
    let d : Int := ((offs[t.toNat]?.getD 0 : Nat) : Int) - (atPc + if short then 2 else 5 : Nat)
    [.ordinary (.go (xRel short d))]
  match term with
  | .ret .i64 r _ =>
    let rR ← xRegOf? plan r
    let ins := xMov 0 rR
    return (ins, ins)
  | .br t o n _ =>
    let (bs, ms) ← edgeMoves t o n
    let ins := ms ++ jumpIns t (pc + bs.length) s1 true
    return (ins, ins)
  | .brCond c t toff tn f foff fnn _ =>
    let (tm, tms) ← edgeMoves t toff tn
    let (fm, fms) ← edgeMoves f foff fnn
    let fusedEq := info.atReg c == .flags .eq none
    let headLen ←
      match info.atReg c with
      | .flags .eq none => some 0
      | .flags .. => none
      | _ => some 3 -- `test r64, r64`
    let rC? := xRegOf? plan c
    let base := pc + headLen
    let flip := t.toNat == bi + 1 || (!tm.isEmpty && fm.isEmpty && f.toNat != bi + 1)
    let (a, am, ams, b, bm, bms) :=
      if flip then (f, fm, fms, t, tm, tms) else (t, tm, tms, f, fm, fms)
    let firstLen : Nat :=
      if am.isEmpty then (if s1 then 2 else 6)
      else
        let skip : Int := (am.length + if s1 then 2 else 5 : Nat)
        (if X64.fitsDisp8 skip then 2 else 6) + am.length + (if s1 then 2 else 5)
    let jmpB := jumpIns b (base + firstLen + bm.length) s2 true
    let (armA, armB) ←
      if am.isEmpty then
        let d : Int := ((offs[a.toNat]?.getD 0 : Nat) : Int) - (base + if s1 then 2 else 6 : Nat)
        let rel := xRel s1 d
        if fusedEq then
          let eqFlag := !flip
          some ([.jump eqFlag true rel], [.jump eqFlag false rel] ++ bms ++ jmpB)
        else do
          let rC ← rC?
          let nzFlag := !flip
          some ([.ordinary (.branchZero rC nzFlag true rel)],
                [.ordinary (.branchZero rC nzFlag false rel)] ++ bms ++ jmpB)
      else
        let skip : Int := (am.length + if s1 then 2 else 5 : Nat)
        let gShort := X64.fitsDisp8 skip
        let gRel := xRel gShort skip
        let gLen := if gShort then 2 else 6
        let jmpA := jumpIns a (base + gLen + am.length) s1 false
        if fusedEq then
          let gEq := flip
          some ([.jump gEq false gRel] ++ ams ++ jmpA, [.jump gEq true gRel] ++ bms ++ jmpB)
        else do
          let rC ← rC?
          let gNz := flip
          some ([.ordinary (.branchZero rC gNz false gRel)] ++ ams ++ jmpA,
                [.ordinary (.branchZero rC gNz true gRel)] ++ bms ++ jmpB)
    return if flip then (armA, armB) else (armB, armA)
  | _ => none

/-- Synthesize a symbolic graph for register code, or a graph of
    allocation-aware machine sites for the path checker. -/
def buildGraphX64 (m : SinterModule) (w : X64.X64ModWitness) : Option (Graph XInstruction) := do
  guard (m.funcs.size == w.funcs.size && m.entryFunc == 0)
  let fn ← m.funcs[0]?
  let fw ← w.funcs[0]?
  let plan := fw.alloc
  if needsSites m plan then
    return { prologue := [], nodes := [], sites := ← xSites m w }
  let info := X64.flow fn plan false
  let pro ← xPrologue? fn plan
  let flow := TreeScan.analyze fn
  let live := callLiveTable fn
  let bodyFn := X64.bodyTemplate false live fn plan #[fw.entryOff] info
  let mut nodes : List (Node XInstruction) := []
  for bi in List.range fn.blocks.size do
    let blk ← fn.blocks[bi]?
    let slots := flow.bodies[bi]!
    let lives := blockLiveBefore fn flow bi
    let (s1, s2) ← fw.shortFlags[bi]?
    let mut off ← fw.blkOffs[bi]?
    let mut pc := blk.startOp.toNat
    for (sl, lv) in (slots.take (slots.length - 1)).zip (lives.take (lives.length - 1)) do
      let bs ← bodyFn off sl
      let ins ← xBodySlot? fn plan info sl
      let lp ← livePairs (xRegOf? plan) info sl lv
      nodes := nodes ++ [{ pos := ⟨bi.toUInt16, pc.toUInt32⟩, addr := Addr.add 0x20000 off,
                           live := lp, no := ins }]
      off := off + bs.length
      pc := pc + 1
    let term ← slots.getLast?
    let lv ← lives.getLast?
    let (noIns, yesIns) ← xTerm? fn plan info bi fw.blkOffs off s1 s2 term
    let lp ← livePairs (xRegOf? plan) info term lv
    nodes := nodes ++ [{ pos := ⟨bi.toUInt16, pc.toUInt32⟩, addr := Addr.add 0x20000 off,
                         live := lp, no := noIns, yes := yesIns }]
  return { prologue := pro, nodes }

private def aMov (d s : Reg) : List AInstruction :=
  if d == s then [] else [.ordinary (.set d (.mov s))]

private def aPrologue? (fn : SinterFunc) (plan : AllocPlan) : Option (List AInstruction) := do
  guard ((Arm64.frameRegs fn plan false).isEmpty)
  let args := entryFormals fn
  guard (args.length ≤ 5)
  let moves := Arm64.entryMoves plan args
  let mut out : List AInstruction := []
  for (src, dst?) in moves do
    let rS := regOf src.toNat
    match dst? with
    | none => out := out ++ aMov 13 rS
    | some d =>
      let rD ← aRegOf? plan d
      out := out ++ aMov rD rS
  return out

private def aBin? : AluOp → Option A.Bin
  | .add64 => some .add
  | .sub64 => some .sub
  | .and64 => some .and
  | .or64 => some .or
  | .xor64 => some .xor
  | .mul64 => some .mul
  | .shl64 => some .shl
  | .lshr64 => some .lshr
  | .ashr64 => some .ashr
  | .add32 => some .add32
  | .sub32 => some .sub32
  | .and32 => some .and32
  | .or32 => some .or32
  | .xor32 => some .xor32
  | .mul32 => some .mul32
  | .shl32 => some .shl32
  | .lshr32 => some .lshr32
  | .ashr32 => some .ashr32
  | _ => none

private def aBodySlot? (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo)
    (sl : SinterSlot) : Option (List AInstruction) := do
  let reg := aRegOf? plan
  match sl with
  | .observePt .. => some []
  | .const64 _ d v =>
    if info.atReg d == .omit then some []
    else if plan.locOf d == .erased then some []
    else do
      guard (v < 65536)
      let rD ← reg d
      some [.ordinary (.set rD (.li (BitVec.ofNat 16 v.toNat)))]
  | .mov _ d a =>
    if plan.locOf d == .erased then some []
    else do
      let rD ← reg d
      let rA ← reg a
      some (aMov rD rA)
  | .alu op d a b =>
    let rD ← reg d
    let rA ← reg a
    let rB ← reg b
    let bin ← aBin? op
    if fn.blocks.size > 1 && [.add64,.sub64,.and64,.or64,.xor64].contains op then
      return [.ordinary (.set rD (.bin bin rA rB))]
    return aMov 13 rA ++ aMov 14 rB ++ [.ordinary (.set 0 (.bin bin 13 14))] ++ aMov rD 0
  | .aluImm op d a k =>
    let rD ← reg d
    let rA ← reg a
    if fn.blocks.size > 1 && k < 4096 && (op == .add64 || op == .sub64) then
      return [.ordinary (.set rD (.imm (op == .sub64) rA (BitVec.ofNat 12 k.toNat)))]
    guard (k < 65536)
    let bin ← aBin? op
    return aMov 13 rA ++ [.ordinary (.set 14 (.li (BitVec.ofNat 16 k.toNat))),
      .ordinary (.set 0 (.bin bin 13 14))] ++ aMov rD 0
  | .cmp .eq false d a b =>
    if info.atReg d == .flags .eq none then do
      let rA ← reg a
      let rB ← reg b
      some [.cmp rA rB]
    else none
  | _ => none

private def aRel19 (d : Int) : BitVec 19 := BitVec.ofInt 19 (d / 4)
private def aRel26 (d : Int) : BitVec 26 := BitVec.ofInt 26 (d / 4)

private def aTerm? (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo) (bi : Nat)
    (offs : Array Nat) (pc : Nat) (term : SinterSlot) :
    Option (List AInstruction × List AInstruction) := do
  let edgeMoves := fun (t o : UInt16) (n : UInt8) => do
    let blk ← fn.blocks[t.toNat]?
    let actuals ← fn.getArgs o n
    let formals ← fn.getArgs blk.paramsOff blk.paramsCnt
    let bs := Arm64.emitParallelMoves plan plan actuals formals
    let ms ← scheduled aCopies plan actuals formals
    return (bs, ms.map Flags.Ins.ordinary)
  match term with
  | .ret .i64 r _ =>
    let rR ← aRegOf? plan r
    let ins := aMov 0 rR
    return (ins, ins)
  | .br t o n _ =>
    let (bs, ms) ← edgeMoves t o n
    let j := if t.toNat == bi + 1 then [] else
      let d : Int := ((offs[t.toNat]?.getD 0 : Nat) : Int) - (pc + bs.length : Nat)
      [.ordinary (.go (aRel26 d))]
    return (ms ++ j, ms ++ j)
  | .brCond c t toff tn f foff fnn _ =>
    let (tm, tms) ← edgeMoves t toff tn
    let (fm, fms) ← edgeMoves f foff fnn
    let fusedEq := info.atReg c == .flags .eq none
    match info.atReg c with
    | .flags .eq none | .ordinary => pure ()
    | _ => none
    let rC? := aRegOf? plan c
    let base := pc
    let flip := t.toNat == bi + 1 || (!tm.isEmpty && fm.isEmpty && f.toNat != bi + 1)
    let (a, am, ams, b, bm, bms) :=
      if flip then (f, fm, fms, t, tm, tms) else (t, tm, tms, f, fm, fms)
    let target := fun (r : UInt16) => ((offs[r.toNat]?.getD 0 : Nat) : Int)
    let d := target a - base
    let direct := am.isEmpty && fn.numOps.toNat < 4096 && fn.argsSlab.size < 16384
    let firstLen : Nat := if direct then 4 else 8 + am.length
    let jmpB : List AInstruction :=
      if b.toNat == bi + 1 then [] else
      [.ordinary (.go (aRel26 (target b - (base + firstLen + bm.length : Nat))))]
    let (armA, armB) ←
      if direct then
        let rel := aRel19 d
        if fusedEq then
          let eqFlag := !flip
          some ([.jump eqFlag true rel], [.jump eqFlag false rel] ++ bms ++ jmpB)
        else do
          let rC ← rC?
          let nzFlag := !flip
          some ([.ordinary (.branchZero rC nzFlag true rel)],
                [.ordinary (.branchZero rC nzFlag false rel)] ++ bms ++ jmpB)
      else
        let skipRel := aRel19 (8 + am.length : Nat)
        let jmpA : List AInstruction := [.ordinary (.go (aRel26 (d - (4 + am.length : Nat))))]
        if fusedEq then
          let gEq := flip
          some ([.jump gEq false skipRel] ++ ams ++ jmpA,
                [.jump gEq true skipRel] ++ bms ++ jmpB)
        else do
          let rC ← rC?
          let gNz := flip
          some ([.ordinary (.branchZero rC gNz false skipRel)] ++ ams ++ jmpA,
                [.ordinary (.branchZero rC gNz true skipRel)] ++ bms ++ jmpB)
    return if flip then (armA, armB) else (armB, armA)
  | _ => none

/-- Synthesize a symbolic graph for register code, or a graph of
    allocation-aware machine sites for the path checker. -/
def buildGraphArm64 (m : SinterModule) (w : Arm64.Arm64ModWitness) : Option (Graph AInstruction) := do
  guard (m.funcs.size == w.funcs.size && m.entryFunc == 0)
  let fn ← m.funcs[0]?
  let fw ← w.funcs[0]?
  let plan := fw.alloc
  if needsSites m plan then
    return { prologue := [], nodes := [], sites := ← aSites m w }
  let info := Arm64.flow fn plan false
  let pro ← aPrologue? fn plan
  let flow := TreeScan.analyze fn
  let live := callLiveTable fn
  let bodyFn := Arm64.bodyTemplate false live fn plan #[fw.entryOff] info
  let mut nodes : List (Node AInstruction) := []
  for bi in List.range fn.blocks.size do
    let blk ← fn.blocks[bi]?
    let slots := flow.bodies[bi]!
    let lives := blockLiveBefore fn flow bi
    let mut off ← fw.blkOffs[bi]?
    let mut pc := blk.startOp.toNat
    for (sl, lv) in (slots.take (slots.length - 1)).zip (lives.take (lives.length - 1)) do
      let bs ← bodyFn off sl
      let ins ← aBodySlot? fn plan info sl
      let lp ← livePairs (aRegOf? plan) info sl lv
      nodes := nodes ++ [{ pos := ⟨bi.toUInt16, pc.toUInt32⟩, addr := BitVec.ofNat 64 off,
                           live := lp, no := ins }]
      off := off + bs.length
      pc := pc + 1
    let term ← slots.getLast?
    let lv ← lives.getLast?
    let (noIns, yesIns) ← aTerm? fn plan info bi fw.blkOffs off term
    let lp ← livePairs (aRegOf? plan) info term lv
    nodes := nodes ++ [{ pos := ⟨bi.toUInt16, pc.toUInt32⟩, addr := BitVec.ofNat 64 off,
                         live := lp, no := noIns, yes := yesIns }]
  return { prologue := pro, nodes }

def xPath (o : Oracle) : Path.Machine X.Stream where
  step := fun p => runX64Steps Scalar.baseProfile o 1 p.1 p.2
  pc := fun p => p.1.cpu.rip
  read := fun p plan => locValX64 plan p.1
  slot := fun p => X.address p.1.cpu.gpr.rbp
  byte := fun p a => UInt8.ofBitVec (p.1.proc.mm.mem.readByte a)
  endOK := fun p v => p.1.cpu.gpr.rax == v.toBitVec && p.1.cpu.gpr.rsp == 0x12000

def aPath : Path.Machine ArmState where
  step := fun s => some (stepi s)
  pc := read_pc
  read := fun s plan r => (locValArm64 plan s r).map UInt64.ofBitVec
  slot := fun s => A.spillAddress (read_gpr 64 29 s)
  byte := fun s a => UInt8.ofBitVec (s.mem a)
  endOK := fun s v => read_err s == .None && read_gpr 64 0 s == v.toBitVec &&
    read_gpr 64 31 s == armStackTop

/-- Both entry states install the ABI view table and the supplied payload
    bytes in the writable page at 0x12000. Byte agreement is checked before
    the first instruction, after each transfer and again after return. -/
def viewPage (ar : Array ArenaView) (off : Nat) : BitVec 8 := Id.run do
  if let some v := ar[off / 32]? then
    let q := match off % 32 / 8 with
      | 0 => v.basePtr
      | 1 => v.maskPow2Minus1
      | 2 => v.byteLen
      | _ => 0
    return (q >>> (8 * (off % 8)).toUInt64).toUInt8.toBitVec
  let a := 0x12000 + off
  for v in ar do
    if v.basePtr.toNat ≤ a then
      if let some x := v.bytes.data[a - v.basePtr.toNat]? then return x.toBitVec
  return 0

def xViewEntry (code : ByteArray) (args : List UInt64) (ar : Array ArenaView) : State :=
  let s := x64CallEntry code args
  let mem := s.proc.mm.mem
  let updated : ZellicX86.Memory := { mem with
    backings := fun p =>
      if p == 18 then .priv (fun off => viewPage ar off.toNat) else mem.backings p }
  {s with proc := {s.proc with mm := {s.proc.mm with mem := updated}}}

def armViewEntry (code : ByteArray) (args : List UInt64) (ar : Array ArenaView) :=
  let s := armCallEntry code 0 args
  write_gpr 64 0 0x12000 {s with mem := fun a =>
    if 0x12000 ≤ a.toNat && a.toNat < 0x13000 then viewPage ar (a.toNat - 0x12000) else 0}

def pageFits (ar : Array ArenaView) : Bool :=
  ar.size ≤ 128 && ar.all fun v => 0x12000 + 32 * ar.size ≤ v.basePtr.toNat &&
    v.basePtr.toNat + v.bytes.size ≤ 0x13000

def checkPathX64 (m : SinterModule) (code : ByteArray) (w : X64.X64ModWitness)
    (o : Oracle) (fuel : Nat) (args : List UInt64) (ar : Array ArenaView) : Bool :=
  pageFits ar && checkNativeModuleX64 m code w &&
    (buildGraphX64 m w).any fun g =>
      Path.checkEntry (xPath o) g m code.size fuel args ar (xViewEntry code args ar,0)

def checkPathArm64 (m : SinterModule) (code : ByteArray) (w : Arm64.Arm64ModWitness)
    (fuel : Nat) (args : List UInt64) (ar : Array ArenaView) : Bool :=
  pageFits ar && checkNativeModuleArm64 m code w &&
    (buildGraphArm64 m w).any fun g =>
      Path.checkEntry aPath g m code.size fuel args ar (armViewEntry code args ar)

theorem path_x64 {m : SinterModule} {code : ByteArray} {w : X64.X64ModWitness}
    {o : Oracle} {fuel : Nat} {args : List UInt64} {ar out : Array ArenaView}
    {v : UInt64} {sn : List ObserveSnap}
    (ok : checkPathX64 m code w o fuel args ar = true)
    (ev : evalModule fuel m args ar = some (.returned v out sn)) :
    ∃ steps s k, runX64Steps Scalar.baseProfile o steps (xViewEntry code args ar) 0 = some (s,k) ∧
      s.cpu.gpr.rax = v.toBitVec ∧ s.cpu.gpr.rsp = 0x12000 ∧ s.cpu.rip = 0x100 ∧
      Path.memoryOK (xPath o) (s,k) out = true := by
  have model : Path.Steps (xPath o) (X.Reach o) := ⟨fun _ => ⟨0,rfl⟩,X.trans,fun eq => ⟨1,eq⟩⟩
  simp only [checkPathX64,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨_,g,_,checked⟩ := ok
  obtain ⟨⟨s,k⟩,⟨n,run⟩,pc,done,mem⟩ := model.entry_sound checked ev
  simp only [xPath,Bool.and_eq_true,beq_iff_eq] at done
  exact ⟨n,s,k,run,done.1,done.2,pc,mem⟩

theorem path_arm64 {m : SinterModule} {code : ByteArray} {w : Arm64.Arm64ModWitness}
    {fuel : Nat} {args : List UInt64} {ar out : Array ArenaView}
    {v : UInt64} {sn : List ObserveSnap}
    (ok : checkPathArm64 m code w fuel args ar = true)
    (ev : evalModule fuel m args ar = some (.returned v out sn)) :
    ∃ steps s, runArm64Steps steps (armViewEntry code args ar) = s ∧
      read_err s = .None ∧ read_gpr 64 0 s = v.toBitVec ∧ read_gpr 64 31 s = armStackTop ∧
      read_pc s = 0x100 ∧ Path.memoryOK aPath s out = true := by
  have model : Path.Steps aPath A.Reach :=
    ⟨fun _ => ⟨0,rfl⟩,(A.machine code).trans,fun eq => ⟨1,Option.some.inj eq⟩⟩
  simp only [checkPathArm64,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨_,g,_,checked⟩ := ok
  obtain ⟨s,⟨n,run⟩,pc,done,mem⟩ := model.entry_sound checked ev
  simp only [aPath,Bool.and_eq_true,beq_iff_eq] at done
  exact ⟨n,s,run,done.1.1,done.1.2,done.2,pc,mem⟩

#trjitt_verify_axioms path_x64
#trjitt_verify_axioms path_arm64

/-- Zero hand-written graphs: `buildGraphX64` and `buildGraphArm64` automatically synthesize
    passing CFG refinement certificates for both `Swap.swap` and `Fused.gate`. -/
theorem auto_swap_and_fused_valid :
    (match buildGraphX64 Swap.swap Swap.xResult.2, buildGraphArm64 Swap.swap Swap.aResult.2,
           buildGraphX64 Fused.gate Fused.xOut.2, buildGraphArm64 Fused.gate Fused.aOut.2 with
     | some gxS, some gaS, some gxF, some gaF =>
       checkGraph xIsa gxS Swap.swap (layoutX64 Swap.swap Swap.xResult.2) &&
       checkGraph aIsa gaS Swap.swap (layoutArm64 Swap.swap Swap.aResult.2) &&
       checkGraph xIsa gxF Fused.gate (layoutX64 Fused.gate Fused.xOut.2) &&
       checkGraph aIsa gaF Fused.gate (layoutArm64 Fused.gate Fused.aOut.2)
     | _, _, _, _ => false) = true := by decide +kernel

/-- Multi-block countdown loop with fused `cmp .eq` exit test and parallel-move back-edge,
    certified end-to-end via `buildGraphX64` / `buildGraphArm64` with zero hand-authored graphs! -/
def loopFusedFn : SinterFunc :=
  SinterFunc.ofSlots "loop_fused_eq" 2 .i64
    #[.i64, .i64, .tok, .i64, .i64, .i64, .tok, .i64, .tok, .i64, .i64, .tok]
    #[⟨0, 2, 0, 2, 2⟩, ⟨2, 5, 4, 2, 6⟩, ⟨5, 6, 0, 0, 8⟩, ⟨6, 9, 0, 0, 11⟩]
    #[.const64 .i64 3 0, .br 1 2 2 2,
      .observePt 1 6, .cmp .eq false 7 4 3, .brCond 7 2 0 0 3 0 0 6,
      .ret .i64 5 8,
      .aluImm .sub64 9 4 1, .alu .xor64 10 5 1, .br 1 6 2 11]
    #[0, 1, 0, 1, 4, 5, 9, 10]

def loopFusedMod : SinterModule := { funcs := #[loopFusedFn], entryFunc := 0 }
def loopFusedX := (X64.emitModuleX64 loopFusedMod).getD (ByteArray.empty, default)
def loopFusedA := (Arm64.emitModuleArm64 loopFusedMod).getD (ByteArray.empty, default)
def loopFusedXGraph := (buildGraphX64 loopFusedMod loopFusedX.2).getD ⟨[], [], []⟩
def loopFusedAGraph := (buildGraphArm64 loopFusedMod loopFusedA.2).getD ⟨[], [], []⟩

private theorem emit_eq_getD {α : Type} [Inhabited α] (o : Option α) (h : o.isSome = true) :
    o = some (o.getD default) := by
  cases o with
  | none => cases h
  | some _ => rfl

theorem auto_loopFused_certified :
    checkModuleWf loopFusedMod = true ∧
    X64.emitModuleX64 loopFusedMod = some loopFusedX ∧
    Arm64.emitModuleArm64 loopFusedMod = some loopFusedA ∧
    checkNativeModuleX64 loopFusedMod loopFusedX.1 loopFusedX.2 = true ∧
    checkNativeModuleArm64 loopFusedMod loopFusedA.1 loopFusedA.2 = true ∧
    checkGraph xIsa loopFusedXGraph loopFusedMod (layoutX64 loopFusedMod loopFusedX.2) = true ∧
    checkGraph aIsa loopFusedAGraph loopFusedMod (layoutArm64 loopFusedMod loopFusedA.2) = true :=
  ⟨by decide +kernel,
   emit_eq_getD _ (by decide +kernel),
   emit_eq_getD _ (by decide +kernel),
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

theorem auto_loopFused_machines (n k : UInt64) (o : Oracle) {fuel : Nat} {v : UInt64}
    {ar : Array ArenaView} {sn : List ObserveSnap}
    (ev : evalModule fuel loopFusedMod [n, k] #[] = some (.returned v ar sn)) :
    (∃ steps s t, runX64Steps Scalar.baseProfile o steps (x64CallEntry loopFusedX.1 [n, k]) 0 = some (s, t) ∧
      s.cpu.gpr.rax = v.toBitVec ∧ s.cpu.gpr.rsp = 0x12000 ∧ s.cpu.rip = 0x100) ∧
    (∃ steps s, runArm64Steps steps (armCallEntry loopFusedA.1 0 [n, k]) = s ∧
      read_err s = .None ∧ read_gpr 64 0 s = v.toBitVec ∧ read_gpr 64 31 s = armStackTop ∧
      read_pc s = 0x100) :=
  ⟨simulates_multiblock_cfg_x64 auto_loopFused_certified.2.2.2.1 auto_loopFused_certified.2.2.2.2.2.1 o ev,
   simulates_multiblock_cfg_arm64 auto_loopFused_certified.2.2.2.2.1 auto_loopFused_certified.2.2.2.2.2.2 ev⟩

#trjitt_verify_axioms auto_swap_and_fused_valid
#trjitt_verify_axioms auto_loopFused_certified
#trjitt_verify_axioms auto_loopFused_machines

end AutoGraph
end Sinter.Cert
