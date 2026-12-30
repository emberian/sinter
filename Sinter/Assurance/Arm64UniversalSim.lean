/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Alu
import Sinter.Assurance.Arm64Stack
import Sinter.Assurance.Arm64Source
import Sinter.Assurance.Arm64Branches
import Sinter.Assurance.Arm64Scalar
import Sinter.Assurance.Arm64Layout

/-! Upfront simulation and its limit in the pinned Arm.Exec semantics.
    The successful paths are proved by induction over an unbounded loop
    counter and a stack-bounded recursive argument. The pure comparison
    counterexample has no arena or host ABI precondition to discharge. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Examples

/-- A source result must be observable in the ordinary Arm entry state.
    The entry offset comes from the actual emission witness. -/
def Simulates (m : SinterModule) (args : List UInt64) : Prop :=
  ∀ {code : ByteArray} {w : Arm64.Arm64ModWitness}, Arm64.emitModuleArm64 m = some (code,w) →
  ∀ {fuel : Nat} {ar : Array ArenaView} {rv : UInt64} {after : Array ArenaView}
    {snaps : List ObserveSnap}, evalModule fuel m args ar = some (.returned rv after snaps) →
    ∃ n, let s := armCallEntry code w.funcs[m.entryFunc.toNat]!.entryOff args
      Returned rv (run n s) ∧ G (run n s) 18 = G s 18

private theorem from_entry {m : SinterModule} {x v : UInt64}
    (entry : m.entryFunc = 0) (em : Emitted m)
    (source : ∀ ar, ∃ fuel ss, evalModule fuel m [x] ar = some (.returned v ar ss))
    (isa : ∃ n, let t := run n (armCallEntry (Examples.code m) 0 [x])
      Returned v t ∧ G t 18 = G (armCallEntry (Examples.code m) 0 [x]) 18) :
    Simulates m [x] := by
  intro bytes w emit fuel ar rv after ss ev
  obtain ⟨wit,hw,atZero,_,_⟩ := em
  rw [hw] at emit
  have pair := Prod.mk.inj (Option.some.inj emit)
  obtain ⟨eb,ew⟩ := pair
  subst bytes w
  obtain ⟨k,snaps,he⟩ := source ar
  rw [eval_unique ev he,entry]
  change ∃ n, let s := armCallEntry (Examples.code m) wit.funcs[0]!.entryOff [x]
    Returned v (run n s) ∧ G (run n s) 18 = G s 18
  rw [atZero]
  exact isa

/-- For every input, every arena array and every terminating fuel. -/
theorem loop_simulates_arm (x : UInt64) : Simulates loop [x] :=
  from_entry (v := 0) rfl loop_emitted (fun ar => ⟨_,loop_eval x ar⟩) (loop_arm x)

/-- This bound counts the final zero case as one physical frame. -/
theorem count_simulates_arm (x : UInt64) (room : x.toNat < 2048) : Simulates count [x] :=
  from_entry (v := x) rfl count_emitted (fun ar => ⟨_,_,count_eval x ar⟩) (count_arm x room)

/-- Six nested frames, five recursive BLs, and the initial tail call. -/
theorem arm64_recursive_witness :
    checkIsaSimFragment count = false ∧ Emitted count ∧
    evalModule 28 count [5] #[] = some (.returned 5 #[] []) ∧
    ∃ n, Returned 5 (run n (armCallEntry (code count) 0 [5])) := by
  obtain ⟨w,hw,hzero,_,_⟩ := count_emitted
  have ev : evalModule 28 count [5] #[] = some (.returned 5 #[] []) := count_eval 5 #[]
  obtain ⟨n,ok,_⟩ := count_simulates_arm 5 (by decide) hw ev
  change Returned 5 (run n (armCallEntry _ w.funcs[0]!.entryOff [5])) at ok
  rw [hzero] at ok
  exact ⟨by decide +kernel,count_emitted,ev,n,ok⟩

/-- #tooth The requested implication fails even if X18 preservation is
    dropped. This witness is pure, with small frames and an in-range B. -/
theorem compare_counterexample :
    ∃ (m : SinterModule) (code : ByteArray) (w : Arm64.Arm64ModWitness),
      checkModuleWf m = true ∧ m.funcs.size = 2 ∧ m.funcs[1]!.blocks.size = 2 ∧
      Arm64.emitModuleArm64 m = some (code,w) ∧ checkNativeModuleArm64 m code w = true ∧
      code.size < 1048576 ∧
      (∀ f ∈ w.funcs.toList, Arm64.frameBytes f.alloc.numSpills f.alloc.numSpill128 ≤ 4080) ∧
      evalModule 4 m [9] #[] = some (.returned 1 #[] []) ∧
      ¬∃ n, Returned 1 (run n (armCallEntry code w.funcs[m.entryFunc.toNat]!.entryOff [9])) := by
  obtain ⟨w,hw,zero,small,checked⟩ := compare_emitted
  refine ⟨compareSelf,_,w,compare_source.1,rfl,rfl,hw,checked,by decide +kernel,small,compare_source.2,?_⟩
  change ¬∃ n, Returned 1 (run n (armCallEntry _ w.funcs[0]!.entryOff [9]))
  rw [zero]
  rintro ⟨n,ok,_,pc,_⟩
  exact tooth_cmp_no_return n ⟨ok,pc⟩

open Sinter.Cert.Compositional Sinter.Cert.IsaSimulation

/-- At a .br in any successfully emitted module, the source argument
    lists determine the machine substitution. The instruction address
    and all bytes come from the emitted image. -/
theorem br_of_emission {m : SinterModule} {code : ByteArray} {w : Arm64.Arm64ModWitness}
    {fi bi dest fb : Nat} {fn : SinterFunc} {fw : Arm64.Arm64FuncWitness}
    {slices : Array (List SinterSlot)} {slots : List SinterSlot}
    {block : SinterBlock} {tgt off tok : UInt16} {cnt : UInt8} {xs ys : List VReg}
    (em : Arm64.emitModuleArm64 m = some (code,w)) (size : code.size < 2^64)
    (fnAt : m.funcs[fi]? = some fn) (fwAt : w.funcs[fi]? = some fw)
    (blocks : fn.blockSlices = some slices) (lt : bi < fn.blocks.size)
    (slotList : slices[bi]? = some slots) (last : slots.getLast? = some (.br tgt off cnt tok))
    (lookup : fn.blocks[tgt.toNat]? = some block) (actual : fn.getArgs off cnt = some xs)
    (formal : fn.getArgs block.paramsOff block.paramsCnt = some ys)
    (ordinary : (Layout.info fn).redirect tgt = tgt) (label : fw.blkOffs[tgt.toNat]? = some dest)
    (bound : ScalarLocs fw.alloc fb) (small : fb ≤ 4080) :
    ∃ pc, ∀ (rs : Array UInt64) (live : List VReg) (s : ArmState),
      s.program = Scalar.armImage code →
      Control.Edge fw.alloc rs xs ys live →
      ArmLive fw.alloc s rs (xs ++ live.filter fun v => !ys.contains v) →
      ArmMoves.Frame fw.alloc fb s pc s →
      Control.Target (pc + (Arm64.emitParallelMoves fw.alloc fw.alloc xs ys).length)
        dest ((Layout.info fn).falls bi tgt) →
      Arm64Reach s fun u => ArmMoves.Frame fw.alloc fb s dest u ∧
        ArmLive fw.alloc u (bindParams rs ys (xs.map (rdReg rs))) live := by
  let init := set_program ArmState.default (Scalar.armImage code)
  obtain ⟨_,pc,e,_,encoded,loaded⟩ := Layout.term (s := init) em size rfl fnAt fwAt
    blocks lt slotList last
  refine ⟨pc,?_⟩
  intro rs live s pr edge before frame target
  exact Control.br (fo := offsetsArm64 false m w) (bi := bi) (enc := e)
    lookup actual formal ordinary label encoded bound small edge before frame target
    (loaded.of_program_eq pr)

/-- One recursive descent in both semantics. The source resumes at slot
    three, while BL leaves byte 60 in X30. This extends the frame chain
    even when the suspended frames below it are nonempty. -/
theorem recursive_call {s : ArmState} {b : Nat} {fs : List CallFrame} {x : UInt64}
    (ar : Array ArenaView) (nz : x ≠ 0) (start : At count 28 s)
    (lim : b + 64 < 2^64) (al : b % 16 = 0) (sp : G s 31 = BitVec.ofNat 64 (b+64))
    (arg : G s 1 = x.toBitVec) (table : G s 19 = 0)
    (lr : G s 30 = if fs.isEmpty then 0x100 else 60)
    (inv : ArmStackFramesInv s (b+64) (entry x ar fs).frames) :
    let child := entry (x-1) ar (caller x :: fs)
    (∀ k, runSteps (k+3) count (entry x ar fs) = runSteps k count child) ∧
    Arm64Reach s fun t => At count 28 t ∧ G t 1 = (x-1).toBitVec ∧ G t 30 = 60 ∧
      G t 31 = BitVec.ofNat 64 b ∧ G t 18 = G s 18 ∧ G t 29 = G s 29 ∧
      ArmStackFramesInv t b child.frames := by
  refine ⟨peel x nz ar fs,?_⟩
  apply (Recursive.push start lim al sp).trans
  intro t frame
  obtain ⟨a,ma,ga⟩ := frame.ready.cbz1 88 (by static_word) (by decide) (by decide) (by decide)
  have test : G t 1 ≠ 0 := by
    rw [frame.arg,arg]
    exact fun e => nz (UInt64.eq_of_toBitVec_eq e)
  rw [ite_eq_right test] at a
  apply advance
  apply (Recursive.descend a).mono
  rintro u ⟨ready,link,dec,base,plat,fp,mem⟩
  have saved := frame.toSaved.keep (u := u) lim (fun q _ _ => by rw [mem,ma])
  refine ⟨ready,?_,link,base.trans ((ga _).trans frame.sp),
    plat.trans ((ga _).trans frame.platform),fp.trans ((ga _).trans frame.fp),?_⟩
  · rw [dec,ga,frame.arg,arg]; rfl
  · exact ⟨rfl,rfl,rfl,rfl,by omega,al,saved.link.trans lr,saved.table.trans table,
      inv.keep saved.older⟩

end Sinter.Assurance
