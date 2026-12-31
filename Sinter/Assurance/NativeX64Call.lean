/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Blocks
import Sinter.Assurance.X64Examples
import Sinter.Ir.EvalFast

/-! A non-leaf SysV call with a conditional return and a trap. The trap
is reached with a suspended caller. The return restores the caller, the
saved descriptor register and the incoming return address. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 700000

namespace Sinter.Assurance.Native.CheckedCall
open Sinter.Ir Sinter.Backend Sinter.Cert ZellicX86 Cfg.X Loader
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

def caller := SinterFunc.ofSlots "call" 1 .i64 #[.i64,.tok,.i64,.tok]
  #[⟨0,2,0,1,1⟩] #[.call .i64 2 3 1 0 1 1,.ret .i64 2 3] #[0]

def guardFn := SinterFunc.ofSlots "gate" 1 .i64 #[.i64,.tok,.tok,.tok]
  #[⟨0,1,0,1,1⟩,⟨1,2,0,0,2⟩,⟨2,3,0,0,3⟩]
  #[.brCond 0 1 0 0 2 0 0 1,.ret .i64 0 2,.trap 7] #[0]

def program : SinterModule := {funcs := #[caller,guardFn],entryFunc := 0}

def text : ByteArray := ⟨#[
  0x41,0x57, 0x49,0x89,0xff, 0x4c,0x89,0xff, 0xe8,9,0,0,0,
  0x48,0x89,0xc6, 0x48,0x89,0xf0, 0x41,0x5f, 0xc3,
  0x48,0x85,0xf6, 0x0f,0x84,4,0,0,0, 0x48,0x89,0xf0, 0xc3, 0x0f,0x0b]⟩

theorem emitted : checkModuleWf program = true ∧
    ∃ w, X64.emitModuleX64 program = some (text,w) ∧ w.funcs[program.entryFunc.toNat]!.entryOff = 0 :=
  ⟨by decide +kernel,emittedAtZero program text (by decide +kernel)⟩

def result (x : UInt64) (vs : Arenas) : StepOutcome :=
  if x = 0 then .trapped 7 vs [] else .returned x vs []

private def callee (x : UInt64) (vs : Arenas) : ExecState :=
  {funcId := 1,blkId := 0,pc := 0,regs := #[x,0,0,0],regsHi := #[0,0,0,0],
   frames := [⟨0,0,1,2,#[x,0,0,0],#[]⟩],arenas := vs,snaps := []}

private def choose (s : ExecState) (nonzero : Bool) : Option StepOutcome :=
  let (tgt, aOff, aCnt) : UInt16 × UInt16 × UInt8 := if nonzero then (1,0,0) else (2,0,0)
  if ht : tgt.toNat < guardFn.blocks.size then
    let blk := guardFn.blocks[tgt.toNat]
    match guardFn.getArgs aOff aCnt, guardFn.getArgs blk.paramsOff blk.paramsCnt with
    | some xs, some ys => some (.next {s with
        blkId := tgt, pc := blk.startOp,
        regs := bindParams s.regs ys (xs.map (rdReg s.regs)),
        regsHi := bindParamsHi s.regs.size s.regsHi ys (xs.map (rdReg s.regsHi))})
    | _, _ => none
  else none

theorem source (x : UInt64) (vs : Arenas) : evalModule 4 program [x] vs = some (result x vs) := by
  have first : evalModule 4 program [x] vs = runSteps 3 program (callee x vs) := by
    rw [evalModule_eq_indexed,runSteps_eq_indexed]; rfl
  have step : stepState program (callee x vs) = choose (callee x vs) (x != 0) := by
    rw [← indexedStep_eq]; rfl
  rw [first,runSteps,step,result,runSteps_eq_indexed]
  by_cases h : x = 0
  · subst x; rfl
  rw [show (x != 0) = true by simp [h],ite_eq_right h]
  rfl

/-- Both normal and trapping outcomes, including the arena and snapshot
components, are independent of excess source fuel. -/
theorem outcome_unique {m : SinterModule} {args : AbiWords} {vs : Arenas} {f k : Nat}
    {x y : StepOutcome} (a : evalModule f m args vs = some x)
    (b : evalModule k m args vs = some y) : x = y := by
  have unique {s : ExecState} {i j : Nat} (left : runSteps i m s = some x)
      (right : runSteps j m s = some y) : x = y := by
    induction i generalizing s j with
    | zero => contradiction
    | succ i ih =>
      cases j with
      | zero => contradiction
      | succ j =>
        rw [runSteps] at left right
        split at left <;> rename_i e <;> rw [e] at right
        · contradiction
        · exact ih left right
        · rename_i done final
          cases done
          · exact (final _ rfl).elim
          · exact Option.some.inj (left.symm.trans right)
          · exact Option.some.inj (left.symm.trans right)
  unfold evalModule at a b
  split at a <;> try contradiction
  next hf =>
    rw [dite_eq_left hf] at b
    dsimp only at a b
    split at a <;> try contradiction
    next hb =>
      rw [dite_eq_left hb] at b
      split at a <;> try contradiction
      next fs eq =>
        simp only [eq] at b
        split at a <;> try contradiction
        next arity =>
          rw [ite_eq_left arity] at b
          exact unique a b

private def pc (i : Nat) := BitVec.ofNat 64 (xBase+i)
private def enter (g : Gprs) :=
  let g := g.set rsp (g.rsp-8)
  let g := g.set r15 (g.get rdi)
  let g := g.set rdi (g.get r15)
  g.set rsp (g.rsp-8)

variable {L : Layout}

private theorem dispatch (g : Gprs) (iso : LogicalRelation.Isolated L.vs)
    (room : 16 ≤ L.reserve) (image : L.code = text) :
    Block L (pc 0) g [0x100]
      (Block.branch (pc 22) false (.inr 4) g.rsi) (enter g) [pc 13,g.r15,0x100] := by
  have a := Block.save (L := L) (pc := pc 0) (g := g) (xs := [0x100]) r15 iso
    (by decide) (by simp; omega) (by rw [image]; decide +kernel)
  have b := a.trans (Block.mov r15 rdi (by decide) (by rw [image]; decide +kernel))
  have c := b.trans (Block.mov rdi r15 (by decide) (by rw [image]; decide +kernel))
  have d := c.trans (Block.call 9 iso (by simp) (by simp; omega)
    (by rw [image]; decide +kernel) (by decide +kernel))
  exact d.trans (Block.testBranch rsi false (.inr 4)
    (by rw [image]; decide +kernel) (by rw [image]; decide +kernel) (by decide +kernel))

private theorem resume (image : L.code = text) (x : UInt64)
    (arg : L.state.cpu.gpr.rsi = x.toBitVec) :
    Finish L (pc 31) (enter L.state.cpu.gpr) [pc 13,L.state.cpu.gpr.r15,0x100]
      (.returned x L.vs []) := by
  have a := Block.mov (L := L) (pc := pc 31) (g := enter L.state.cpu.gpr)
    (xs := [pc 13,L.state.cpu.gpr.r15,0x100]) rax rsi (by decide) (by rw [image]; decide +kernel)
  have b := a.trans (Block.ret (by rw [image]; decide +kernel) (by decide +kernel))
  have c := b.trans (Block.mov rsi rax (by decide) (by rw [image]; decide +kernel))
  have d := c.trans (Block.mov rax rsi (by decide) (by rw [image]; decide +kernel))
  have e := d.trans (Block.pop r15 (by decide) (by rw [image]; decide +kernel))
  have f := e.trans (Block.ret (by rw [image]; decide +kernel) (by decide +kernel))
  refine f.finish ?_
  apply Finish.returned
  exact ⟨arg,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem path (iso : LogicalRelation.Isolated L.vs) (room : 16 ≤ L.reserve)
    (image : L.code = text) (x : UInt64) (arg : L.state.cpu.gpr.rsi = x.toBitVec) :
    Finish L (pc 0) L.state.cpu.gpr [0x100] (result x L.vs) := by
  apply (dispatch _ iso room image).finish
  rw [arg,Block.branch,result]
  by_cases h : x = 0
  · subst x
    exact Finish.trap (by rw [image]; decide +kernel) 7 []
  have ne : x.toBitVec ≠ 0 := fun eq => h (UInt64.eq_of_toBitVec_eq eq)
  simp only [bne_iff_ne.mpr ne,Bool.true_eq_false,↓reduceIte,h]
  exact resume image x arg

/-- The actual emitted call for both mapping constructors, all represented
input states, all source fuels and every monitor budget. -/
theorem simulation {code w origin img x vs fuel out reserve table sp}
    (em : X64.emitModuleX64 program = some (code,w))
    (mapped : XMapping code w.funcs[program.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 origin img code [x] vs reserve table sp)
    (space : 16 ≤ reserve)
    (canonical : ∀ a : Addr, sp.toNat - reserve ≤ a.toNat → a.toNat < sp.toNat + 8 →
      a.canonical profile.feat.la57 = true)
    (ev : evalModule fuel program [x] vs = some out) :
    ∃ s : State, Placement.x64 origin img code [x] vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code w.funcs[program.entryFunc.toNat]!.entryOff [x] vs out s := by
  obtain ⟨_,w',ok,offset⟩ := emitted
  rw [em] at ok
  cases ok
  rw [offset] at mapped ⊢
  rw [outcome_unique ev (source x vs)]
  let L : Layout := ⟨origin,img,text,0,[x],vs,reserve,table,sp⟩
  exact ⟨L.state,(path (L := L) iso space rfl x rfl).execution placed mapped iso canonical
    (by change xBase+0 < 2^64; decide)⟩

end Sinter.Assurance.Native.CheckedCall
