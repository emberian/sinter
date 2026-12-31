/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Elab.Tactic.Basic
import Sinter.Assurance.Path
import Sinter.Runtime.Allocator

set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Allocator
open Ir Sinter.Runtime Perceus

def procedure (id : UInt16) : SinterModule := {funcs := runtimeFuncs,entryFunc := id}

def invoke (id : UInt16) (args : List UInt64) (heap work : ArenaView) :=
  evalModule 256 (procedure id) args #[heap,work]

def rd (v : ArenaView) (x : UInt64) (d : UInt32 := 0) := v.readMasked .w64 true x d
def wr (v : ArenaView) (x w : UInt64) (d : UInt32 := 0) := v.writeMasked .w64 x d w

def skip (x : UInt64) : Bool := ((x &&& 1) ||| evalCmp .ult false x 128) != 0
def eq32 (x y : UInt64) : Bool := evalCmp .eq true x y != 0

variable (h w : ArenaView) (x : UInt64)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- As in RuntimeWf, use the kernel's conversion cache for closed
procedure assembly instead of reducing the builder in the elaborator. -/
elab "path_refl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "expected a path equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return []

theorem replay {id args h w path guard result}
    (trace : Path.run 256 (procedure id) args #[h,w] path = (guard,result))
    (ok : guard) : invoke id args h w = result := by
  have H := Path.run_ok 256 (procedure id) args #[h,w] path
  rw [trace] at H
  exact H ok

theorem dupTrace :
    Path.run 256 (procedure procDupIdx) [x] #[h,w] [false,false,false] =
      (skip x = false ∧ eq32 (rd h x) 0 = false ∧ eq32 (rd h x) 0xffffffff = false ∧ True,
       some (.returned x #[wr h x (rd h x + 1),w] [])) := by path_refl

theorem retain_path (ptr : skip x = false) (live : eq32 (rd h x) 0 = false)
    (room : eq32 (rd h x) 0xffffffff = false) :
    invoke procDupIdx [x] h w =
      some (.returned x #[wr h x (rd h x + 1),w] []) :=
  replay (dupTrace h w x) ⟨ptr,live,room,trivial⟩


theorem dupZero :
    Path.run 256 (procedure procDupIdx) [x] #[h,w] [false,true] =
      (skip x = false ∧ eq32 (rd h x) 0 = true ∧ True,
       some (.returned x #[h,w] [])) := by path_refl

theorem dropZero :
    Path.run 256 (procedure procDropLazyIdx) [x] #[h,w] [false,true] =
      (skip x = false ∧ eq32 (rd h x) 0 = true ∧ True,
       some (.returned 0 #[h,w] [])) := by path_refl

theorem dupScalar :
    Path.run 256 (procedure procDupIdx) [x] #[h,w] [true] =
      (skip x = true ∧ True, some (.returned x #[h,w] [])) := by path_refl

theorem dropScalar :
    Path.run 256 (procedure procDropLazyIdx) [x] #[h,w] [true] =
      (skip x = true ∧ True, some (.returned 0 #[h,w] [])) := by path_refl

theorem dupOverflow :
    Path.run 256 (procedure procDupIdx) [x] #[h,w] [false,false,true] =
      (skip x = false ∧ eq32 (rd h x) 0 = false ∧ eq32 (rd h x) 0xffffffff = true ∧ True,
       some (.trapped 11 #[h,w] [])) := by path_refl

theorem dropTrace :
    Path.run 256 (procedure procDropLazyIdx) [x] #[h,w] [false,false,false] =
      (skip x = false ∧ eq32 (rd h x) 0 = false ∧ eq32 (rd h x) 1 = false ∧ True,
       some (.returned 0 #[wr h x (rd h x - 1),w] [])) := by path_refl

def domainRow (w : ArenaView) := (rd w 0 &&& 63) <<< 8
def depth (h w : ArenaView) := rd h (domainRow w) offWorkHead
def hasSpace (h w : ArenaView) :=
  evalCmp .ult false (depth h w + 6) (w.byteLen >>> 3) != 0

def enqueue (h w : ArenaView) (x : UInt64) :=
  #[wr (wr h x (rd h x - 1)) (domainRow w) (depth h w + 1) offWorkHead,
    wr w (depth h w <<< 3) x ReturnABI.dropBase]

theorem lastTrace :
    Path.run 256 (procedure procDropLazyIdx) [x] #[h,w] [false,false,true,true] =
      (skip x = false ∧ eq32 (rd h x) 0 = false ∧ eq32 (rd h x) 1 = true ∧
        hasSpace h w = true ∧ True, some (.returned 1 (enqueue h w x) [])) := by path_refl

theorem fullTrace :
    Path.run 256 (procedure procDropLazyIdx) [x] #[h,w] [false,false,true,false] =
      (skip x = false ∧ eq32 (rd h x) 0 = false ∧ eq32 (rd h x) 1 = true ∧
        hasSpace h w = false ∧ True, some (.trapped 12 #[h,w] [])) := by path_refl

/-- Forget observation snapshots only. Both returns and traps retain the
entire post-state, including the worklist and control rows. -/
inductive Result where
  | ok (value : UInt64) (views : Array ArenaView)
  | trap (code : UInt32) (views : Array ArenaView)
  | stuck

def observe : Option StepOutcome → Result
  | some (.returned v a _) => .ok v a
  | some (.trapped c a _) => .trap c a
  | _ => .stuck

def trace (id : UInt16) (args : List UInt64) (h w : ArenaView) (path : Path.Path) :=
  let r := Path.run 256 (procedure id) args #[h,w] path
  (r.1, observe r.2)

theorem replayObs {id args h w path guard result}
    (cert : trace id args h w path = (guard,result))
    (ok : guard) : observe (invoke id args h w) = result := by
  have H := Path.run_ok 256 (procedure id) args #[h,w] path
  unfold invoke
  have holds : (trace id args h w path).1 := by rw [cert]; exact ok
  rw [H holds]
  exact congrArg Prod.snd cert

def total (layout : UInt64) : UInt64 := (layout &&& (255 : UInt64)) + (layout >>> 8)
def installed (tag layout : UInt64) : UInt64 := ((1 : UInt64) ||| ((tag &&& 65535) <<< 32)) ||| (layout <<< 48)
def boxedTest (x : UInt64) :=
  (evalCmp .uge false x 128 &&& evalCmp .eq false (x &&& 1) 0) != 0
def reuseTest (old layout : UInt64) :=
  (evalCmp .eq false (evalBitClz64 (total (old >>> 48))) (evalBitClz64 (total layout)) &&&
    evalCmp .ule false layout 65535) != 0

theorem reuseTrace (tag layout : UInt64) :
    trace procReuseAllocIdx [x,tag,layout] h w [true,true] =
      (boxedTest x = true ∧ reuseTest (rd h x) layout = true ∧ True,
       .ok x #[wr h x (installed tag layout),w]) := by path_refl

def avoidReset (x : UInt64) :=
  (evalCmp .ne false (x &&& 1) 0 ||| evalCmp .ult false x 128) != 0

def payDebt (h w : ArenaView) (x : UInt64) :=
  (evalCmp .ugt true (rd h x) 1 &&& evalCmp .ne false (depth h w) 0) != 0

def shared (hdr : UInt64) := evalCmp .ugt false (hdr &&& 0xffffffff) 1 != 0
def unique (hdr : UInt64) := evalCmp .eq false (hdr &&& 0xffffffff) 1 != 0
def scanned (hdr : UInt64) := evalCmp .ult false 0 ((hdr >>> 48) &&& 255) != 0

def detach (h w : ArenaView) (x : UInt64) :=
  let h' := wr h x (rd h x &&& 0xffffffff00000000)
  wr h' (domainRow w) (rd h' (domainRow w) offReuseCount + 1) offReuseCount

theorem resetSharedTrace :
    trace procResetIdx [x] h w [false,false,true] =
      (avoidReset x = false ∧ payDebt h w x = false ∧ shared (rd h x) = true ∧ True,
       .ok 0 #[wr h x (rd h x - 1),w]) := by path_refl

theorem resetZeroTrace :
    trace procResetIdx [x] h w [false,false,false,false] =
      (avoidReset x = false ∧ payDebt h w x = false ∧ shared (rd h x) = false ∧
       unique (rd h x) = false ∧ True, .ok 0 #[h,w]) := by path_refl

theorem resetLeafTrace :
    trace procResetIdx [x] h w [false,false,false,true,false] =
      (avoidReset x = false ∧ payDebt h w x = false ∧ shared (rd h x) = false ∧
       unique (rd h x) = true ∧ scanned (rd h x) = false ∧ True,
       .ok x #[detach h w x,w]) := by path_refl

/-- Exact four-slot suffix before block numbering. Even words reach the
original callee and odd words jump over it to the common continuation. -/
theorem outlined_code (s : LowerSt) (callee : UInt16) (v : VReg) :
    let out := ((LowerM.outlinedRetain callee v).run s).2
    let next := s.blocks.size.toUInt16
    let slow := (s.blocks.size + 1).toUInt16
    let tok := (s.regs.size + 1).toUInt16
    let cond := (s.regs.size + 2).toUInt16
    let dst := (s.regs.size + 3).toUInt16
    let result := (s.regs.size + 4).toUInt16
    out.argWords.rev = (v,false) :: s.argWords.rev ∧
    out.ops.rev =
      .br next (s.argWords.size+1).toUInt16 0 result ::
      .call .i64 dst result callee s.argWords.size.toUInt16 1 tok ::
      .brCond cond next 0 0 slow 0 0 s.liveTok ::
      .aluImm .and64 cond v 1 :: s.ops.rev := by
  dsimp only
  constructor
  · path_refl
  have push := Array.size_push (xs := s.blocks)
    (v := { startOp := 0, endOp := 0, paramsOff := s.argWords.size.toUInt16,
            paramsCnt := 0, tokParam := s.regs.size.toUInt16 })
  have p1 := Array.size_push (xs := s.regs) (v := ValTy.tok)
  have p2 := Array.size_push (xs := s.regs.push .tok) (v := ValTy.tok)
  have p3 := Array.size_push (xs := (s.regs.push .tok).push .tok) (v := ValTy.i64)
  have p4 := Array.size_push (xs := ((s.regs.push .tok).push .tok).push .i64) (v := ValTy.i64)
  rw [p1] at p2
  rw [p2] at p3
  rw [p3] at p4
  rw [← push,← p4,← p3,← p2,← p1]
  path_refl

private theorem stickyScalar :
    Path.run 256 (procedure procStickyDupIdx) [x] #[h,w] [true] =
      (skip x = true ∧ True, some (.returned x #[h,w] [])) := by path_refl

/-- On every word accepted by the low-bit guard, both possible retain
helpers return the original word with the exact same arenas and no
observations. The caller discards the result register. -/
theorem outlined_scalar (odd : (x &&& 1 != 0) = true) :
    invoke procDupIdx [x] h w = some (.returned x #[h,w] []) ∧
    invoke procStickyDupIdx [x] h w = some (.returned x #[h,w] []) := by
  have s : skip x = true := by
    have low : x &&& 1 = 1 := by
      simp only [bne_iff_ne] at odd
      have bound : (x &&& 1).toNat ≤ 1 := by
        rw [UInt64.toNat_and]
        exact Nat.and_le_right
      have nz : (x &&& 1).toNat ≠ 0 := fun e => odd (UInt64.toNat_inj.mp e)
      apply UInt64.toNat_inj.mp
      change (x &&& 1).toNat = 1
      omega
    simp only [skip, low, evalCmp, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl
  exact ⟨replay (dupScalar h w x) ⟨s,trivial⟩,
    replay (stickyScalar h w x) ⟨s,trivial⟩⟩

end Sinter.Assurance.Allocator
