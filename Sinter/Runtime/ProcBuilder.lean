-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Ir.Sem

set_option autoImplicit false
namespace Sinter.Runtime
open Sinter.Ir

structure BlkHandle where
  id     : UInt16
  params : List VReg
  tokP   : VReg
  pOff   : UInt16
  pCnt   : UInt8

/-- Iota-strict builder state (`O(1)` list-cons accumulators + explicit `Nat` counters so kernel
    WHNF reduces procedure assembly in `O(N)` steps with zero `StateT` `2^N` beta-duplication). -/
structure FnBuildSt where
  nRegs    : Nat := 0
  nBlks    : Nat := 0
  nSlots   : Nat := 0
  nArgs    : Nat := 0
  regsRev  : List ValTy := []
  blksRev  : List (Nat × SinterBlock) := []
  slotsRev : List SinterSlot := []
  argsRev  : List VReg := []
  curBlk   : UInt16 := 0
  curStart : Nat := 0
  curParO  : UInt16 := 0
  curParC  : UInt8 := 0
  curTokP  : VReg := 0
  liveTok  : VReg := 0

structure AllocBuildM (α : Type) where
  run : FnBuildSt → α × FnBuildSt

instance : Monad AllocBuildM where
  pure a := ⟨fun s => (a, s)⟩
  bind m f := ⟨fun s =>
    match m.run s with
    | (a, ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩) =>
      (f a).run ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩⟩

namespace AllocBuildM

def freshReg (ty : ValTy) : AllocBuildM VReg :=
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩ =>
    (nr.toUInt16, ⟨nr + 1, nb, ns, na, ty :: rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩)⟩

def mapFreshRegs : List ValTy → AllocBuildM (List VReg)
  | [] => pure []
  | ty :: tys => do
    let r ← freshReg ty
    let rs ← mapFreshRegs tys
    return (r :: rs)

def pushArgs (rs : List VReg) : AllocBuildM (UInt16 × UInt8) :=
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩ =>
    let cnt := rs.length
    ((na.toUInt16, cnt.toUInt8),
     ⟨nr, nb, ns, na + cnt, rr, br, sr, rs.reverseAux ar, cb, cs, po, pc, tp, lt⟩)⟩

def peekLiveTok : AllocBuildM VReg :=
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩ =>
    (lt, ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩)⟩

def setLiveTok (tokOut : VReg) : AllocBuildM Unit :=
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, _⟩ =>
    ((), ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, tokOut⟩)⟩

def reserveBlock (paramTys : List ValTy := []) : AllocBuildM BlkHandle := do
  let params ← mapFreshRegs paramTys
  let tokP ← freshReg .tok
  let (pOff, pCnt) ← pushArgs params
  let id ← (⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩ =>
    (nb.toUInt16, ⟨nr, nb + 1, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩)⟩ : AllocBuildM UInt16)
  return { id, params, tokP, pOff, pCnt }

def enterBlock (b : BlkHandle) : AllocBuildM Unit :=
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, _, _, _, _, _, _⟩ =>
    ((), ⟨nr, nb, ns, na, rr, br, sr, ar, b.id, ns, b.pOff, b.pCnt, b.tokP, b.tokP⟩)⟩

def emit (sl : SinterSlot) : AllocBuildM Unit :=
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩ =>
    ((), ⟨nr, nb, ns + 1, na, rr, br, sl :: sr, ar, cb, cs, po, pc, tp, lt⟩)⟩

def sealBlock (term : SinterSlot) : AllocBuildM Unit := do
  emit term
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩ =>
    let blk : SinterBlock := {
      startOp   := cs.toUInt32
      endOp     := ns.toUInt32
      paramsOff := po
      paramsCnt := pc
      tokParam  := tp }
    ((), ⟨nr, nb, ns, na, rr, (cb.toNat, blk) :: br, sr, ar, cb, cs, po, pc, tp, lt⟩)⟩

def constI64 (imm : UInt64) : AllocBuildM VReg := do
  let d ← freshReg .i64
  emit (.const64 .i64 d imm)
  return d

def alu (op : AluOp) (a b : VReg) : AllocBuildM VReg := do
  let d ← freshReg .i64
  emit (.alu op d a b)
  return d

/-- Emit `aluImm` strictly for positive 31-bit immediates (`imm < 0x80000000`) so `Int32` sign-extension is exact. -/
def aluI (op : AluOp) (a : VReg) (imm : UInt32) : AllocBuildM VReg := do
  let d ← freshReg .i64
  emit (.aluImm op d a imm)
  return d

/-- The scan bound is just the low byte. Slab classes count both bytes.
    Keep high bits of oversized requests until the allocation trap checks them. -/
def totalFields (layout : VReg) : AllocBuildM VReg := do
  alu .add64 (← aluI .and64 layout 255) (← aluI .lshr64 layout 8)

def cmp (cc : CmpCond) (a b : VReg) (is32 : Bool := false) : AllocBuildM VReg := do
  let d ← freshReg .i64
  emit (.cmp cc is32 d a b)
  return d

def sel (cond vt vf : VReg) : AllocBuildM VReg := do
  let d ← freshReg .i64
  emit (.select .i64 d cond vt vf)
  return d

def load64 (vid : UInt16) (idx : VReg) (disp : UInt32 := 0) : AllocBuildM VReg := do
  let d ← freshReg .i64
  let tok ← peekLiveTok
  emit (.sliceLoad .w64 true d vid idx tok disp)
  return d

def store64 (vid : UInt16) (idx valReg : VReg) (disp : UInt32 := 0) : AllocBuildM Unit := do
  let tokIn ← peekLiveTok
  let tokOut ← freshReg .tok
  emit (.sliceStore .w64 tokOut vid idx valReg tokIn disp)
  setLiveTok tokOut

def acquire (vid : UInt16) (i : VReg) (off : UInt32 := 0) : AllocBuildM VReg := do
  let r ← freshReg .i64
  let t ← freshReg .tok
  emit (.atomicLoad64 r t .acquire vid i (← peekLiveTok) off)
  setLiveTok t
  return r

def publishWord (vid : UInt16) (i x : VReg) (off : UInt32 := 0) : AllocBuildM Unit := do
  let t ← freshReg .tok
  emit (.atomicStore64 t .release vid i x (← peekLiveTok) off)
  setLiveTok t

def cas (vid : UInt16) (i expected desired : VReg) (off : UInt32 := 0) : AllocBuildM VReg := do
  let r ← freshReg .i64
  let t ← freshReg .tok
  emit (.atomicCas64 r t .acqRel vid i expected desired (← peekLiveTok) off)
  setLiveTok t
  return r

def fetch (op : AtomicRmwOp) (vid : UInt16) (i x : VReg) (off : UInt32 := 0) : AllocBuildM VReg := do
  let r ← freshReg .i64
  let t ← freshReg .tok
  emit (.atomicRmw64 op r t .acqRel vid i x (← peekLiveTok) off)
  setLiveTok t
  return r

def obs (obsId : UInt32) : AllocBuildM Unit := do
  let tok ← peekLiveTok
  emit (.observePt obsId tok)

def callI64 (calleeId : UInt16) (actuals : List VReg) : AllocBuildM VReg := do
  let (aOff, aCnt) ← pushArgs actuals
  let dst ← freshReg .i64
  let tokOut ← freshReg .tok
  let tokIn ← peekLiveTok
  emit (.call .i64 dst tokOut calleeId aOff aCnt tokIn)
  setLiveTok tokOut
  return dst

def endBr (tgt : BlkHandle) (actuals : List VReg := []) : AllocBuildM Unit := do
  let (aOff, aCnt) ← pushArgs actuals
  let tok ← peekLiveTok
  sealBlock (.br tgt.id aOff aCnt tok)

def endBrCond (cond : VReg) (tb : BlkHandle) (tArgs : List VReg)
    (fb : BlkHandle) (fArgs : List VReg) : AllocBuildM Unit := do
  let (tOff, tCnt) ← pushArgs tArgs
  let (fOff, fCnt) ← pushArgs fArgs
  let tok ← peekLiveTok
  sealBlock (.brCond cond tb.id tOff tCnt fb.id fOff fCnt tok)

def endTailCall (calleeId : UInt16) (actuals : List VReg) : AllocBuildM Unit := do
  let (aOff, aCnt) ← pushArgs actuals
  let tok ← peekLiveTok
  sealBlock (.tailCall calleeId aOff aCnt tok)

def endRet (valReg : VReg) : AllocBuildM Unit := do
  let tok ← peekLiveTok
  sealBlock (.ret .i64 valReg tok)

def endTrap (trapCode : UInt32) : AllocBuildM Unit :=
  sealBlock (.trap trapCode)

def lookupSealedBlock (idx : Nat) : List (Nat × SinterBlock) → SinterBlock
  | [] => default
  | (k, b) :: rest => if k == idx then b else lookupSealedBlock idx rest

def buildProc (name : String) (arity : UInt8) (act : AllocBuildM Unit) : SinterFunc :=
  match act.run {} with
  | (_, ⟨_, nb, _, _, rr, br, sr, ar, _, _, _, _, _, _⟩) =>
    let blks := (List.range nb).map fun i => lookupSealedBlock i br
    SinterFunc.ofSlots name arity .i64 ⟨rr.reverse⟩ ⟨blks⟩ ⟨sr.reverse⟩ ⟨ar.reverse⟩

end AllocBuildM

end Sinter.Runtime
