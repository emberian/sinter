/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgCore

/-! A source path can stop at any instruction boundary. In particular
a loop need not have a known trip count, and the last point can be a
call or return handled by another simulation. -/
set_option autoImplicit false
namespace Sinter.Assurance.Body
open Sinter.Ir Sinter.Cert.Cfg

def point (st : ExecState) : Point := ⟨st.blkId,st.pc⟩

inductive Path (m : SinterModule) (covered : Point → Prop) : Nat → ExecState → ExecState → Prop where
  | stop (st) : Path m covered 0 st st
  | next {n st t u} : covered (point st) → stepState m st = some (.next t) →
      Path m covered n t u → Path m covered (n+1) st u

variable {m : SinterModule} {fn : SinterFunc} {st t : ExecState}
  {covered : Point → Prop} {n : Nat}

theorem Path.resume (path : Path m covered n st t) (k : Nat) :
    runSteps (k+n) m st = runSteps k m t := by
  induction path with
  | stop => rfl
  | next _ step _ ih => rw [Nat.add_succ,runSteps,step]; exact ih

/-- The edge uses the actual argument slab and target block. The same
substitution describes both low-word machine models. -/
structure Transfer (fn : SinterFunc) (tgt off : UInt16) (cnt : UInt8)
    (xs ys : List VReg) (dst : Point) : Prop where
  block : ∃ b, fn.blocks[tgt.toNat]? = some b ∧ dst = ⟨tgt,b.startOp⟩ ∧
    fn.getArgs b.paramsOff b.paramsCnt = some ys
  args : fn.getArgs off cnt = some xs
  bound : ∀ v ∈ ys, v.toNat < fn.numRegs.toNat

def arrive (st : ExecState) (dst : Point) (xs ys : List VReg) : ExecState :=
  {st with
    blkId := dst.block,pc := dst.pc,
    regs := bindParams st.regs ys (xs.map (rdReg st.regs)),
    regsHi := bindParamsHi st.regs.size st.regsHi ys (xs.map (rdReg st.regsHi))}

variable {tgt off tok : UInt16} {cnt : UInt8} {xs ys : List VReg} {dst : Point}

theorem Transfer.models (edge : Transfer fn tgt off cnt xs ys dst)
    (sz : st.regs.size = fn.numRegs.toNat) :
    (arrive st dst xs ys).regs.size = fn.numRegs.toNat ∧
    Models (rdReg st.regs) (rename .var ys (xs.map Term.var)) (arrive st dst xs ys).regs := by
  have init : Models (rdReg st.regs) .var st.regs := fun _ => rfl
  have h := init.bind ys (xs.map Term.var) (by rw [sz]; exact edge.bound)
  simp only [List.map_map,show Term.val (rdReg st.regs) ∘ Term.var = rdReg st.regs from rfl] at h
  exact ⟨h.1.trans sz,h.2⟩

theorem Transfer.jump (edge : Transfer fn tgt off cnt xs ys dst)
    (atFn : m.funcs[st.funcId.toNat]? = some fn) (bound : st.blkId.toNat < fn.blocks.size)
    (slot : fn.getSlot? st.pc.toNat = some (.br tgt off cnt tok)) :
    stepState m st = some (.next (arrive st dst xs ys)) := by
  obtain ⟨b,lookup,rfl,params⟩ := edge.block
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp atFn
  obtain ⟨ht,tb⟩ := Array.getElem?_eq_some_iff.mp lookup
  have hb : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size := by rw [eq]; exact bound
  unfold stepState stepWith
  rw [dite_eq_left lt,dite_eq_left hb,eq,slot]
  simp only [ht,↓reduceDIte,tb,edge.args,params]
  <;> rfl

theorem conditional_source {c tb ta fb fa : UInt16} {tn fn' : UInt8}
    (atFn : m.funcs[st.funcId.toNat]? = some fn) (bound : st.blkId.toNat < fn.blocks.size)
    (slot : fn.getSlot? st.pc.toNat = some (.brCond c tb ta tn fb fa fn' tok))
    (choose : (if rdReg st.regs c != 0 then (tb,ta,tn) else (fb,fa,fn')) = (tgt,off,cnt))
    (edge : Transfer fn tgt off cnt xs ys dst) :
    stepState m st = some (.next (arrive st dst xs ys)) := by
  obtain ⟨b,lookup,rfl,params⟩ := edge.block
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp atFn
  obtain ⟨ht,block⟩ := Array.getElem?_eq_some_iff.mp lookup
  have hb : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size := by rw [eq]; exact bound
  unfold stepState stepWith
  rw [dite_eq_left lt,dite_eq_left hb,eq,slot]
  simp only [choose,ht,↓reduceDIte,block,edge.args,params]
  <;> rfl

/-- A single preservation lemma suffices for arbitrary finite prefixes,
including paths that revisit a point with different register values. -/
theorem Path.lift {S : Type} {R : S → S → Prop} {I : ExecState → S → Prop}
    (path : Path m covered n st t)
    (refl : ∀ s, R s s) (trans : ∀ {s u v}, R s u → R u v → R s v)
    (advance : ∀ {a b s}, covered (point a) → stepState m a = some (.next b) → I a s →
      ∃ u, R s u ∧ I b u) {s : S} (initial : I st s) : ∃ u, R s u ∧ I t u := by
  induction path generalizing s with
  | stop => exact ⟨_,refl _,initial⟩
  | next cert step _ ih =>
    obtain ⟨u,run,inv⟩ := advance cert step initial
    obtain ⟨v,more,last⟩ := ih inv
    exact ⟨v,trans run more,last⟩

def start (m : SinterModule) (fn : SinterFunc) (b : SinterBlock)
    (params : List VReg) (args : List UInt64) (ar : Array ArenaView) : ExecState :=
  { funcId := m.entryFunc, blkId := 0, pc := b.startOp, frames := [], arenas := ar, snaps := [],
    regs := bindParams (Array.replicate fn.numRegs.toNat 0) params args }

theorem start_size (b : SinterBlock) (params : List VReg) (args : List UInt64) (ar : Array ArenaView) :
    (start m fn b params args ar).regs.size = fn.numRegs.toNat := by
  have sz (rs : Array UInt64) (xs : List VReg) (vs : List UInt64) :
      (bindParams rs xs vs).size = rs.size := by
    induction xs generalizing rs vs with
    | nil => rfl
    | cons x xs ih =>
      cases vs with
      | nil => rfl
      | cons v vs => exact (ih (wrReg rs x v) vs).trans (wrReg_size ..)
  exact (sz ..).trans (Array.size_replicate ..)

theorem Path.entry {b : SinterBlock} {params : List VReg} {args : List UInt64} {ar : Array ArenaView}
    (atFn : m.funcs[m.entryFunc.toNat]? = some fn) (first : fn.blocks[0]? = some b)
    (formals : fn.getArgs b.paramsOff b.paramsCnt = some params) (len : params.length = args.length)
    (path : Path m covered n (start m fn b params args ar) t) (fuel : Nat) :
    evalModule (fuel+n) m args ar = runSteps fuel m t := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp atFn
  obtain ⟨ok,hb⟩ := Array.getElem?_eq_some_iff.mp first
  unfold evalModule
  rw [dite_eq_left lt]
  simp only [eq,ok,↓reduceDIte,hb,formals,len,beq_self_eq_true,↓reduceIte]
  exact path.resume fuel

end Sinter.Assurance.Body
