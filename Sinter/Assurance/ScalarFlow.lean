/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarMachine
import Sinter.Assurance.DischargedStages

/-! Scalar control flow through the actual post-insertion ANF and
linked procedure. RC and SSA may each advance independently between
branches. This covers fused arithmetic, constant folding, elided RC
work, block arguments and duplicated or hoisted materializations. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
namespace Sinter.Assurance.Lowering.ScalarFlow
open Ir Perceus Perceus.RcSound Cert Cert.LogicalRelation

/-- A local correspondence. Control decisions must agree and both
continuations are checked under their respective source tests. The
register file at a successor is fixed by its predecessor's instruction. -/
inductive Plan (f : SinterFunc) (v : UInt64) :
    RcEnv → List RcJp → AnfExp → Cursor → Prop where
  | ret {e js c a ty r tok rest}
      (read : RcEnv.consumeAtom e a = .ok (.scalar v,rest))
      (fit : FitsAtom e a) (small : Taggable v)
      (atOp : Slot f c (.ret ty r tok)) (word : rdReg c.regs r = tagScalar v) :
      Plan f v e js (.ret a) c
  | emit {e js b c d i} (atOp : Slot f c i) (op : Update f c i d)
      (next : Plan f v e js b d) : Plan f v e js b c
  | atom {e js c dst a x rest b rep}
      (take : RcEnv.consumeAtom e a = .ok (.scalar x,rest))
      (fit : SlotRep.wide rep = false → FitsAtom e a)
      (next : Plan f v (rest.bindOwned dst (.scalar x)) js b c) :
      Plan f v e js (.letVal dst (.atom a) b rep) c
  | prim {e js c op a b x y dst body rep}
      (left : RcEnv.peekAtom e a = .ok (.scalar x))
      (right : RcEnv.peekAtom e b = .ok (.scalar y))
      (fit : SlotRep.wide rep = false → x.toNat < 2^63 ∧ y.toNat < 2^63 ∧
        (evalAnfPrim op x y).toNat < 2^63)
      (next : Plan f v (e.bindOwned dst (.scalar (evalAnfPrim op x y))) js body c) :
      Plan f v e js (.letVal dst (.prim op a b) body rep) c
  | dup {e js c x u b} (read : RcEnv.peekVar? e x = some (.scalar u))
      (next : Plan f v (e.bindOwned x (.scalar u)) js b c) : Plan f v e js (.dup x b) c
  | drop {e js c x u rest b} (take : RcEnv.consumeOwned e x = .ok (.scalar u,rest))
      (next : Plan f v rest js b c) : Plan f v e js (.drop x b) c
  | join {e js c j ps target b}
      (next : Plan f v e (⟨j,ps,target⟩ :: js) b c) : Plan f v e js (.jp j ps target b) c
  | jump {e js c j as jp xs rest}
      (find : List.find? (fun p : RcJp => p.jpId == j) js = some jp)
      (arity : jp.params.length = List.length as)
      (fit : FitsAtoms e as) (take : RcEnv.consumeAtoms e as = .ok (xs,rest))
      (next : Plan f v (rest.bindOwnedMany jp.params xs) js jp.jpBody c) :
      Plan f v e js (.jmp j as) c
  | branch {e js c a y n x r t o k u p q tok ct cf}
      (read : RcEnv.peekAtom e a = .ok (.scalar x))
      (fit : Point.representable (.exp {} e js (.ifScalar a y n) []))
      (atOp : Slot f c (.brCond r t o k u p q tok))
      (guard : rdReg c.regs r = 0 ↔ x = 0)
      (jt : Jump f c t o k ct) (jf : Jump f c u p q cf)
      (yes : x ≠ 0 → Plan f v e js y ct) (no : x = 0 → Plan f v e js n cf) :
      Plan f v e js (.ifScalar a y n) c

variable {f : SinterFunc} {m : SinterModule} {vs : Arenas} {c : Cursor}
  {v : UInt64} {e : RcEnv} {js : List RcJp} {b : AnfExp}

/-- Normalize the low register bank at a cut. Repeated reductions of
nested Array.set! expressions are expensive during elaboration. -/
theorem Plan.cut {f v e js b c} (d : Cursor) (eq : c = d) (tail : Plan f v e js b d) :
    Plan f v e js b c := eq.symm ▸ tail

theorem Plan.machine (plan : Plan f v e js b c)
    (row : m.funcs[m.entryFunc.toNat]? = some f) (frame : Preserved vs vs)
    (block : c.block.toNat < f.blocks.size) : Reaches m vs c v := by
  induction plan with
  | ret _ _ _ slot word => exact Reaches.ret row block slot frame word
  | emit slot op _ ih => exact Reaches.prepend row block slot op frame (ih (op.bound block))
  | @branch e js c a y n x r t o k u p q tok ct cf _ _ slot guard jt jf _ _ yes no =>
    by_cases z : rdReg c.regs r = 0
    · have op : Update f c (.brCond r t o k u p q tok) cf := .no z jf
      exact Reaches.prepend row block slot op frame (no (guard.mp z) (op.bound block))
    · have op : Update f c (.brCond r t o k u p q tok) ct := .yes z jt
      exact Reaches.prepend row block slot op frame (yes (mt guard.mpr z) (op.bound block))
  | atom _ _ _ ih | prim _ _ _ _ ih | dup _ _ ih | drop _ _ ih
  | join _ ih | jump _ _ _ _ _ ih => exact ih block

def Source (ds : List AnfFunDecl) (v : UInt64) (e : RcEnv) (js : List RcJp) (b : AnfExp) :=
  (∃ k, evalRcExp (k+1) ds {} e js b = .ok (.scalar v,{})) ∧
  Along ds (.exp {} e js b []) (fun p => p.inRange ∧ p.representable) ∧ Taggable v

private theorem prim_eval {e : RcEnv} {a b x y} (op : AnfPrimOp)
    (l : e.peekAtom a = .ok (.scalar x)) (r : e.peekAtom b = .ok (.scalar y))
    (ds : List AnfFunDecl) (k : Nat) :
    evalRcRhs (k+1) ds {} e (.prim op a b) = .ok (.scalar (evalAnfPrim op x y),{},e) := by
  rw [evalRcRhs,l]
  simp only [Bind.bind,Except.bind,r]

private theorem atom_eval {e rest : RcEnv} {a x}
    (take : e.consumeAtom a = .ok (.scalar x,rest)) (ds : List AnfFunDecl) (k : Nat) :
    evalRcRhs (k+1) ds {} e (.atom a) = .ok (.scalar x,{},rest) := by
  rw [evalRcRhs,take]
  rfl

theorem Plan.source (plan : Plan f v e js b c) (ds : List AnfFunDecl) :
    Source ds v e js b := by
  induction plan with
  | ret read fit small =>
    refine ⟨⟨0,?_⟩,Along.step ⟨trivial,fit⟩ ?_,small⟩
    · rw [evalRcExp,read]; rfl
    · intro q edge
      cases edge
      refine Along.step ⟨trivial,trivial⟩ ?_
      intro q edge
      cases edge
  | emit _ _ _ ih => exact ih
  | atom take fit _ ih =>
    obtain ⟨⟨k,run⟩,path,small⟩ := ih
    refine ⟨⟨k+1,?_⟩,Along.step ⟨trivial,fit⟩ ?_,small⟩
    · rw [evalRcExp,atom_eval take]; exact run
      all_goals intros; contradiction
    · intro q edge
      cases edge with
      | @rhs n _ _ _ _ _ _ _ _ _ _ _ _ ev =>
        cases n with
        | zero => contradiction
        | succ => rw [atom_eval take] at ev; cases ev; exact path
      | invoke form => rcases form with h | ⟨_,h⟩ <;> contradiction
  | prim l r fit _ ih =>
    obtain ⟨⟨k,run⟩,path,small⟩ := ih
    refine ⟨⟨k+1,?_⟩,Along.step ⟨?_,trivial⟩ ?_,small⟩
    · rw [evalRcExp,prim_eval _ l r]; exact run
      all_goals intros; contradiction
    · intro narrow x y a b
      rw [l] at a
      rw [r] at b
      cases a; cases b; exact fit narrow
    · intro q edge
      cases edge with
      | @rhs n _ _ _ _ _ _ _ _ _ _ _ _ ev =>
        cases n with
        | zero => contradiction
        | succ => rw [prim_eval _ l r] at ev; cases ev; exact path
      | invoke form => rcases form with h | ⟨_,h⟩ <;> contradiction
  | dup read _ ih =>
    obtain ⟨⟨k,run⟩,path,small⟩ := ih
    refine ⟨⟨k+1,?_⟩,Along.step ⟨trivial,trivial⟩ ?_,small⟩
    · rw [evalRcExp,read]; exact run
    · intro q edge
      cases edge with
      | dup pick inc =>
        rw [read] at pick; cases pick
        rw [RcHeap.dupVal] at inc; cases inc; exact path
  | drop take _ ih =>
    obtain ⟨⟨k,run⟩,path,small⟩ := ih
    refine ⟨⟨k+1,?_⟩,Along.step ⟨trivial,trivial⟩ ?_,small⟩
    · rw [evalRcExp,take]; exact run
    · intro q edge
      cases edge with
      | drop pick dec =>
        rw [take] at pick; cases pick
        rw [RcHeap.dropVal] at dec; cases dec; exact path
  | join _ ih =>
    obtain ⟨⟨k,run⟩,path,small⟩ := ih
    refine ⟨⟨k+1,?_⟩,Along.step ⟨trivial,trivial⟩ ?_,small⟩
    · rw [evalRcExp]; exact run
    · intro q edge; cases edge; exact path
  | jump find arity fit take _ ih =>
    obtain ⟨⟨k,run⟩,path,small⟩ := ih
    refine ⟨⟨k+1,?_⟩,Along.step ⟨trivial,fit⟩ ?_,small⟩
    · rw [evalRcExp,find]
      simp only [arity,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,take]
      exact run
    · intro q edge
      cases edge with
      | jump hit _ read =>
        rw [find] at hit; cases hit
        rw [take] at read; cases read; exact path
  | @branch e js c a y n x _ _ _ _ _ _ _ _ _ _ read fit _ _ _ _ _ _ yes no =>
    have ih : Source ds v e js (if x != 0 then y else n) := by
      split
      · exact yes (by simpa using ‹(x != 0) = true›)
      · exact no (by simpa using ‹¬ (x != 0) = true›)
    obtain ⟨⟨k,run⟩,path,small⟩ := ih
    refine ⟨⟨k+1,?_⟩,Along.step ⟨trivial,fit⟩ ?_,small⟩
    · rw [evalRcExp,read]; exact run
    · intro q edge
      cases edge with
      | branch pick => rw [read] at pick; cases pick; exact path

def Entry (rc : AnfModule) (xs : List UInt64) (v : UInt64) :=
  (∀ x ∈ xs, Taggable x) ∧ ∃ d f first ps,
    rc.funcs[rc.entryFunc]? = some d ∧ d.params.length = xs.length ∧
    (linked rc).funcs[(linked rc).entryFunc.toNat]? = some f ∧ f.blocks[0]? = some first ∧
    f.getArgs first.paramsOff first.paramsCnt = some ps ∧ List.length ps = xs.length ∧
    Plan f v (entryEnv d.params (xs.map RcVal.scalar)) [] (entryBody rc.entryFunc d)
      ⟨0,first.startOp,bindParams (Array.replicate f.numRegs.toNat 0) ps (xs.map tagScalar)⟩

private theorem encode (xs : List UInt64) :
    encodeArgs {} (xs.map PureVal.scalar) = (xs.map RcVal.scalar,{}) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,encodeArgs,ih]; rfl

variable {rc : AnfModule} {xs : List UInt64}

theorem Entry.source (cert : Entry rc xs v) :
    ScalarSteps rc (xs.map PureVal.scalar) ∧
    ∃ k, evalRcModule k rc (xs.map PureVal.scalar) = .ok (.scalar v,{}) := by
  obtain ⟨_,d,f,first,ps,src,arity,_,_,_,_,plan⟩ := cert
  obtain ⟨⟨k,run⟩,range,_⟩ := plan.source rc.funcs
  refine ⟨⟨?_,?_⟩,k+1,?_⟩
  · intro u hu _ q path
    rw [src] at hu
    cases hu
    rw [initial,encode] at path
    exact (range q path).1
  · intro u hu _ q path
    rw [src] at hu
    cases hu
    rw [initial,encode] at path
    exact (range q path).2
  · simp only [evalRcModule,src,arity,List.length_map,beq_self_eq_true,↓reduceIte,encode]
    exact run

/-- The scalar path has an empty source heap at return. Smaller RC
budgets can only time out and larger ones preserve the same value. -/
theorem Entry.owned (cert : Entry rc xs v) :
    Owned rc (xs.map PureVal.scalar) (.scalar v) (.scalar v) {} := by
  obtain ⟨_,k,run⟩ := cert.source
  refine ⟨⟨k,?_⟩,?_,.scalar _,?_⟩
  · intro n le
    have h := evalRcModule_extends rc (xs.map PureVal.scalar) le
    rw [run] at h
    exact (h.resolve_left (by simp)).symm
  · intro n a
    rcases evalRcModule_prefix run n with eq | eq <;> rw [eq] <;> simp
  · have free (a : Nat) : ({} : RcHeap).getCell a = .free :=
      getCell_out_of_bounds _ (by simp)
    refine ⟨fun i => ?_,fun i n pl h => ?_,fun i k => ?_⟩
    · rw [free]; rfl
    · rw [free] at h; contradiction
    · rw [free]; simp

/-- The target returns the canonical word with the exact input views.
The checked middle end preserves the complete outcome at the same fuel. -/
theorem Entry.returns (cert : Entry rc xs v) {args w}
    (packed : ScalarArgs (xs.map PureVal.scalar) args w) :
    ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.result = .answer (tagScalar v) ∧
      r.final = w.views ∧ r.exec (linked rc) ∧ r.exec (optimized rc) ∧
      r.safe (linked rc) ∧ r.decoded (.scalar v) {} := by
  obtain ⟨limit,ρ,im,_⟩ := packed.packed
  have ok := im.valid
  have eq := (scalar_args ok limit xs cert.1 args).mp packed
  subst args
  obtain ⟨_,d,f,first,ps,src,arity,row,blk,params,len,plan⟩ := cert
  have small := (plan.source rc.funcs).2.2
  let c : Cursor :=
    ⟨0,first.startOp,bindParams (Array.replicate f.numRegs.toNat 0) ps (xs.map tagScalar)⟩
  have lower : Reaches (linked rc) w.views c v := plan.machine row
    (Preserved.refl ok.spatial) (Array.getElem?_eq_some_iff.mp blk).choose
  have init : start (CompositionalLink.closedEnv (linked rc)) (linked rc).entryFunc
      (xs.map tagScalar) #[] w.views = some (c.state (linked rc) w.views #[] []) := by
    obtain ⟨pos,rfl⟩ := Array.getElem?_eq_some_iff.mp blk
    unfold start
    simp only [CompositionalLink.closedEnv,row,Option.bind_eq_bind,Option.bind_some,
      pos,↓reduceDIte,params,List.length_map,len,beq_self_eq_true,↓reduceIte]
    rfl
  obtain ⟨n,t,sn,steps,ret⟩ := lower #[] []
  let r : Run := ⟨xs.map tagScalar,w,n+1,w.views,sn,.answer (tagScalar v)⟩
  have safe : r.safe (linked rc) := ⟨_,init,n,t,Nat.lt_succ_self n,steps,ret⟩
  obtain ⟨_,ι,empty,_⟩ := packed_nil ok limit
  have exec := Run.exec_of_safe safe
  have opt : r.exec (optimized rc) :=
    (middle_equivalence Runtime.runtimeFuncs.size (linked rc) _ _ _).1 _ exec
  exact ⟨r,rfl,rfl,rfl,rfl,exec,opt,safe,Preserved.refl ok.spatial,w,rfl,ok,
    ι,empty,.inl ⟨small,rfl⟩⟩

theorem Entry.physical (cert : Entry rc xs v) {args w}
    (packed : ScalarArgs (xs.map PureVal.scalar) args w) :
    ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.exec (linked rc) ∧
      r.safe (linked rc) ∧ r.decoded (.scalar v) {} := by
  obtain ⟨r,a,b,_,_,exec,_,safe,dec⟩ := cert.returns packed
  exact ⟨r,a,b,exec,safe,dec⟩

/-- One structural derivation supplies both dynamic fields, including
any other fuel for which the RC interpreter produces a result. -/
theorem Entry.simulate (cert : Entry rc xs v) {k z h args w}
    (run : evalRcModule k rc (xs.map PureVal.scalar) = .ok (z,h))
    (packed : ScalarArgs (xs.map PureVal.scalar) args w) :
    ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.safe (linked rc) ∧ r.decoded z h := by
  obtain ⟨_,n,source⟩ := cert.source
  rcases evalRcModule_prefix source k with timeout | eq
  · rw [run] at timeout; contradiction
  rw [run] at eq
  cases eq
  obtain ⟨r,a,b,_,safe,dec⟩ := cert.physical packed
  exact ⟨r,a,b,safe,dec⟩

/-- Move an entry certificate between linked tables. Only the selected
row and its calling convention are relevant. Other rows may contain
calls, dispatchers or unrelated recursive procedures. -/
theorem Entry.relocate (cert : Entry rc xs v) {target : AnfModule}
    (fit : TableFits target)
    (same : target.funcs[target.entryFunc]? = rc.funcs[rc.entryFunc]?)
    (body : ∀ d, rc.funcs[rc.entryFunc]? = some d →
      entryBody target.entryFunc d = entryBody rc.entryFunc d)
    (emit : ∀ d f, rc.funcs[rc.entryFunc]? = some d → Emits target (d,target.entryFunc) f →
      (linked rc).funcs[(linked rc).entryFunc.toNat]? = some f) :
    Entry target xs v := by
  obtain ⟨small,d,f,first,ps,get,len,row,blk,params,num,plan⟩ := cert
  have nonempty : (linked target).funcs ≠ #[] := by
    intro h
    have pos := fit.1
    rw [h] at pos
    exact Nat.lt_irrefl _ pos
  have src := same.trans get
  obtain ⟨g,atG,em⟩ := linked_at nonempty src
  have eq := emit _ _ get em
  rw [row] at eq
  cases eq
  rcases linked_layout target with ⟨empty,_⟩ | ⟨_,_,_,hit⟩
  · contradiction
  refine ⟨small,d,f,first,ps,src,len,?_,blk,params,num,?_⟩
  · rw [(hit (List.getElem?_eq_some_iff.mp src).choose).1]
    exact atG
  · rw [body _ get]
    exact plan

theorem Entry.unique {z : UInt64} (a : Entry rc xs v) (b : Entry rc xs z) : v = z := by
  obtain ⟨_,n,left⟩ := a.source
  obtain ⟨_,k,right⟩ := b.source
  rcases evalRcModule_prefix left k with h | h <;> rw [right] at h
  · contradiction
  · cases h; rfl

theorem Entry.taggable (cert : Entry rc xs v) : Taggable v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,plan⟩ := cert
  exact (plan.source rc.funcs).2.2

/-- The two stages on a concrete source and argument family. The
physical execution is derived for every formatted world with any number
of guest arenas. No evaluation or successful validation is assumed. -/
def Verified (p : AnfModule) (xs : List UInt64) (v : UInt64) :=
  let rc := perceusCompileModule p
  let inputs := xs.map PureVal.scalar
  PureWf p ∧ TableFits rc ∧ checkModuleWf (linked rc) = true ∧
    (∃ n, evalPureModule n p inputs = some (.scalar v)) ∧ ScalarSteps rc inputs ∧
    Owned rc inputs (.scalar v) (.scalar v) {} ∧
    ∀ w, HeapOK w → HeapLimit w →
      ScalarArgs inputs (xs.map tagScalar) w ∧
      ∃ r : Run, r.args = xs.map tagScalar ∧ r.initial = w ∧ r.result = .answer (tagScalar v) ∧
        r.final = w.views ∧ r.exec (linked rc) ∧ r.exec (optimized rc) ∧
        r.safe (linked rc) ∧ r.decoded (.scalar v) {}

theorem Entry.verified {p : AnfModule} {xs : List UInt64} {v : UInt64}
    (cert : Entry (perceusCompileModule p) xs v)
    (wf : PureWf p) (check : checkModuleWf (image p) = true)
    (pure : ∃ n, evalPureModule n p (xs.map PureVal.scalar) = some (.scalar v)) :
    Verified p xs v := by
  refine ⟨wf,TableFits.of_wf check,check,pure,cert.source.1,cert.owned,?_⟩
  intro w ok limit
  have packed := (scalar_args ok limit xs cert.1 _).mpr rfl
  exact ⟨packed,cert.returns packed⟩

end Sinter.Assurance.Lowering.ScalarFlow
