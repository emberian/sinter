/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.UpliftAppend

set_option autoImplicit false
namespace Sinter.Perceus.Uplift
open TailModMonoid

/-- A loop-invariant chunk may be an arbitrary list supplied by the
    caller. The last chunk is shared, even for a one-step invocation. -/
def chunkBody (f a : Nat) : AnfExp :=
  .ifScalar (.var 0)
    (.letVal 4 (.prim .sub (.var 0) (.scalar 1)) (
     .letVal 5 (.directCall a [.var 1,.var 7]) (
     .tailCall f [.var 4,.var 5,.var 7])))
    (.ret (.var 1))

def chunkStep (a : Nat) : AnfExp :=
  .ifScalar (.var 2)
    (.letVal 5 (.directCall a [.var 7,.var 3]) (
     .letVal 6 (.prim .sub (.var 2) (.scalar 1)) (
     .jmp 0 [.var 6,.var 5])))
    (.tailCall a [.var 1,.var 3])

def chunkLoop (a : Nat) : AnfExp :=
  .ifScalar (.var 0)
    (.letVal 4 (.prim .sub (.var 0) (.scalar 1)) (
     .jp 0 [2,3] (chunkStep a) (.jmp 0 [.var 4,.var 7])))
    (.ret (.var 1))

def copies (c : PureVal) : Nat → PureVal → Option PureVal
  | 0, s => some s
  | n+1, s => (cat c s).bind (copies c n)

theorem copies_succ (c : PureVal) (n : Nat) (s : PureVal) :
    copies c (n+1) s = (copies c n s).bind (cat c) := by
  induction n generalizing s with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, copies]
    cases cat c s with
    | none => rfl
    | some v => exact ih v

def chunks (c : PureVal) : Nat → PureVal → Option PureVal
  | 0, x => some x
  | n+1, x => (copies c n c).bind (cat x)

theorem chunks_step (c x : PureVal) (n : Nat) :
    (cat x c).bind (chunks c n) = chunks c (n+1) x := by
  change (cat x c).bind (fun y => chunks c n y) = _
  cases n with
  | zero => cases h : cat x c <;> simp [chunks,copies,h]
  | succ n =>
    simp only [chunks,copies_succ]
    cases h : copies c n c with
    | none => cases cat x c <;> rfl
    | some y => exact assoc x c y

variable {ds : Table} {a f : Nat}

theorem chunks_source (ha : Has ds a [0,1] (appendBody a))
    (hf : Has ds f [0,1,7] (chunkBody f a))
    (n : Nat) (u : UInt64) (hu : u.toNat = n) (x c : PureVal) :
    call ds f [.scalar u,x,c] = chunks c n x := by
  induction n generalizing u x with
  | zero =>
    have : u = 0 := UInt64.toNat_inj.mp hu
    subst u
    simp [hf.eqn,chunkBody,branch,ret,evalPureAtom,PureEnv.bindMany,PureEnv.bind,
      PureEnv.lookup?,chunks]
  | succ n ih =>
    have nz : u ≠ 0 := by intro he; subst u; simp at hu
    rw [hf.eqn]
    simp [chunkBody,branch,let_prim,let_call,tail_call,evalPureAtom,evalPureAtoms,
      PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,nz,append_eq ha,ih _ (pred_eq hu)]
    exact chunks_step c x n

def chunkEnv (u : UInt64) (x c : PureVal) : PureEnv :=
  [(4,.scalar (evalAnfPrim .sub u 1)),(7,c),(1,x),(0,.scalar u)]

theorem chunks_loop (ha : Has ds a [0,1] (appendBody a)) (u : UInt64) (x c : PureVal)
    (n : Nat) (i : UInt64) (hi : i.toNat = n) (s : PureVal) :
    run ds ((chunkEnv u x c).bindMany [2,3] [.scalar i,s])
      [⟨0,[2,3],chunkEnv u x c,chunkStep a⟩] (chunkStep a) =
    (copies c n s).bind (cat x) := by
  induction n generalizing i s with
  | zero =>
    have : i = 0 := UInt64.toNat_inj.mp hi
    subst i
    simp [chunkStep,chunkEnv,branch,tail_call,evalPureAtoms,evalPureAtom,PureEnv.bindMany,
      PureEnv.bind,PureEnv.lookup?,append_eq ha,copies]
  | succ n ih =>
    have nz : i ≠ 0 := by intro he; subst i; simp at hi
    simp [chunkStep,chunkEnv,branch,let_call,let_prim,evalPureAtoms,evalPureAtom,
      PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,nz,append_eq ha,copies]
    cases cat c s with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      rw [jump _ _ _ _ _ (v := .scalar (evalAnfPrim .sub i 1)) (w := v) rfl]
      exact ih _ (pred_eq hi) v

theorem chunks_eq (ha : Has ds a [0,1] (appendBody a)) (hf : Has ds f [0,1,7] (chunkBody f a))
    {os : Table} (oa : Has os a [0,1] (appendBody a))
    (ofn : Has os f [0,1,7] (chunkLoop a)) (vs : List PureVal) :
    call ds f vs = call os f vs := by
  match vs with
  | [z,x,c] =>
    cases z with
    | scalar u =>
      rw [chunks_source ha hf u.toNat u rfl x c,ofn.eqn]
      cases h : u.toNat with
      | zero =>
        have : u = 0 := UInt64.toNat_inj.mp h
        subst u
        simp [chunkLoop,branch,ret,evalPureAtom,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,chunks]
      | succ n =>
        have nz : u ≠ 0 := by intro he; subst u; simp at h
        simp [chunkLoop,branch,let_prim,evalPureAtom,PureEnv.bindMany,PureEnv.bind,
          PureEnv.lookup?,nz,jp_entry,chunks]
        rw [jump _ _ _ _ _ (v := .scalar (evalAnfPrim .sub u 1)) (w := c) rfl]
        exact (chunks_loop oa u x c n _ (pred_eq h) c).symm
    | ctor | array | pap =>
      simp [hf.eqn,ofn.eqn,chunkBody,chunkLoop,branch,evalPureAtom,PureEnv.bindMany,
        PureEnv.bind,PureEnv.lookup?]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [hf.eqn,ofn.eqn]

#trjitt_verify_axioms copies_succ
#trjitt_verify_axioms chunks_step
#trjitt_verify_axioms chunks_source
#trjitt_verify_axioms chunks_loop
#trjitt_verify_axioms chunks_eq

end Sinter.Perceus.Uplift
