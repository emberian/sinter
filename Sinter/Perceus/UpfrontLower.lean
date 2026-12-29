/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.UpfrontSpecialize
import Sinter.Perceus.TaggedWord
import Sinter.Perceus.CheckPerceusSim
import Sinter.Opt.SsaDce

/-! Instruction selection for the tagged word ABI. Specialization can visit an
arbitrary number of declarations. Its residual expression selects one of the
forms below. Every form has a closed layout, so layout and ownership proofs
are discharged when building the compiler. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Sinter.Perceus.Upfront
open Sinter.Ir Sinter.Opt Sinter.Opt.AeGraph CheckPerceusSim

inductive Kernel where
  | copy | succ | twice | four
  | first | second | sum | sumTwice | diff | mul | band | bor | bxor
  | sum3 | mux
  deriving Repr, DecidableEq

namespace Kernel

def arity : Kernel → Nat
  | .copy | .succ | .twice | .four => 1
  | .sum3 | .mux => 3
  | _ => 2

def expr : Kernel → Expr
  | .copy | .first => .arg 0
  | .second => .arg 1
  | .succ => .prim .add (.arg 0) (.lit 1)
  | .twice => .prim .add (.arg 0) (.arg 0)
  | .four => .prim .add (.prim .add (.arg 0) (.arg 0)) (.prim .add (.arg 0) (.arg 0))
  | .sum => .prim .add (.arg 0) (.arg 1)
  | .sumTwice => .prim .add (.prim .add (.arg 0) (.arg 1)) (.arg 1)
  | .diff => .prim .sub64 (.arg 0) (.arg 1)
  | .mul => .prim .mul (.arg 0) (.arg 1)
  | .band => .prim .bitAnd (.arg 0) (.arg 1)
  | .bor => .prim .bitOr (.arg 0) (.arg 1)
  | .bxor => .prim .bitXor (.arg 0) (.arg 1)
  | .sum3 => .prim .add (.prim .add (.arg 0) (.arg 1)) (.arg 2)
  | .mux => .cond (.arg 0) (.arg 1) (.arg 2)

def forms : List Kernel :=
  [.copy,.succ,.twice,.four,.first,.second,.sum,.sumTwice,.diff,.mul,.band,.bor,.bxor,.sum3,.mux]

def pick (n : Nat) (e : Expr) : Option Kernel :=
  forms.find? fun p => p.arity == n && decide (p.expr = e)

theorem pick_eq {n : Nat} {e : Expr} {p : Kernel} (h : pick n e = some p) :
    p.arity = n ∧ p.expr = e := by
  simpa using List.find?_some h

def lastOp (op : AnfPrimOp) (a b : AnfAtom) : AnfExp :=
  .letVal 5 (.prim op a b) (.ret (.var 5))

def body : Kernel → AnfExp
  | .copy | .first => .ret (.var 0)
  | .second => .ret (.var 1)
  | .succ => lastOp .add (.var 0) (.scalar 1)
  | .twice => lastOp .add (.var 0) (.var 0)
  | .four => .letVal 3 (.prim .add (.var 0) (.var 0)) (lastOp .add (.var 3) (.var 3))
  | .sum => lastOp .add (.var 0) (.var 1)
  | .sumTwice => .letVal 3 (.prim .add (.var 0) (.var 1)) (lastOp .add (.var 3) (.var 1))
  | .diff => lastOp .sub64 (.var 0) (.var 1)
  | .mul => lastOp .mul (.var 0) (.var 1)
  | .band => lastOp .bitAnd (.var 0) (.var 1)
  | .bor => lastOp .bitOr (.var 0) (.var 1)
  | .bxor => lastOp .bitXor (.var 0) (.var 1)
  | .sum3 => .letVal 3 (.prim .add (.var 0) (.var 1)) (lastOp .add (.var 3) (.var 2))
  | .mux => .ifScalar (.var 0) (.ret (.var 1)) (.ret (.var 2))

def anf (p : Kernel) : AnfModule :=
  ⟨[{ name := "entry", params := (List.range p.arity).map (·,.owned), body := p.body }],0⟩

def rc (p : Kernel) := elabPerceusSafe p.anf

theorem elabPerceusSafe_checks (p : Kernel) : checkPerceusModule p.anf p.rc = true := by
  cases p <;> decide +kernel

theorem one {xs : Args} (h : xs.length = 1) : ∃ x, xs = [x] := by
  match xs with
  | [x] => exact ⟨x,rfl⟩
  | [] | _::_::_ => simp at h

theorem two {xs : Args} (h : xs.length = 2) : ∃ x y, xs = [x,y] := by
  match xs with
  | [x,y] => exact ⟨x,y,rfl⟩
  | [] | [_] | _::_::_::_ => simp at h

theorem three {xs : Args} (h : xs.length = 3) : ∃ x y z, xs = [x,y,z] := by
  match xs with
  | [x,y,z] => exact ⟨x,y,z,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h

theorem anf_eval (p : Kernel) (a : Args) (h : a.length = p.arity) :
    evalPureModule 4 p.anf (a.map PureVal.scalar) = some (.scalar (p.expr.eval a)) := by
  cases p <;> first
    | obtain ⟨x,rfl⟩ := one h; rfl
    | obtain ⟨x,y,rfl⟩ := two h; rfl
    | obtain ⟨x,y,z,rfl⟩ := three h; rfl
    | obtain ⟨x,y,z,rfl⟩ := three h
      change evalPureExp 3 _ _ [] (if x != 0 then .ret (.var 1) else .ret (.var 2)) =
        some (.scalar (if x != 0 then y else z))
      split <;> rfl

def slots : Kernel → List SinterSlot × VReg
  | .copy | .first => ([],0)
  | .second => ([],1)
  | .succ => ([.aluImm .add64 2 0 2],2)
  | .twice => ([.aluImm .sub64 2 0 1, .alu .add64 3 2 0],3)
  | .four => ([.aluImm .sub64 2 0 1, .alu .add64 3 2 0,
               .aluImm .sub64 4 0 1, .alu .add64 5 4 0,
               .aluImm .sub64 6 3 1, .alu .add64 7 6 5],7)
  | .sum => ([.aluImm .sub64 3 0 1, .alu .add64 4 3 1],4)
  | .sumTwice => ([.aluImm .sub64 3 0 1, .alu .add64 4 3 1,
                   .aluImm .sub64 5 4 1, .alu .add64 6 5 1],6)
  | .diff => ([.alu .sub64 3 0 1, .aluImm .add64 4 3 1],4)
  | .mul => ([.aluImm .lshr64 3 0 1, .aluImm .sub64 4 1 1, .alu .mul64 5 3 4, .aluImm .add64 6 5 1],6)
  | .band => ([.alu .and64 3 0 1],3)
  | .bor => ([.alu .or64 3 0 1],3)
  | .bxor => ([.alu .xor64 3 0 1, .aluImm .or64 4 3 1],4)
  | .sum3 => ([.aluImm .sub64 4 0 1, .alu .add64 5 4 1,
               .aluImm .sub64 6 5 1, .alu .add64 7 6 2],7)
  | .mux => ([.aluImm .sub64 4 0 1, .select .i64 5 4 1 2],5)

def raw (p : Kernel) : SinterModule :=
  let (ss,r) := p.slots
  let n := p.arity
  let regs := List.replicate n ValTy.i64 ++ [.tok] ++ List.replicate ss.length .i64
  let f := SinterFunc.ofSlots "entry" n.toUInt8 .i64 regs.toArray
    #[⟨0,(ss.length+1).toUInt32,0,n.toUInt8,n.toUInt16⟩]
    (ss ++ [SinterSlot.ret .i64 r n.toUInt16]).toArray ((List.range n).map Nat.toUInt16).toArray
  {funcs := #[f], entryFunc := 0}

def ae (p : Kernel) := (optimizeAeGraph p.raw).1
def ssa (p : Kernel) := eliminateDeadPureSlots p.ae

theorem ae_ok (p : Kernel) :
    checkAeRewriteStrict p.raw p.ae (optimizeAeGraph p.raw).2 = true := by
  cases p <;> decide +kernel

theorem dce_ok (p : Kernel) : checkDceSound p.ae p.ssa = true := by
  cases p <;> decide +kernel

theorem optimizeAeDirect_sound (p : Kernel) (fuel : Nat) (args : Args) (a : Array ArenaView) :
    evalModule fuel p.ae args a = evalModule fuel p.raw args a :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ (ae_ok p)

theorem eliminateDeadSlots_sound (p : Kernel) (args : Args) (a : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k p.ae args a = some o) ↔ (∃ k, evalModule k p.ssa args a = some o) :=
  checkDceSound_evalModule (dce_ok p) args a o

theorem wf (p : Kernel) : checkModuleWf p.ssa = true := by
  have h := dce_ok p
  simp only [checkDceSound, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem tag_diff (x y : UInt64) : tagScalar x - tagScalar y + 1 = tagScalar (x-y) := by
  have h := tagged_add (x-y) y
  rw [UInt64.sub_add_cancel] at h
  rw [← h, UInt64.add_sub_cancel, UInt64.sub_add_cancel]

theorem tag_succ (x : UInt64) : tagScalar x + 2 = tagScalar (x+1) := by
  rw [← tagged_add, show tagScalar 1 = 3 from rfl]
  change _ = tagScalar x - 1 + (1+2)
  rw [← UInt64.add_assoc, UInt64.sub_add_cancel]

theorem tag_mul (x y : UInt64) :
    (tagScalar x >>> 1) * (tagScalar y - 1) + 1 = tagScalar (x * y) := by
  apply UInt64.toNat_inj.mp
  have odd (v : UInt64) : (tagScalar v).toNat = (v.toNat * 2) % 2^64 + 1 := by
    unfold tagScalar
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl]
    change (((v.toNat <<< 1) % 2^64) ||| 1) = _
    rw [Nat.shiftLeft_eq]
    have h : v.toNat * 2 ^ 1 % 2 ^ 64 = ((v.toNat * 2) % 2 ^ 64 / 2) <<< 1 := by
      rw [Nat.shiftLeft_eq]; omega
    rw [h, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 1), Nat.shiftLeft_eq]
  have hsh : (tagScalar x >>> 1).toNat = x.toNat % 2^63 := by
    rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl,
      Nat.shiftRight_eq_div_pow, odd x]
    omega
  have hsub : (tagScalar y - 1).toNat = (y.toNat * 2) % 2^64 := by
    rw [UInt64.toNat_sub, odd y, show (1 : UInt64).toNat = 1 from rfl]
    omega
  rw [UInt64.toNat_add, UInt64.toNat_mul, hsh, hsub, odd (x * y), UInt64.toNat_mul,
    show (1 : UInt64).toNat = 1 from rfl]
  have hmod : (x.toNat % 2^63) * ((y.toNat * 2) % 2^64) % 2^64 =
      ((x.toNat * y.toNat % 2^64) * 2) % 2^64 := by
    have h1 : (x.toNat % 2^63) * (y.toNat * 2) % 2^64 = (x.toNat * y.toNat * 2) % 2^64 := by
      have hx : x.toNat = x.toNat % 2^63 + (x.toNat / 2^63) * 2^63 := by omega
      conv => rhs; rw [hx]
      have hmul : (x.toNat % 2^63 + x.toNat / 2^63 * 2^63) * y.toNat * 2 =
          (x.toNat % 2^63) * (y.toNat * 2) + ((x.toNat / 2^63) * y.toNat) * 2^64 := by
        have : 2^63 * 2 = 2^64 := by decide
        calc (x.toNat % 2^63 + x.toNat / 2^63 * 2^63) * y.toNat * 2
            = (x.toNat % 2^63) * y.toNat * 2 + (x.toNat / 2^63 * 2^63) * y.toNat * 2 := by
              rw [Nat.add_mul, Nat.add_mul]
          _ = (x.toNat % 2^63) * (y.toNat * 2) + (x.toNat / 2^63 * y.toNat) * (2^63 * 2) := by
              simp only [Nat.mul_assoc, Nat.mul_comm (2^63) y.toNat]
          _ = _ := by rw [this]
      rw [hmul, Nat.add_mul_mod_self_right]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h1, Nat.mul_mod,
      Nat.mod_eq_of_lt (by decide : 2 < 2^64)]
  rw [hmod]
  have heven : ((x.toNat * y.toNat % 2^64) * 2) % 2^64 < 2^64 - 1 := by omega
  omega

theorem tag_mux (x y z : UInt64) (small : x.toNat < 2^63) :
    (if (tagScalar x - 1) != 0 then tagScalar y else tagScalar z) =
      tagScalar (if x != 0 then y else z) := by
  have h : tagScalar x - 1 = 0 ↔ x = 0 := by
    have h0 := (tagged_order x 0 small (by decide)).1
    constructor
    · intro hsub
      apply h0.mp
      have : tagScalar x - 1 + 1 = 0 + 1 := congrArg (· + 1) hsub
      rw [UInt64.sub_add_cancel] at this
      exact this
    · intro hx; subst hx; rfl
  by_cases hx : x = 0
  · subst hx; rfl
  · have hnz : tagScalar x - 1 ≠ 0 := fun e => hx (h.mp e)
    simp [hx, hnz]

-- Leave reduction of packed slot fetches to the kernel, as in NativeIsaSim.
local elab "slot_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return []

theorem raw_eval (p : Kernel) (a : Args) (h : a.length = p.arity)
    (small : ∀ x ∈ a, x.toNat < 2^63) :
    evalModule 8 p.raw (a.map tagScalar) #[] = some (.returned (tagScalar (p.expr.eval a)) #[] []) := by
  cases p <;> first
    | obtain ⟨x,rfl⟩ := one h
    | obtain ⟨x,y,rfl⟩ := two h
    | obtain ⟨x,y,z,rfl⟩ := three h
  case succ => refine Eq.trans ?_ (congrArg (fun v => some (StepOutcome.returned v #[] [])) (tag_succ x)); slot_rfl
  case diff => refine Eq.trans ?_ (congrArg (fun v => some (StepOutcome.returned v #[] [])) (tag_diff x y)); slot_rfl
  case mul => refine Eq.trans ?_ (congrArg (fun v => some (StepOutcome.returned v #[] [])) (tag_mul x y)); slot_rfl
  case band => refine Eq.trans ?_ (congrArg (fun v => some (StepOutcome.returned v #[] [])) (tagged_bits x y).1); slot_rfl
  case bor => refine Eq.trans ?_ (congrArg (fun v => some (StepOutcome.returned v #[] [])) (tagged_bits x y).2.1); slot_rfl
  case bxor => refine Eq.trans ?_ (congrArg (fun v => some (StepOutcome.returned v #[] [])) (tagged_bits x y).2.2); slot_rfl
  case mux => refine Eq.trans ?_ (congrArg (fun v => some (StepOutcome.returned v #[] [])) (tag_mux x y z (small x (by simp)))); slot_rfl
  all_goals
    simp only [expr, Expr.eval, evalAnfPrim, ← tagged_add]
    slot_rfl

#trjitt_verify_axioms elabPerceusSafe_checks
#trjitt_verify_axioms anf_eval
#trjitt_verify_axioms optimizeAeDirect_sound
#trjitt_verify_axioms eliminateDeadSlots_sound
#trjitt_verify_axioms raw_eval
#trjitt_verify_axioms wf

end Kernel

def lower (m : AnfModule) : Except String Kernel :=
  match specialize m with
  | none => .error "unsupported ANF operation or specialization depth exceeded"
  | some (n,e) => match Kernel.pick n e with
    | some p => .ok p
    | none => .error s!"unsupported residual scalar expression of arity {n}"

theorem lower_sound {m : AnfModule} {p : Kernel} (ok : lower m = .ok p)
    {a : Args} {fuel : Nat} {v : UInt64}
    (ev : evalPureModule fuel m (a.map PureVal.scalar) = some (.scalar v)) :
    a.length = p.arity ∧ p.expr.eval a = v := by
  unfold lower at ok
  split at ok <;> try contradiction
  rename_i n e he
  split at ok <;> try contradiction
  rename_i q hq
  cases ok
  obtain ⟨hn,hv⟩ := specialize_sound he ev
  obtain ⟨ha,hex⟩ := Kernel.pick_eq hq
  exact ⟨hn.trans ha.symm, hex ▸ hv⟩

def lowerVerifiedAnfToSsa (m : AnfModule) : Except String SinterModule := (lower m).map Kernel.ssa

theorem lowerVerifiedAnfToSsa_sound {m : AnfModule} {ssa : SinterModule}
    (ok : lowerVerifiedAnfToSsa m = .ok ssa) :
    checkModuleWf ssa = true ∧ ∀ (a : Args) (fuel : Nat) (v : UInt64),
      (∀ x ∈ a, x.toNat < 2^63) →
      evalPureModule fuel m (a.map PureVal.scalar) = some (.scalar v) →
      ∃ k, evalModule k ssa (a.map tagScalar) #[] = some (.returned (tagScalar v) #[] []) := by
  unfold lowerVerifiedAnfToSsa at ok
  cases h : lower m with
  | error => rw [h] at ok; contradiction
  | ok p =>
    rw [h] at ok
    cases ok
    refine ⟨p.wf, ?_⟩
    intro a fuel v small ev
    obtain ⟨ha,hv⟩ := lower_sound h ev
    rw [← hv]
    apply (p.eliminateDeadSlots_sound _ _ _).mp
    exact ⟨8, (p.optimizeAeDirect_sound _ _ _).trans (p.raw_eval _ ha small)⟩

#trjitt_verify_axioms lower_sound
#trjitt_verify_axioms lowerVerifiedAnfToSsa_sound
end Sinter.Perceus.Upfront
