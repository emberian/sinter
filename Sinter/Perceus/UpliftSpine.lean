/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.UpliftStream

/-! Map/filter over an existing spine. The first stage forces each head
as a scalar. A malformed head or tail must still fail after fusion. -/
set_option autoImplicit false
namespace Sinter.Perceus.Uplift
open TailModMonoid

def fromList (first sink : Nat) (ss : Stages) : AnfExp :=
  .letVal 3 (.directCall first [.var 0]) (passes sink ss 3)

def scan (f : Nat) (ss : Stages) (s : Sink) : AnfExp :=
  listCases 0 1 3 (.ret (.var 2)) (
    .letVal 5 (.prim .add (.var 1) (.scalar 0)) (emit f s ss 7 (.var 1)))

def decode : PureVal → Option (List UInt64)
  | .scalar n => if n == 0 then some [] else none
  | .ctor t [.scalar x,xs] => if t == 1 then (decode xs).map (x :: ·) else none
  | _ => none

theorem decode_ok (x : PureVal) (xs : List UInt64) (h : decode x = some xs) : x = encode xs := by
  rw [decode.eq_def] at h
  split at h <;> try contradiction
  · split at h <;> try contradiction
    rename_i he
    simp only [beq_iff_eq] at he
    subst_vars
    cases h
    rfl
  · rename_i t a b
    split at h <;> try contradiction
    rename_i he
    simp only [beq_iff_eq] at he
    obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [he,decode_ok b ys hy]
    rfl
termination_by sizeOf x
decreasing_by decreasing_tactic

variable {ds : Table} {f : Nat} {s : Sink} {ss : Stages} {t : Stage}

theorem invalid_stage (hf : Has ds f [0] (stageBody f t)) (x : PureVal) (h : decode x = none) :
    call ds f [x] = none := by
  rw [hf.eqn]
  cases x with
  | scalar u =>
    have nz : u ≠ 0 := by intro eq; subst u; contradiction
    cases t <;> simp [stageBody,listCases,case_of,findMatchingPureAlt,
      PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,nz]
  | ctor tag fs =>
    match hfs : fs with
    | [v,xs] =>
      by_cases eq : tag = 1
      · subst tag
        cases v with
        | scalar u =>
          simp [decode] at h
          have ih := invalid_stage hf xs h
          cases t <;> simp [stageBody,listCases,case_of,findMatchingPureAlt,let_prim,let_call,
            tail_call,branch,evalPureAtom,evalPureAtoms,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,ih]
          split <;> simp [let_call,tail_call,evalPureAtoms,evalPureAtom,PureEnv.bind,PureEnv.lookup?,ih]
        | ctor | array | pap =>
          cases t <;> simp [stageBody,listCases,case_of,findMatchingPureAlt,let_prim,evalPureAtom,
            PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?]
      · cases t <;> simp [stageBody,listCases,case_of,findMatchingPureAlt,
          PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,eq]
    | [] | [_] | _::_::_::_ =>
      cases t <;> simp [stageBody,listCases,case_of,findMatchingPureAlt,
        PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?]
  | array | pap =>
    cases t <;> simp [stageBody,listCases,case_of,findMatchingPureAlt,
      PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?]
termination_by sizeOf x
decreasing_by subst_vars; simp; omega

theorem scan_eq (hf : Has ds f [0,4,2] (scan f ss s)) (x i z : PureVal) :
    call ds f [x,i,z] = (decode x).bind (fun xs => consume s (through ss xs) z) := by
  rw [hf.eqn]
  cases x with
  | scalar u =>
    by_cases eq : u = 0 <;>
      simp [scan,listCases,case_of,findMatchingPureAlt,ret,evalPureAtom,decode,through_nil,consume,
        PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,eq]
  | ctor tag fs =>
    match fs with
    | [v,xs] =>
      by_cases eq : tag = 1
      · subst tag
        cases v with
        | scalar u =>
          have ih := scan_eq hf xs i
          simp [scan,listCases,case_of,findMatchingPureAlt,let_prim,evalPureAtom,decode,
            PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?]
          cases h : decode xs with
          | none =>
            simp only [h,Option.bind_none] at ih
            exact emit_eq ss s [] xs i z false ih 7 1 (by decide) (by decide) (.inl rfl)
              u _ rfl rfl rfl rfl
          | some ys =>
            simp only [h,Option.bind_some] at ih
            exact emit_eq ss s ys xs i z true ih 7 1 (by decide) (by decide) (.inl rfl)
              u _ rfl rfl rfl rfl
        | ctor | array | pap =>
          simp [scan,listCases,case_of,findMatchingPureAlt,let_prim,evalPureAtom,decode,
            PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?]
      · cases v <;> simp [scan,listCases,case_of,findMatchingPureAlt,decode,
          PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,eq]
    | [] | [_] | _::_::_::_ =>
      simp [scan,listCases,case_of,findMatchingPureAlt,decode,PureEnv.bindMany,
        PureEnv.bind,PureEnv.lookup?]
  | array | pap =>
    simp [scan,listCases,case_of,findMatchingPureAlt,decode,PureEnv.bindMany,
      PureEnv.bind,PureEnv.lookup?]
termination_by sizeOf x
decreasing_by simp; omega

theorem spine_fusion {first sink : Nat} (hs : Has ds first [0] (stageBody first t))
    (ok : validStages ds ss) (hk : Has ds sink [0,1] (sinkBody sink s))
    (hf : Has ds f [0,4,2] (fromList first sink ss))
    {os : Table} (ho : Has os f [0,4,2] (scan f ((first,t)::ss) s)) (vs : List PureVal) :
    call ds f vs = call os f vs := by
  match vs with
  | [x,i,z] =>
    rw [hf.eqn,scan_eq ho]
    simp [fromList,let_call,evalPureAtom,evalPureAtoms,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?]
    cases h : decode x with
    | none => rw [invalid_stage hs _ h]; rfl
    | some xs =>
      rw [decode_ok _ _ h,stage_eq hs]
      exact passes_eq hk ss ok _ z 3 (by decide) _ rfl rfl
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [hf.eqn,ho.eqn]

#trjitt_verify_axioms decode_ok
#trjitt_verify_axioms invalid_stage
#trjitt_verify_axioms scan_eq
#trjitt_verify_axioms spine_fusion
end Sinter.Perceus.Uplift
