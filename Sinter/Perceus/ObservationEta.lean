-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.AnfRegion

/-!
An arm is a local source of facts about its scrutinee. A boxed match
establishes its tag, arity, and all field values. The rule below uses
this to cancel exact reassembly, including records with raw tails.
The original match still runs. In particular a malformed external
value must still select the same fallback or fail.
-/
set_option autoImplicit false
namespace Sinter.Perceus
namespace ObservationEta

private def fits (rawReads ps : List Nat) : SlotRep → Bool
  | .scannedPtr raw =>
    raw.toNat ≤ ps.length && ps.length - raw.toNat < 256 &&
    ps.filter rawReads.contains == ps.drop (ps.length - raw.toNat)
  | _ => false

/-- Intervening lets are kept in order, even calls which could diverge.
    Stop on shadowing or a competing demand for one of the fields. -/
private def forward (raw : List Nat) (parent : Nat) (tag : UInt16) (ps : List Nat) :
    Nat → AnfExp → AnfExp
  | n+1, .letVal x r b rep =>
    if x = parent ∨ x ∈ ps then .letVal x r b rep
    else if r = .ctorBox tag (ps.map .var) ∧ fits raw ps rep ∧
        !ps.any (fun v => expMentionsVar v b) then
      .letVal x (.atom (.var parent)) b rep
    else if ps.any (fun v => rhsTouchesVar v r) then .letVal x r b rep
    else .letVal x r (forward raw parent tag ps n b) rep
  | _, e => e

private theorem keepFields (ρ : PureEnv) (x : Nat) (w : PureVal)
    (ps : List Nat) (h : x ∉ ps) :
    evalPureAtoms (ρ.bind x w) (ps.map .var) = evalPureAtoms ρ (ps.map .var) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [List.map_cons, evalPureAtoms, evalPureAtom, CallArity.lookup,
      ite_eq_right h.1, ih h.2]

private theorem forward_eq (raw : List Nat) (parent : Nat) (tag : UInt16) (ps : List Nat)
    (vs : List PureVal) (ds : List AnfFunDecl) (js : List PureJp)
    (ρ : PureEnv) (hp : ρ.lookup? parent = some (.ctor tag vs))
    (hf : evalPureAtoms ρ (ps.map .var) = some vs)
    (limit fuel : Nat) (b : AnfExp) :
    evalPureExp fuel ds ρ js (forward raw parent tag ps limit b) =
    evalPureExp fuel ds ρ js b := by
  induction limit generalizing fuel b ρ with
  | zero => rfl
  | succ n ih =>
    cases b <;> try rfl
    case letVal x r b rep =>
      rw [forward]
      split
      · rfl
      next free =>
        obtain ⟨hx,hs⟩ := not_or.mp free
        split
        next hit =>
          have eq (i : Nat) : evalPureRhs i ds ρ (.atom (.var parent)) =
              evalPureRhs i ds ρ r := by
            rw [hit.1]
            cases i <;> simp only [evalPureRhs,evalPureAtom,hp,hf,Option.map_some]
          cases fuel <;> simp only [evalPureExp,eq]
        split
        · rfl
        cases fuel with
        | zero => rfl
        | succ i =>
          simp only [evalPureExp.eq_def (i+1)]
          cases evalPureRhs i ds ρ r with
          | none => rfl
          | some w =>
            exact ih _ (by rw [CallArity.lookup, ite_eq_right hx, hp])
              (by rw [keepFields _ _ _ _ hs, hf]) i b

/-- Leave single-field wrapper opportunities to ObservationState.
    Each of the scanned and raw counts has one byte in packSplitObjHdr.
    Check the total bound before testing binder distinctness. -/
private def edit (raw : List Nat) (x : Nat) (t : UInt16) (ps : List Nat) (b : AnfExp) :=
  if (2 ≤ ps.length ∧ ps.length ≤ 510) ∧ ps.Nodup ∧ x ∉ ps then forward raw x t ps 12 b else b

private theorem edit_eq (raw : List Nat) (x : Nat) (t : UInt16) (ps : List Nat)
    (vs : List PureVal) (ds : List AnfFunDecl) (js : List PureJp)
    (ρ : PureEnv) (hp : ρ.lookup? x = some (.ctor t vs)) (hl : ps.length = vs.length)
    (fuel : Nat) (b : AnfExp) :
    evalPureExp fuel ds (ρ.bindMany ps vs) js (edit raw x t ps b) =
    evalPureExp fuel ds (ρ.bindMany ps vs) js b := by
  unfold edit
  split
  next h =>
    exact forward_eq raw x t ps vs ds js _ (by rw [CallArity.outside _ _ _ _ h.2.2,hp])
      (CallArity.readParams _ h.2.1 hl) _ fuel b
  · rfl

mutual
private def visit (raw : List Nat) : AnfExp → AnfExp
  | .letVal x r b rep => .letVal x r (visit raw b) rep
  | .jp j ps a b => .jp j ps (visit raw a) (visit raw b)
  | .ifScalar c a b => .ifScalar c (visit raw a) (visit raw b)
  | .cases x as d => .cases x (arms raw x as) (match d with
    | some b => some (visit raw b) | none => none)
  | .dup x b => .dup x (visit raw b)
  | .drop x b => .drop x (visit raw b)
  | .reset t x n ps b => .reset t x n ps (visit raw b)
  | .dropReuse t b => .dropReuse t (visit raw b)
  | e => e
private def arms (raw : List Nat) (x : Nat) : List AnfAlt → List AnfAlt
  | [] => []
  | .mk t sc ps b :: as =>
    let child := visit raw b
    .mk t sc ps (if sc then child else edit raw x t ps child) :: arms raw x as
end

private def join (raw : List Nat) (j : PureJp) : PureJp :=
  {j with jpBody := visit raw j.jpBody}

private theorem findJoin (raw : List Nat) (i : Nat) (js : List PureJp) :
    (js.map (join raw)).find? (fun j => j.jpId == i) =
    (js.find? (fun j => j.jpId == i)).map (join raw) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,List.find?_cons,show (join raw j).jpId = j.jpId from rfl]
    split <;> first | rfl | exact ih

private theorem branches_eq (raw : List Nat) (ds : List AnfFunDecl) (n : Nat)
    (ih : ∀ env js e, evalPureExp n ds env (js.map (join raw)) (visit raw e) =
        evalPureExp n ds env js e)
    (ρ : PureEnv) (js : List PureJp) (x : Nat) (v : PureVal)
    (hp : ρ.lookup? x = some v) (as : List AnfAlt) (d : Option AnfExp) :
    CallArity.branches ds ρ (js.map (join raw)) v (arms raw x as) (d.map (visit raw)) n =
    CallArity.branches ds ρ js v as d n := by
  induction as with
  | nil => cases d <;> first | rfl | exact ih _ _ _
  | cons a as rest =>
    cases a with
    | mk t sc ps b =>
      cases v <;> cases sc <;>
        simp only [CallArity.branches,arms,findMatchingPureAlt] <;> try exact rest
      · split
        · exact ih _ _ _
        · exact rest
      · split
        next h =>
          obtain ⟨ht,hl⟩ := Bool.and_eq_true_iff.mp h
          have eq := eq_of_beq ht
          subst t
          exact (edit_eq _ _ _ _ _ _ _ _ hp (eq_of_beq hl) n _).trans (ih _ _ _)
        · exact rest

private theorem evalVisit (raw : List Nat) (ds : List AnfFunDecl)
    (n : Nat) (env : PureEnv) (js : List PureJp) (e : AnfExp) :
    evalPureExp n ds env (js.map (join raw)) (visit raw e) =
    evalPureExp n ds env js e := by
  induction n generalizing env js e with
  | zero => rfl
  | succ n ih =>
    cases e
    case cases x as d =>
      change CallArity.E ds env _ _ (n+1) = CallArity.E ds env js _ (n+1)
      cases d <;> simp only [visit,CallArity.eCases] <;> cases h : env.lookup? x
      · rfl
      · exact branches_eq raw ds n ih env js x _ h as none
      · rfl
      · exact branches_eq raw ds n ih env js x _ h as (some _)
    all_goals simp only [visit,evalPureExp,ih,findJoin] <;> try rfl
    case jp j ps u b => exact ih env (⟨j,ps,env,u⟩::js) b
    case jmp i args =>
      cases js.find? (fun j => j.jpId == i) <;> cases evalPureAtoms env args <;>
        simp [join,ih]
    case ifScalar c a b =>
      cases evalPureAtom env c with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i z
        by_cases h : (z != 0) = true <;> simp [h,ih]

end ObservationEta

/-- A same-fuel local rewrite is valid under arbitrary linked calls.
    No restriction on caller origins, entry points, join continuations,
    escaping PAPs, under-application or over-application is needed. -/
theorem evalPure_mapDecl (f : AnfFunDecl → AnfFunDecl)
    (params : ∀ d, (f d).params = d.params)
    (body : ∀ (ds : List AnfFunDecl) n ρ d,
      evalPureExp n ds ρ [] (f d).body = evalPureExp n ds ρ [] d.body)
    (ds : List AnfFunDecl) (n : Nat) :
    evalPureExp n (ds.map f) = evalPureExp n ds ∧
    evalPureRhs n (ds.map f) = evalPureRhs n ds ∧
    evalPureApply n (ds.map f) = evalPureApply n ds := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨exp,rhs,app⟩ := ih
    refine ⟨?_,?_,?_⟩
    · funext env js e
      cases e <;> simp only [evalPureExp, exp, rhs, List.getElem?_map] <;> try rfl
      rename_i i as
      cases ds[i]? <;> cases evalPureAtoms env as <;> simp [params,body]
    · funext env r
      cases r <;> simp only [evalPureRhs, exp, app, List.getElem?_map] <;> try rfl
      rename_i i as
      cases ds[i]? <;> cases evalPureAtoms env as <;> simp [params,body]
    · funext v vs
      cases v <;> simp only [evalPureApply, exp, app, List.getElem?_map] <;> try rfl
      rename_i i ar xs
      cases ds[i]? <;> simp [params,body]

namespace ObservationEta

def decl (d : AnfFunDecl) : AnfFunDecl :=
  {d with body := visit d.signature.rawReads d.body}

/-- Cancel reassembly on pure ANF before ownership inference. Keep
    every arm and every let binder, including its physical representation. -/
def run (m : AnfModule) : AnfModule := {m with funcs := m.funcs.map decl}

theorem sound (m : AnfModule) (fuel : Nat) (xs : List PureVal) :
    evalPureModule fuel (run m) xs = evalPureModule fuel m xs := by
  have ps (d : AnfFunDecl) : (decl d).params = d.params := rfl
  have eq (ds : List AnfFunDecl) (n : Nat) (ρ : PureEnv) (d : AnfFunDecl) :
      evalPureExp n ds ρ [] (decl d).body = evalPureExp n ds ρ [] d.body :=
    evalVisit d.signature.rawReads ds n ρ [] d.body
  simp only [evalPureModule,run,List.getElem?_map,(evalPure_mapDecl decl ps eq m.funcs fuel).1]
  cases m.funcs[m.entryFunc]? <;> simp [ps,eq]

end ObservationEta
end Sinter.Perceus
