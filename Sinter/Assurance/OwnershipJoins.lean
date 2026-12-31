/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipCalls

/-! The compiler indexes captures by a bit set and keeps parameters in
source order. The evaluator pushes arguments in reverse order. Join
interfaces agree on the label, arity and multiplicity of each owner. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Sinter.Perceus.Production
open RcSound Plan

abbrev Labels := List (Nat × Nat)

variable {L : Labels} {D : Decls} {js : Joins} {J : JoinEnv} {os bs zs xs : Vars}
  {i n f : Nat} {u b : AnfExp} {as : List AnfAtom}

theorem additions {s : VarBits} (valid : s.Valid) (xs : Vars) :
    (s.add xs).Valid ∧ ∀ x, (s.add xs).contains x = true ↔ x ∈ xs ∨ s.contains x = true := by
  induction xs generalizing s with
  | nil => exact ⟨valid,by simp [VarBits.add]⟩
  | cons v xs ih =>
    obtain ⟨ok,hit⟩ := VarBits.bind_valid valid v true
    obtain ⟨ok',mem⟩ := ih ok
    refine ⟨ok',fun x => ?_⟩
    change ((s.bind v true).add xs).contains x = true ↔ _
    rw [mem,hit,List.mem_cons]
    split <;> grind

structure Tracks (L : Labels) (J : JoinEnv) (js : Joins) : Prop where
  shape : js.map (fun j => (j.id,j.args.length)) = L
  valid : J.captured.Valid
  bits : ∀ v, J.captured.contains v = true ↔ v ∈ reserved js
  labels : J.targets.map Prod.fst = js.map Join.id
  find : ∀ i cap, J.targets.find? (fun t => t.1 == i) = some (i,cap) →
    ∃ j, js.find? (fun j => j.id == i) = some j ∧ cap.Perm j.cap

theorem Tracks.empty : Tracks [] {} [] :=
  ⟨rfl,VarBits.empty_valid,by simp [VarBits.contains_empty,reserved],rfl,by intros; contradiction⟩

theorem Tracks.push (h : Tracks L J js) (j : Join) (eq : xs.Perm j.cap) :
    Tracks ((j.id,j.args.length)::L) (J.push j.id xs) (j::js) := by
  obtain ⟨v,mem⟩ := additions h.valid xs
  refine ⟨by simp [h.shape],v,fun i => ?_,by simp only [JoinEnv.push,List.map_cons,h.labels],?_⟩
  · rw [JoinEnv.push]
    dsimp only
    rw [mem,eq.mem_iff,h.bits]
    simp [reserved]
  · intro i cap hit
    by_cases e : j.id = i
    · subst i
      simp [JoinEnv.push,List.find?] at hit
      subst cap
      exact ⟨j,by simp [List.find?],eq⟩
    · simp [JoinEnv.push,List.find?,beq_eq_false_iff_ne.mpr e] at hit ⊢
      exact h.find i cap hit

def captures (J : JoinEnv) (os xs : Vars) (u : AnfExp) :=
  os.filter fun v => !xs.contains v && liveWithJps J (.build u) v

def inside (J : JoinEnv) (i : Nat) (cap : Vars) (u : AnfExp) :=
  if cap.isEmpty || jumpsTo i u then J.push i cap else J

theorem Tracks.captures_perm (h : Tracks L J js) (p : zs.Perm os) (xs : Vars) (u : AnfExp) :
    (captures J os xs u).Perm (capture zs js xs u) := by
  have eq : (fun v => !xs.contains v && liveWithJps J (.build u) v) =
      (fun v => !xs.contains v && ((LiveInfo.build u).free.contains v || (reserved js).contains v)) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp [liveWithJps,h.bits,or_comm]
  unfold captures capture
  rw [eq]
  exact p.symm.filter _

/-- Supply growth is independent of the shape of the continuation.
In particular a demoted tail call in a later arm cannot shadow a capture. -/
theorem supply (D : Decls) (n : Nat) :
    (∀ j s os f info b, f ≤ (elabLive false n (fun i => D[i]?) j s os f info b).2) ∧
    (∀ j s x own os f info as,
      f ≤ (elabArmsLive false n (fun i => D[i]?) j s x own os f info as).2) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ _ => Nat.le_refl _,fun _ _ _ _ _ _ _ _ => Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨body,arms⟩ := ih
    constructor
    · intro j s os f info b
      cases b with
      | ret | jmp => exact Nat.le_refl _
      | tailCall =>
        rw [elabLive]
        dsimp only
        exact (show ∀ (c : Bool), f ≤ if c then f else f+1 from by intro c; split <;> omega) _
      | letVal =>
        rw [elabLive.eq_def]
        dsimp only
        have step (c : Bool) (a b : AnfExp) (g : Nat) (le : f ≤ g) :
            f ≤ (if c then (a,g+1) else (b,g)).2 := by split <;> simp <;> omega
        exact step _ _ _ _ (body ..)
      | dup | drop | dropReuse | reset => exact body ..
      | ifScalar | jp => exact Nat.le_trans (body ..) (body ..)
      | cases x as d =>
        cases d
        · exact arms ..
        · exact Nat.le_trans (arms ..) (body ..)
    · rintro j s x own os f info (_|⟨⟨t,sc,ys,b⟩,as⟩)
      · exact Nat.le_refl _
      rw [elabArmsLive]
      dsimp only
      split
      · split <;> exact Nat.le_trans (Nat.le_succ f) (Nat.le_trans (body ..) (arms ..))
      · exact Nat.le_trans (body ..) (arms ..)

theorem arity_find {j : Join}
    (hit : js.find? (fun j => j.id == i) = some j) :
    (js.map (fun a => (a.id,a.args.length))).lookup i = some j.args.length := by
  induction js with
  | nil => contradiction
  | cons a rest ih =>
    by_cases e : a.id = i
    · subst i
      simp [List.find?] at hit
      subst j
      simp [List.lookup]
    · simp [List.find?,beq_eq_false_iff_ne.mpr e] at hit
      simp [List.lookup,beq_eq_false_iff_ne.mpr e,beq_eq_false_iff_ne.mpr (Ne.symm e),ih hit]

theorem jump_step (tr : Tracks L J js) {cap : Vars}
    (hit : J.targets.find? (fun t => t.1 == i) = some (i,cap))
    (arity : L.lookup i = some as.length)
    (nd : os.Nodup) (pin : ∀ v ∈ cap, v ∈ os) (read : Accessible os bs as)
    (n f : Nat) (facts : VarBits) (D : Decls) :
    Accept D js [] bs os (.jmp i as) (bodyIn J D (n+1) facts os f (.jmp i as)).1 := by
  have eq : (bodyIn J D (n+1) facts os f (.jmp i as)).1 =
      terminal os (vars as ++ cap) (.jmp i as) := by
    have fl (xs : Vars) : xs.filter (fun _ => true) = xs := List.filter_eq_self.mpr (by simp)
    simp only [bodyIn,elabLive,hit,Option.map_some,Option.getD_some,Bool.false_and,
      Bool.not_false,fl,Bool.false_eq_true,↓reduceIte]
    rfl
  rw [eq]
  apply terminal_ok nd
  · intro v hv
    rcases List.mem_append.mp hv with use | use
    · exact read v ((Op.ctor 0 as).touch use)
    · exact .inl (pin v use)
  obtain ⟨j,hj,pj⟩ := tr.find _ _ hit
  intro zs perm ls k hk
  obtain ⟨ys,hy,t⟩ := transfer as perm bs [] ls
  cases k with
  | zero => contradiction
  | succ k =>
    simp only [checkAt,checkStep,checkJump,hj,Option.any_some,t,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨trivial,trivial⟩,Option.some.inj ((arity_find hj).symm.trans (tr.shape.symm ▸ arity)),hy.trans pj,trivial⟩

/-- The body of a single-entry join can spend its captures. A back edge
requires them on every transfer, including a jump from another join. -/
def bodyLabels (L : Labels) (i : Nat) (xs cap : Vars) (u : AnfExp) :=
  if cap.isEmpty || jumpsTo i u then (i,xs.length)::L else L

theorem join_step (tr : Tracks L J js) (unused : i ∉ J.targets.map Prod.fst)
    (distinct : xs.Nodup) (fresh : ∀ v ∈ xs, New js os bs v)
    (D : Decls) (n f : Nat) (facts : VarBits)
    (left : ∀ js', Tracks (bodyLabels L i xs (captures J os xs u) u) (inside J i (captures J os xs u) u) js' → ∀ more,
      Accept D js' [] bs (xs ++ captures J os xs u) u
        (bodyIn (inside J i (captures J os xs u) u) D n more (xs ++ captures J os xs u) f u).1)
    (right : ∀ js', Tracks ((i,xs.length)::L) (J.push i (captures J os xs u)) js' → ∀ g ≥ f,
      Accept D js' [] bs os b (bodyIn (J.push i (captures J os xs u)) D n facts os g b).1) :
    Accept D js [] bs os (.jp i xs u b) (bodyIn J D (n+1) facts os f (.jp i xs u b)).1 := by
  let cap := captures J os xs u
  have eq : ∃ more, let l := bodyIn (inside J i cap u) D n more (xs ++ cap) f u
                    (bodyIn J D (n+1) facts os f (.jp i xs u b)).1 =
                      .jp i xs l.1 (bodyIn (J.push i cap) D n facts os l.2 b).1 := ⟨_,rfl⟩
  obtain ⟨more,eq⟩ := eq
  rw [eq]
  intro zs perm ls k hk
  let j : Join := ⟨i,xs,capture zs js xs u,(capture zs js xs u).isEmpty || jumpsTo i u⟩
  have pc : cap.Perm j.cap := tr.captures_perm perm xs u
  have push : Tracks ((i,xs.length)::L) (J.push i cap) (j::js) := tr.push j pc
  have back : Tracks (bodyLabels L i xs cap u) (inside J i cap u) (if j.back then j::js else js) := by
    have same : cap.isEmpty = j.cap.isEmpty := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.isEmpty_iff,← List.length_eq_zero_iff,pc.length_eq]
    unfold inside bodyLabels
    rw [same]
    change Tracks (if j.back then (i,xs.length)::L else L) (if j.back then J.push i cap else J) _
    split <;> assumption
  cases k with
  | zero => simp [height] at hk
  | succ k =>
    rw [height,Nat.succ_le_succ_iff,Nat.max_le] at hk
    rw [checkAt,checkStep]
    simp only [Bool.and_eq_true,decide_eq_true_eq,Ctx.fresh]
    refine ⟨⟨⟨⟨trivial,trivial,by rwa [← tr.labels]⟩,distinct,?_⟩,?_⟩,?_⟩
    · intro v hv
      rw [perm.mem_iff]
      exact fresh v hv
    · exact left _ back more _ ((List.reverse_perm xs).append pc.symm) [] k hk.1
    · exact right _ push _ ((supply D n).1 ..) _ perm [] k hk.2

end Sinter.Perceus.Production
