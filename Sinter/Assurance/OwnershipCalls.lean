/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipModule

/-! Ownership transfer at an arbitrary call site. The same name may be
passed to any number of owned and borrowed formals in any order. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Sinter.Perceus.Production
open RcSound Plan

variable {D : Decls} {js : Joins} {J : JoinEnv} {ts : List (Nat × Nat)}
  {os bs zs : Vars} {p r b : AnfExp} {x i : Nat} {as : List AnfAtom} {d : AnfFunDecl}

/-- The two lists computed by the elaborator. The first counts transfers
with multiplicity, the second records the arguments which must survive. -/
def modes (ps : Params) (as : List AnfAtom) : Vars × Vars :=
  (ps.zip as).foldr (fun ((_, bm), a) (own, bor) =>
    match bm, a with
    | .owned, .var x => (x :: own, bor)
    | .borrowed, .var x => (own, x :: bor)
    | _, _ => (own, bor)) ([], [])

theorem modes_mem {ps : Params} (len : ps.length = as.length) (v : Nat) :
    as.any (atomTouchesVar v) = true ↔ v ∈ (modes ps as).1 ∨ v ∈ (modes ps as).2 := by
  induction ps generalizing as with
  | nil => cases as <;> simp_all [modes]
  | cons a ps ih =>
    cases as with
    | nil => contradiction
    | cons u as =>
      obtain ⟨x,m⟩ := a
      have next := ih (as := as) (by simpa using len)
      cases m <;> cases u <;> simp [atomTouchesVar,next,modes] <;> grind

theorem modes_transfer {ps : Params} (len : ps.length = as.length)
    (perm : zs.Perm ((modes ps as).1 ++ os))
    (borrow : ∀ v ∈ (modes ps as).2, v ∈ os ∨ v ∈ bs) (ts : List (Nat × Nat)) :
    ∃ ys : Vars, ys.Perm os ∧ Ctx.call {owned := zs, borrowed := bs,reuse := ts} ps as =
      some {owned := ys,borrowed := bs,reuse := ts} := by
  induction ps generalizing as zs with
  | nil =>
    cases as
    · exact ⟨zs,perm,rfl⟩
    · contradiction
  | cons a ps ih =>
    obtain ⟨x,m⟩ := a
    cases as with
    | nil => contradiction
    | cons u as =>
      have l : ps.length = as.length := by simpa using len
      cases m with
      | owned =>
        cases u with
        | scalar => exact ih l perm borrow
        | var v =>
          change zs.Perm (v :: ((modes ps as).1 ++ os)) at perm
          have hv := perm.mem_iff.mpr (List.mem_cons_self ..)
          obtain ⟨ys,hy,t⟩ := ih l ((List.perm_cons_erase hv).symm.trans perm).cons_inv borrow
          exact ⟨ys,hy,by simp [Ctx.call,Ctx.take,hv,Ctx.sub,t]⟩
      | borrowed =>
        cases u with
        | scalar =>
          obtain ⟨ys,hy,t⟩ := ih l perm borrow
          exact ⟨ys,hy,by rw [Ctx.call,t]; rfl⟩
        | var v =>
          change ∀ i ∈ v :: (modes ps as).2, _ at borrow
          obtain ⟨ys,hy,t⟩ := ih l perm (fun j hj => borrow j (List.mem_cons_of_mem _ hj))
          have hv := (borrow v (by simp)).imp_left hy.mem_iff.mpr
          exact ⟨ys,hy,by simp [Ctx.call,t,Ctx.peek,hv]⟩

def Accessible (os bs : Vars) (as : List AnfAtom) :=
  ∀ i, as.any (atomTouchesVar i) = true → i ∈ os ∨ i ∈ bs

def New (js : Joins) (os bs : Vars) (x : Nat) :=
  x ∉ os ∧ x ∉ bs ∧ x ∉ reserved js

/-- Terminal transfers duplicate before dropping unused owners. This
also accounts for the live captures on a jump. -/
def terminal (os need : Vars) (r : AnfExp) :=
  (dedupVars need).foldl (fun e x =>
    prependDups x (countVarOcc x need - if os.contains x then 1 else 0) e)
    (prependDrops (os.filter fun x => !need.contains x) r)

theorem terminal_ok {need : Vars} (nd : os.Nodup)
    (read : ∀ x ∈ need, x ∈ os ∨ x ∈ bs) (ok : Accept D js [] bs need p r) :
    Accept D js [] bs os p (terminal os need r) := by
  intro zs perm
  obtain ⟨uniq,mem⟩ := dedupVars_spec need
  apply credits _ _ uniq
  · intro x hx
    exact (read x ((mem x).mp hx)).imp_left perm.mem_iff.mpr
  intro ys cnt
  apply drops _ ok
  apply List.perm_iff_count.mpr
  intro x
  rw [cnt,List.perm_iff_count.mp perm,List.count_append,singleCount nd,singleCount (nd.filter _)]
  simp only [mem,countVarOcc_eq,List.mem_filter,Bool.not_eq_true',List.contains_iff_mem]
  by_cases m : x ∈ need
  · have := List.count_pos_iff.mpr m
    by_cases h : x ∈ os <;> simp [h,m] <;> omega
  · simp [m,List.count_eq_zero.mpr m]

private def demote (d : AnfFunDecl) (i : Nat) (as : List AnfAtom) (hold : Vars) (f : Nat) :=
  if hold.isEmpty then AnfExp.tailCall i as else
    .letVal f (.directCall i as) (prependDrops hold (.ret (.var f))) d.signature.result

theorem tail_step (hit : D[i]? = some d) (len : d.params.length = as.length)
    (nd : os.Nodup) (read : Accessible os bs as) {f : Nat} (new : New js os bs f)
    (facts : VarBits) (n : Nat) (J : JoinEnv) :
    Accept D js [] bs os (.tailCall i as) (bodyIn J D (n+1) facts os f (.tailCall i as)).1 := by
  let own := (modes d.params as).1
  let bor := (modes d.params as).2
  let hold := dedupVars (os.filter bor.contains)
  have mem (v) : v ∈ hold ↔ v ∈ os ∧ v ∈ bor := by
    simp [hold,(dedupVars_spec _).2]
  have extra : (if hold.isEmpty then os.filter fun v => own.contains v && bor.contains v
      else hold) = hold := by
    split
    · rename_i h
      have nil := List.isEmpty_iff.mp h
      rw [nil]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      simp only [List.mem_filter,Bool.and_eq_true,List.contains_iff_mem] at hv
      have := (mem v).mpr ⟨hv.1,hv.2.2⟩
      simp [nil] at this
    · rfl
  have eq : (bodyIn J D (n+1) facts os f (.tailCall i as)).1 =
      terminal os (own ++ hold) (demote d i as hold f) := by
    have fl (xs : Vars) : xs.filter (fun _ => true) = xs := List.filter_eq_self.mpr (by simp)
    have drop : os.filter (fun v => !own.contains v && !bor.contains v) =
        os.filter (fun v => !(own ++ hold).contains v) := by
      apply List.filter_congr
      intro v hv
      apply Bool.eq_iff_iff.mpr
      simp [mem,hv]
    simp only [bodyIn,elabLive,hit,Option.map_some,Option.getD_some,Bool.false_and,Bool.not_false,fl,Bool.false_eq_true,↓reduceIte]
    unfold terminal demote
    rw [← drop]
    let add := if hold.isEmpty then os.filter fun v => own.contains v && bor.contains v else hold
    change (dedupVars (own ++ add)).foldl (fun e x =>
      prependDups x (countVarOcc x (own ++ add) - if os.contains x then 1 else 0) e)
      (prependDrops (os.filter fun v => !own.contains v && !bor.contains v)
        (demote d i as hold f)) = _
    rw [show add = hold from extra]
    rfl
  rw [eq]
  have needs (v : Nat) (hv : v ∈ own ++ hold) : v ∈ os ∨ v ∈ bs := by
    rcases List.mem_append.mp hv with h | h
    · exact read v ((modes_mem len v).mpr (.inl h))
    · exact .inl ((mem v).mp h).1
  apply terminal_ok nd needs
  intro zs perm loans k hk
  have borrows (v) (hv : v ∈ bor) : v ∈ hold ∨ v ∈ bs :=
    (read v ((modes_mem len v).mpr (.inr hv))).imp_left fun g => (mem v).mpr ⟨g,hv⟩
  obtain ⟨ys,hy,call⟩ := modes_transfer len perm borrows []
  have finish : Accept D js [] bs [f] (.ret (.var f)) (.ret (.var f)) := by
    intro ws hw
    rw [List.perm_singleton.mp hw]
    rintro ls (_|k) hk
    · contradiction
    · simp [checkAt,checkStep,Ctx.doneWith,Ctx.take,Ctx.sub,Ctx.empty]
  have hx : f ∉ zs := fun h => (needs f (perm.mem_iff.mp h)).elim new.1 new.2.1
  unfold demote at hk ⊢
  split
  · rename_i h
    rw [ite_eq_left h] at hk
    have nil : ys = [] := by rw [List.isEmpty_iff.mp h] at hy; exact hy.eq_nil
    cases k with
    | zero => contradiction
    | succ k => simp [checkAt,checkStep,Ctx.clear,Ctx.callTo,hit,call,Ctx.empty,nil]
  · rename_i h
    rw [ite_eq_right h] at hk
    cases k with
    | zero => simp [height] at hk
    | succ k =>
      rw [height,Nat.succ_le_succ_iff] at hk
      rw [checkAt,checkStep,Bool.and_eq_true,checkLet,Bool.and_eq_true]
      refine ⟨decide_eq_true rfl,by simp [Ctx.fresh,hx,new.2.1,new.2.2],?_⟩
      simp only [checkRhs,Ctx.clear,Ctx.callTo,hit,Option.bind_some,call,Option.any_some]
      exact drops hold finish _ ((hy.cons f).trans (List.perm_append_comm (l₁ := [f]))) [] k hk
      all_goals simp


/-- The temporary owner of a borrowed actual is released after the call,
even when the very same name also occurs in the transfer list. -/
theorem direct_step {source : AnfExp} {rep : SlotRep} (hit : D[i]? = some d) (len : d.params.length = as.length)
    (ordinary : d.signature.returns = none) (nd : os.Nodup) (new : New js os bs x)
    (read : Accessible os bs as) (n f : Nat) (facts : VarBits)
    (next : ∀ more, Accept D js ts bs (x :: os.filter (keep J x b)) source
      (bodyIn J D n more (x :: os.filter (keep J x b)) f b).1) :
    Accept D js ts bs os (.letVal x (.directCall i as) source rep)
      (bodyIn J D (n+1) facts os f (.letVal x (.directCall i as) b rep)).1 := by
  let own := (modes d.params as).1
  let bor := (modes d.params as).2
  let kept := os.filter (keep J x b)
  let dead := os.filter (not ∘ keep J x b)
  let late := dead.filter (fun v => bor.contains v || (!own.contains v && as.any (atomTouchesVar v)))
  let early := dead.filter (fun v => !own.contains v && !bor.contains v && !as.any (atomTouchesVar v))
  have out : ∃ more, (bodyIn J D (n+1) facts os f (.letVal x (.directCall i as) b rep)).1 =
      prependDrops early (Plan.duplicate os own kept late (.letVal x (.directCall i as)
        (prependDrops late (bodyIn J D n more (x :: kept) f b).1) rep)) := by
    have no (g l : AnfVar → Bool) : ((os.filter g).filter l).contains x = false := by simp [new.1]
    have fl (xs : Vars) : xs.filter (fun _ => true) = xs := List.filter_eq_self.mpr (by simp)
    simp only [bodyIn,elabLive,hit,ordinary,LiveInfo.build,LiveInfo.first,List.head?_cons,
      Option.getD_some,List.partition_eq_filter_filter,Bool.false_and,Bool.not_false,Bool.true_and,
      Bool.false_or,Bool.and_false,no,fl,Bool.false_eq_true,Bool.and_true,Option.any_some,
      Option.isSome_none,Option.any_none,↓reduceIte]
    exact ⟨_,rfl⟩
  obtain ⟨more,out⟩ := out
  rw [out]
  have nk : kept.Nodup := nd.filter _
  have na : late.Nodup := (nd.filter _).filter _
  have sub (v) : v ∈ kept ∨ v ∈ late → v ∈ os := by simp [kept,late,dead]; grind
  have dis (v) : v ∈ kept → v ∉ late := by simp [kept,late,dead]; grind
  have pay (v) (hv : v ∈ own) := read v ((modes_mem len v).mpr (.inl hv))
  have splitOwners : os.Perm (early ++ available os own kept late) := by
    apply List.perm_iff_count.mpr
    intro v
    rw [List.count_append,singleCount nd,singleCount (show early.Nodup from (nd.filter _).filter _),
      available,singleCount (nd.filter _)]
    have use : as.any (atomTouchesVar v) = true ↔ v ∈ own ∨ v ∈ bor := modes_mem len v
    by_cases hm : v ∈ os <;> by_cases h : v ∈ own <;> by_cases a : v ∈ bor <;>
      cases l : keep J x b v <;> cases t : as.any (atomTouchesVar v) <;>
      simp [early,late,dead,kept,h,a,l,t,hm] at use ⊢
    all_goals simpa using t
  intro zs perm
  apply drops early _ zs (perm.trans splitOwners)
  apply dups nd nk na pay sub dis
  intro ws hw ls k hk
  have borrows (v) (hv : v ∈ bor) : v ∈ late ++ kept ∨ v ∈ bs := by
    apply (read v ((modes_mem len v).mpr (.inr hv))).imp_left
    intro ho
    cases h : keep J x b v <;> simp [late,dead,kept,h,hv,ho]
  obtain ⟨ys,hy,call⟩ := modes_transfer len hw borrows ts
  have hx : x ∉ ws := by
    rw [hw.mem_iff,List.mem_append,not_or,List.mem_append]
    exact ⟨fun h => (pay x h).elim new.1 new.2.1,fun h => new.1 (sub x h.symm)⟩
  cases k with
  | zero => simp [height] at hk
  | succ k =>
    rw [height,Nat.succ_le_succ_iff] at hk
    rw [checkAt,checkStep,Bool.and_eq_true,checkLet,Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨rfl,rfl⟩,by simp [Ctx.fresh,hx,new.2.1,new.2.2],?_⟩
    simp only [checkRhs,Ctx.clear,Ctx.callTo,hit,Option.bind_some,call,Option.any_some]
    exact drops late (next more) (x::ys)
      ((hy.cons x).trans (List.perm_middle (l₁ := late) (l₂ := kept)).symm) [] k hk
    all_goals simp

end Sinter.Perceus.Production
