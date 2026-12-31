/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipJoins

/-! Projection loans, retained fields and the two ways to discharge
a detached constructor shell. Each step permits suspended joins. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Sinter.Perceus.Production
open RcSound Plan
variable {D : Decls} {js : Joins} {J : JoinEnv} {os bs zs xs : Vars}
  {x y i n f : Nat} {b p r : AnfExp} {as : List AnfAtom} {rep : SlotRep}

def WithLoans (D : Decls) (js : Joins) (bs os ls : Vars) (p r : AnfExp) :=
  ∀ zs : Vars, zs.Perm os → ∀ k, height r ≤ k →
    checkAt D k js {owned := zs, borrowed := bs, loans := ls} p r = true

theorem return_loan (D : Decls) (js : Joins) (J : JoinEnv) (bs : Vars)
    (n f : Nat) (facts : VarBits) (hx : x ∈ xs) (absent : x ∉ os) :
    WithLoans D js bs os xs (.ret (.var x))
      (bodyIn J D (n+1) facts os f (.ret (.var x))).1 := by
  have fl : os.filter (fun _ => true) = os := List.filter_eq_self.mpr (by simp)
  have finish : Accept D js [] bs [x] (.ret (.var x)) (.ret (.var x)) := by
    intro ws hw
    rw [List.perm_singleton.mp hw]
    rintro ls (_|k) hk
    · contradiction
    · simp [checkAt,checkStep,Ctx.doneWith,Ctx.take,Ctx.sub,Ctx.empty]
  simp [bodyIn,elabLive,absent,fl]
  intro zs perm
  rintro (_|k) hk
  · simp [height] at hk
  rw [height,Nat.succ_le_succ_iff] at hk
  rw [checkAt,checkStep,Bool.and_eq_true]
  exact ⟨by simp [hx],drops os finish (x::zs)
    ((perm.cons x).trans (List.perm_append_comm (l₁ := [x]))) xs k hk⟩

/-- Materialize a whole list of loans before any drop can invalidate
the backing object. The push order does not affect the continuation. -/
theorem retain_fields {ls : Vars} (sub : ∀ v ∈ xs, v ∈ ls)
    (ok : WithLoans D js bs (xs ++ os) ls p r) :
    WithLoans D js bs os ls p (xs.foldr AnfExp.dup r) := by
  induction xs generalizing os with
  | nil => exact ok
  | cons v vs ih =>
    intro ws perm
    rintro (_|k) hk
    · simp [height] at hk
    rw [List.foldr_cons,height,Nat.succ_le_succ_iff] at hk
    rw [List.foldr_cons,checkAt,checkStep,Bool.and_eq_true]
    refine ⟨decide_eq_true (.inr (.inr (sub _ (by simp)))),?_⟩
    apply ih (os := v::os) (fun i hi => sub i (List.mem_cons_of_mem _ hi)) _ _ (perm.cons v) k hk
    exact fun us pu => ok us (pu.trans List.perm_middle)

def takeField (J : JoinEnv) (os : Vars) (x y : Nat) (b : AnfExp) :=
  os.contains y && liveWithJps J (.build b) x

def projectedOwners (J : JoinEnv) (os : Vars) (x y : Nat) (b : AnfExp) :=
  let kept := os.filter (keep J x b)
  if takeField J os x y b then x::kept else kept

theorem project_step (nd : os.Nodup) (new : New js os bs x) (read : y ∈ os ∨ y ∈ bs)
    (n f : Nat) (facts : VarBits)
    (next : ∀ more ls, (y ∉ os → x ∈ ls) → WithLoans D js bs (projectedOwners J os x y b) ls b
      (bodyIn J D n more (projectedOwners J os x y b) f b).1) :
    Accept D js [] bs os (.letVal x (.projField y i) b rep)
      (bodyIn J D (n+1) facts os f (.letVal x (.projField y i) b rep)).1 := by
  let kept := os.filter (keep J x b)
  let dead := os.filter (not ∘ keep J x b)
  let late := dead.filter (fun v => v == y)
  let early := dead.filter (fun v => !(v == y))
  let own := projectedOwners J os x y b
  have out : ∃ more, let cont := prependDrops late (bodyIn J D n more own f b).1
                    (bodyIn J D (n+1) facts os f (.letVal x (.projField y i) b rep)).1 =
                    prependDrops early (.letVal x (.projField y i)
                      (if takeField J os x y b then .dup x cont else cont) rep) := by
    have no (g l : AnfVar → Bool) : ((os.filter g).filter l).contains x = false := by simp [new.1]
    simp only [bodyIn,elabLive,LiveInfo.build,LiveInfo.first,List.head?_cons,
      Option.getD_some,List.partition_eq_filter_filter,Bool.false_and,Bool.not_false,Bool.true_and,
      Bool.false_or,Bool.and_false,no,Bool.false_eq_true,Bool.and_true,Option.any_some,
      Option.isSome_some,List.contains_nil,↓reduceIte,rhsTouchesVar]
    refine ⟨facts.bind x false,?_⟩
    change prependDrops early (.letVal x (.projField y i)
      (if (takeField J os x y b && true) then .dup x (prependDrops late (bodyIn J D n (facts.bind x false)
        (if !((takeField J os x y b && true)) then kept else x::kept) f b).1)
      else prependDrops late (bodyIn J D n (facts.bind x false) (if !((takeField J os x y b && true)) then kept else x::kept) f b).1) rep) = _
    unfold own projectedOwners
    cases takeField J os x y b <;> rfl
  obtain ⟨more,eq⟩ := out
  rw [eq]
  have splitOwners : os.Perm (early ++ (late ++ kept)) := by
    apply List.perm_iff_count.mpr
    intro v
    rw [List.count_append,List.count_append,singleCount nd,
      singleCount (show early.Nodup from (nd.filter _).filter _),
      singleCount (show late.Nodup from (nd.filter _).filter _),singleCount (show kept.Nodup from nd.filter _)]
    cases h : keep J x b v <;> by_cases a : v ∈ os <;> by_cases e : v = y <;>
      simp [kept,early,late,dead,h,a,e] at h a ⊢ <;> simp_all
  intro zs hz
  apply drops early _ _ (hz.trans splitOwners)
  intro ws hw ls k hk
  have hx : x ∉ ws := by rw [hw.mem_iff]; simp [kept,late,dead,new.1]
  have hy : y ∈ ws ∨ y ∈ bs := by
    rw [hw.mem_iff]
    cases h : keep J x b y <;> simpa [late,dead,kept,h] using read
  cases k with
  | zero => simp [height] at hk
  | succ k =>
    rw [height,Nat.succ_le_succ_iff] at hk
    rw [checkAt,checkStep,Bool.and_eq_true,checkLet,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨rfl,rfl⟩,by simp [Ctx.fresh,hx,new.2.1,new.2.2],decide_eq_true hy,?_⟩
    by_cases ho : y ∈ os
    · have body : Accept D js [] bs own b (bodyIn J D n more own f b).1 :=
        fun vs perm ls => next more ls (fun h => (h ho).elim) vs perm
      have cont := drops late body
      by_cases h : takeField J os x y b = true
      · rw [ite_eq_left h] at hk ⊢
        cases k with
        | zero => simp [height] at hk
        | succ k =>
          rw [height,Nat.succ_le_succ_iff] at hk
          rw [checkAt,checkStep,Bool.and_eq_true]
          refine ⟨by simp,cont (x::ws) ?_ [x] k hk⟩
          rw [show own = x::kept from ite_eq_left h]
          exact (hw.cons x).trans List.perm_middle.symm
      · rw [ite_eq_right h] at hk ⊢
        exact cont ws (by rw [show own = kept from ite_eq_right h]; exact hw) [x] k hk
    · have miss : late = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro v hv
        simp [late,dead] at hv
        exact ho (hv.2.1 ▸ hv.1)
      have h : takeField J os x y b = false := by simp [takeField,ho]
      simp only [miss,h,Bool.false_eq_true,↓reduceIte,List.nil_append] at hk hw ⊢
      exact next more [x] (by simp) ws (by simp [projectedOwners,h]; exact hw) k hk

/-- A matching constructor consumes exactly one reset ticket. The field
list may repeat names and may retain any subset in the continuation. -/
theorem rebuild_step {w t : Nat} {tag : UInt16} (nd : os.Nodup) (new : New js os bs x)
    (read : Accessible os bs as) (fit : sameSlabClass w as.length = true)
    (n f : Nat) (facts : VarBits)
    (next : ∀ more, Accept D js [] bs (x :: os.filter (keep J x b)) b
      (bodyIn J D n more (x :: os.filter (keep J x b)) f b).1) :
    Accept D js [(t,w)] bs os (.letVal x (.ctorBox tag as) b rep)
      (bodyIn J D (n+1) facts os f (.letVal x (.reuseCtor t tag as) b rep)).1 := by
  let rhs := AnfRhs.reuseCtor t tag as
  let late := after os (vars as) (keep J x b) (fun i => rhsTouchesVar i rhs)
  let kept := os.filter (keep J x b)
  have out : ∃ more, (bodyIn J D (n+1) facts os f (.letVal x (.reuseCtor t tag as) b rep)).1 =
      emitLet J os x rhs as b rep (bodyIn J D n more (x::kept) f b).1 := by
    have no (g l : AnfVar → Bool) : ((os.filter g).filter l).contains x = false := by simp [new.1]
    have fl (xs : Vars) : xs.filter (fun _ => true) = xs := List.filter_eq_self.mpr (by simp)
    simp only [bodyIn,elabLive,LiveInfo.build,LiveInfo.first,List.head?_cons,
      Option.getD_some,List.partition_eq_filter_filter,Bool.false_and,Bool.not_false,Bool.true_and,
      Bool.false_or,Bool.and_false,no,fl,Bool.false_eq_true,Bool.and_true,Option.any_none,List.contains_nil,↓reduceIte]
    exact ⟨_,rfl⟩
  obtain ⟨more,eq⟩ := out
  rw [eq]
  have pay (v) (h : v ∈ vars as) := read v ((Op.ctor tag as).touch h)
  apply arrange _ _ _ nd pay
  intro zs perm ls k hk
  have hx : x ∉ zs := by
    rw [perm.mem_iff,List.mem_append,not_or]
    exact ⟨fun h => (pay x h).elim new.1 new.2.1,by simp [after,new.1]⟩
  obtain ⟨ys,hy,take⟩ := transfer as perm bs
  cases k with
  | zero => simp [height] at hk
  | succ k =>
    rw [height,Nat.succ_le_succ_iff] at hk
    have fits : reuseFits w as.length = true := by simp [reuseFits,fit]
    unfold rhs
    rw [checkAt,checkStep,Bool.and_eq_true,checkLet,Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨rfl,rfl⟩,by simp [Ctx.fresh,hx,new.2.1,new.2.2],?_⟩
    simp only [checkRhs,Ctx.clear,Ctx.release,RcEnv.removeFirst,beq_self_eq_true,
      Option.map_some,Option.bind_some,fits,↓reduceIte,take,Option.any_some]
    exact drops late (next more) (x::ys)
      ((hy.cons x).trans (List.perm_middle (l₁ := late) (l₂ := kept)).symm) [] k hk
    all_goals simp

theorem cancel_step (t w : Nat) (ok : Accept D js [] bs os p r) :
    Accept D js [(t,w)] bs os p (.dropReuse t r) := by
  intro zs perm ls k hk
  cases k with
  | zero => simp [height] at hk
  | succ k =>
    rw [height,Nat.succ_le_succ_iff] at hk
    simp only [checkAt,checkStep,Ctx.clear,Ctx.release,RcEnv.removeFirst,beq_self_eq_true,
      Option.map_some,Option.any_some,↓reduceIte]
    exact ok zs perm [] k hk

def others (os : Vars) (x : Nat) := os.filter fun v => v != x
def baseOwners (os : Vars) (x : Nat) :=
  if os.contains x then x :: others os x else others os x
def resetHere (J : JoinEnv) (os : Vars) (x : Nat) (sc : Bool) (xs : Vars) (b : AnfExp) :=
  os.contains x && !sc && !xs.isEmpty && !liveWithJps J (.build b) x

def retained (os : Vars) (x : Nat) (sc : Bool) (xs : Vars) (b : AnfExp) :=
  if os.contains x && !sc then xs.filter (LiveInfo.build b).free.contains else []

theorem base_perm (nd : os.Nodup) (x : Nat) : os.Perm (baseOwners os x) := by
  unfold baseOwners others
  rw [← nd.erase_eq_filter]
  by_cases h : x ∈ os
  · simpa [h] using List.perm_cons_erase h
  · simp [h,List.erase_of_not_mem h]

theorem reset_ok {t k : Nat} {ls : Vars} (nd : os.Nodup) (hx : x ∈ os)
    (perm : zs.Perm os) (fr : Ctx.fresh {owned := zs,borrowed := bs,loans := ls} js xs = true)
    (ok : Accept D js [(t,xs.length)] bs (xs ++ others os x) p r)
    (hk : height r ≤ k) :
    checkArm (checkAt D k) js {owned := zs,borrowed := bs,loans := ls} x false xs p
      (.reset t x xs.length xs r) = true := by
  have has := perm.mem_iff.mpr hx
  simp only [checkArm,fr,resetSource,ite_true,Option.any_some,Bool.true_and,
    Bool.and_true,decide_eq_true_eq,Bool.and_eq_true]
  refine ⟨by simp [has],?_⟩
  exact ok _ ((List.reverse_perm xs).append (by
    unfold others
    rw [← nd.erase_eq_filter]
    exact perm.erase _)) [] k hk

theorem loan_ok {k : Nat} {ls : Vars} {sc : Bool}
    (fr : Ctx.fresh {owned := zs,borrowed := bs,loans := ls} js xs = true)
    (ok : checkAt D k js {owned := zs,borrowed := bs,loans := xs.reverse} p r = true) :
    checkArm (checkAt D k) js {owned := zs,borrowed := bs,loans := ls} x sc xs p r = true := by
  simp only [checkArm,fr,Bool.true_and]
  cases r <;> first | exact ok | cases k <;> contradiction

end Sinter.Perceus.Production
