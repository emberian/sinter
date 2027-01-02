/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipPlan
import Sinter.Perceus.AlphaHygiene

/-! Source-directed ownership insertion. There is no bound on the
number of uses, captures or bindings. The continuation can retain any
subset of the old owners, independently of the operands. -/
set_option autoImplicit false
namespace Sinter.Perceus.Production
open RcSound Plan

inductive Op : AnfRhs → List AnfAtom → Prop where
  | move (a) : Op (.atom a) [a]
  | prim (op a b) : Op (.prim op a b) []
  | ctor (t as) : Op (.ctorBox t as) as
  | array (as) : Op (.mkArray as) as
  | pap (i n as) : Op (.mkPap i n as) as
  | data (l ts n as) : Op (.papData l ts n as) as
  | apply (f as) : Op (.applyN f as) (f::as)
  | dispatch (ts f as) : Op (.dispatch ts f as) (f::as)
  | numeric (op as) : Op (.runtimeCall (.numeric op) as) as
  | nat (n) : Op (.runtimeCall (.natLiteral n) []) []
  | bytes (bs) : Op (.runtimeCall (.literal bs) []) []
  | length (x) : Op (.arrayLen x) []
  | reserve (cap) : Op (.arrayReserve cap) []
  | flat (k op args) (width : 1 ≤ k ∧ k ≤ 8) : Op (.runtimeCall (.flat k op) args) (op.ownedArgs args)

theorem Op.flatReserve (k cap) (width : 1 ≤ k ∧ k ≤ 8) :
    Op (.runtimeCall (.flat k .reserve) [cap]) [] := .flat _ _ _ width

variable {D : Decls} {bs os : Vars} {r : AnfRhs} {as : List AnfAtom} {x : AnfVar}
  {p b : AnfExp} {rep : SlotRep}

theorem Op.touch (op : Op r as) {i : AnfVar} (h : i ∈ vars as) : rhsTouchesVar i r = true := by
  obtain ⟨a,ha,e⟩ := List.mem_filterMap.mp h
  cases a with
  | scalar => contradiction
  | var j =>
    cases e
    have hit (xs : List AnfAtom) (g : AnfAtom.var i ∈ xs) : xs.any (atomTouchesVar i) = true :=
      List.any_eq_true.mpr ⟨_,g,by simp [atomTouchesVar]⟩
    have t := hit as ha
    cases op <;> simp [rhsTouchesVar] at t ⊢ <;>
      first | exact t | exact List.any_eq_true.mp (hit _ (List.mem_of_mem_take ha))

theorem peek {a : AnfAtom} {ls : Vars} {ts : List (Nat × Nat)}
    (h : ∀ i, atomTouchesVar i a = true → i ∈ os ∨ i ∈ bs) :
    Ctx.peek {owned := os,borrowed := bs,loans := ls,reuse := ts} a = true := by
  cases a with
  | scalar => rfl
  | var i => exact decide_eq_true (h i (by simp [atomTouchesVar]))

theorem Op.check {ts : List (Nat × Nat)} (op : Op r as) {zs : Vars}
    (perm : zs.Perm (vars as ++ os))
    (read : ∀ i, rhsTouchesVar i r = true → i ∈ zs ∨ i ∈ bs) :
    ∃ ys : Vars, ys.Perm os ∧ checkRhs D {owned := zs, borrowed := bs,reuse := ts} r =
      some {owned := ys, borrowed := bs,reuse := ts} := by
  obtain ⟨ys,hy,t⟩ := transfer as perm bs ts
  refine ⟨ys,hy,?_⟩
  cases op with
  | move a =>
    simp only [Ctx.takeAll] at t
    cases u : Ctx.take {owned := zs,borrowed := bs,reuse := ts} a <;> rw [u] at t <;>
      first | contradiction | exact u.trans t
  | prim op a b =>
    have pa := peek (ls := []) (ts := ts) (a := a) (os := zs) (bs := bs) (fun i hi => read i (by simp [rhsTouchesVar,hi]))
    have pb := peek (ls := []) (ts := ts) (a := b) (os := zs) (bs := bs) (fun i hi => read i (by simp [rhsTouchesVar,hi]))
    rw [checkRhs,pa,pb]
    exact t
  | length x =>
    have pa := peek (ls := []) (ts := ts) (a := .var x) (os := zs) (bs := bs) read
    rw [checkRhs,pa]
    exact t
  | reserve a =>
    have pa := peek (ls := []) (ts := ts) (a := a) (os := zs) (bs := bs) read
    rw [checkRhs,pa]
    exact t
  | flat k op args width =>
    have pa : args.all (Ctx.peek {owned := zs,borrowed := bs,reuse := ts}) = true := by
      apply List.all_eq_true.mpr
      intro a ha
      exact peek (fun i hi => read i (List.any_eq_true.mpr ⟨a,ha,hi⟩))
    rw [checkRhs,ite_eq_left ⟨width,pa⟩]
    exact t
  | _ => exact t

def keep (J : JoinEnv) (x : AnfVar) (b : AnfExp) (v : AnfVar) :=
  liveWithJps J (.build b) v && v != x

def emitLet (J : JoinEnv) (os : Vars) (x : AnfVar) (r : AnfRhs) (as : List AnfAtom)
    (b : AnfExp) (rep : SlotRep) (out : AnfExp) :=
  let live := keep J x b
  let touch := fun i => rhsTouchesVar i r
  let late := after os (vars as) live touch
  prependDrops (before os (vars as) live touch)
    (Plan.duplicate os (vars as) (os.filter live) late
      (.letVal x r (prependDrops late out) rep))

def bodyIn (J : JoinEnv) (ds : Decls) (n : Nat) (facts : VarBits) (os : Vars) (f : Nat) (b : AnfExp) :=
  elabLive false n (fun i => ds[i]?) J facts os f (.build b) b

set_option maxHeartbeats 1200000 in
theorem emitted (J : JoinEnv) (op : Op r as) (fresh : x ∉ os) (D : Decls) (n f : Nat)
    (facts : VarBits) (b : AnfExp) (rep : SlotRep) :
    ∃ more : VarBits,
    (bodyIn J D (n+1) facts os f (.letVal x r b rep)).1 =
      emitLet J os x r as b rep (bodyIn J D n more (x::os.filter (keep J x b)) f b).1 := by
  have no (g l : AnfVar → Bool) : ((os.filter g).filter l).contains x = false := by
    simp [fresh]
  have fl (xs : Vars) : xs.filter (fun _ => true) = xs := List.filter_eq_self.mpr (by simp)
  cases op
  case' move a => cases a
  all_goals
    simp only [bodyIn,elabLive,LiveInfo.build,LiveInfo.first,
      List.head?_cons,Option.getD_some,List.partition_eq_filter_filter,Bool.false_and,
      Bool.not_false,Bool.true_and,Bool.false_or,Bool.and_false,List.contains_nil,no,fl,Bool.false_eq_true,
      Bool.and_true,Option.isSome_none,Option.any_none,↓reduceIte]
    exact ⟨_,rfl⟩

theorem letCore {source : AnfExp} {J : JoinEnv} {js : Joins} {ts : List (Nat × Nat)} (op : Op r as)
    (fresh : x ∉ os ∧ x ∉ bs) (free : x ∉ reserved js) (disjoint : x ∉ vars as)
    (read : ∀ i, rhsTouchesVar i r = true → i ∈ os ∨ i ∈ bs ∨ i ∈ vars as)
    (next : Accept D js ts bs (x :: os.filter (keep J x b)) source p) :
    let late := after os (vars as) (keep J x b) (fun i => rhsTouchesVar i r)
    Accept D js ts bs (vars as ++ (late ++ os.filter (keep J x b))) (.letVal x r source rep)
      (.letVal x r (prependDrops late p) rep) := by
  intro late
  let kept := os.filter (keep J x b)
  intro zs perm loans k hk
  have hx : x ∉ zs := by
    rw [perm.mem_iff]
    simp only [List.mem_append,not_or]
    refine ⟨disjoint,?_⟩
    simp [late,after,fresh.1]
  have all (i : Nat) (hi : rhsTouchesVar i r = true) : i ∈ zs ∨ i ∈ bs := by
    rw [perm.mem_iff]
    rcases read i hi with ho | hb | hm
    · left
      by_cases h : i ∈ vars as <;> by_cases l : keep J x b i = true <;>
        simp [late,after,h,l,hi,ho]
    · exact .inr hb
    · exact .inl (List.mem_append_left _ hm)
  obtain ⟨ys,hy,t⟩ := op.check (D := D) (ts := ts) perm all
  cases k with
  | zero => simp [height] at hk
  | succ k =>
    rw [height,Nat.succ_le_succ_iff] at hk
    rw [checkAt,checkStep,Bool.and_eq_true,decide_eq_true_eq]
    have cr : eraseRhs r = r := by cases op <;> rfl
    refine ⟨⟨rfl,cr.symm⟩,?_⟩
    rw [checkLet,Bool.and_eq_true]
    refine ⟨by simp [Ctx.fresh,free,hx,fresh.2],?_⟩
    have cont := drops late next (x::ys)
      ((hy.cons x).trans (List.perm_middle (l₁ := late) (l₂ := kept)).symm) [] k hk
    change checkRhs D (Ctx.clear {owned := zs,borrowed := bs,loans,reuse := ts}) r = _ at t
    all_goals cases op <;> first | contradiction | (simp only [t,Option.any_some]; exact cont) | simp

theorem letStep {source : AnfExp} {J : JoinEnv} {js : Joins} {ts : List (Nat × Nat)} (op : Op r as) (nd : os.Nodup)
    (fresh : x ∉ os ∧ x ∉ bs) (free : x ∉ reserved js)
    (read : ∀ i, rhsTouchesVar i r = true → i ∈ os ∨ i ∈ bs)
    (next : Accept D js ts bs (x :: os.filter (keep J x b)) source p) :
    Accept D js ts bs os (.letVal x r source rep) (emitLet J os x r as b rep p) := by
  apply arrange _ _ _ nd (fun i hi => read i (op.touch hi))
  exact letCore op fresh free (fun h => (read _ (op.touch h)).elim fresh.1 fresh.2)
    (fun i hi => (read i hi).imp_right Or.inl) next

/-- A field that is immediately consumed gets its own credit before the
binding. More than one occurrence needs more than one credit. -/
theorem loanStep {J : JoinEnv} {js : Joins} {ls : Vars} (op : Op r as) (nd : os.Nodup)
    (fresh : x ∉ os ∧ x ∉ bs) (free : x ∉ reserved js) (disjoint : x ∉ vars as)
    (read : ∀ i, rhsTouchesVar i r = true → i ∈ os ∨ i ∈ bs ∨ (i ∈ vars as ∧ i ∈ ls))
    (soon : before os (vars as) (keep J x b) (fun i => rhsTouchesVar i r) = [])
    (next : Accept D js [] bs (x :: os.filter (keep J x b)) b p) :
    ∀ zs : Vars, zs.Perm os → AtFor ls D js [] bs zs (.letVal x r b rep)
      (emitLet J os x r as b rep p) := by
  apply arrangeLoan _ _ _ nd _ (.inl soon)
  · exact letCore op fresh free disjoint
      (fun i hi => (read i hi).imp_right (fun t => t.imp_right And.left)) next
  · exact fun i hi => (read i (op.touch hi)).imp_right (fun t => t.imp_right And.right)

private theorem atom_live {s : VarBits} (a : AnfAtom) (ok : s.Valid) :
    (LiveInfo.atom s a).Valid ∧ ∀ i, (LiveInfo.atom s a).contains i =
      (atomTouchesVar i a || s.contains i) := by
  cases a with
  | scalar => exact ⟨ok,fun _ => rfl⟩
  | var x =>
    obtain ⟨v,h⟩ := VarBits.bind_valid ok x true
    refine ⟨v,fun i => ?_⟩
    rw [LiveInfo.atom,VarBits.insert,h,atomTouchesVar]
    by_cases e : i = x <;> simp [e,Ne.symm]

private theorem atoms_live {s : VarBits} (as : List AnfAtom) (ok : s.Valid) :
    (as.foldl LiveInfo.atom s).Valid ∧ ∀ i, (as.foldl LiveInfo.atom s).contains i =
      (as.any (atomTouchesVar i) || s.contains i) := by
  induction as generalizing s with
  | nil => exact ⟨ok,fun _ => rfl⟩
  | cons a as ih =>
    obtain ⟨v,h⟩ := atom_live a ok
    obtain ⟨u,t⟩ := ih v
    exact ⟨u,fun i => by rw [List.foldl_cons,t,h,List.any_cons]; simp [Bool.or_assoc,Bool.or_left_comm]⟩

theorem Op.live {s : VarBits} (op : Op r as) (ok : s.Valid) :
    (LiveInfo.rhsVars s r).Valid ∧ ∀ i, (LiveInfo.rhsVars s r).contains i =
      (rhsTouchesVar i r || s.contains i) := by
  cases op with
  | move a => exact atom_live a ok
  | prim op a b =>
    obtain ⟨v,h⟩ := atom_live a ok
    obtain ⟨u,t⟩ := atom_live b v
    refine ⟨u,fun i => ?_⟩
    rw [LiveInfo.rhsVars,t,h,rhsTouchesVar]
    simp [Bool.or_assoc,Bool.or_left_comm]
  | ctor | array | pap | data | numeric => exact atoms_live as ok
  | apply f xs | dispatch _ f xs => exact atoms_live (f::xs) ok
  | nat | bytes => exact ⟨ok,fun _ => rfl⟩
  | length x => exact atom_live (.var x) ok
  | reserve cap => exact atom_live cap ok
  | flat _ _ args _ => exact atoms_live args ok

theorem retStep {J : JoinEnv} {js : Joins} {a : AnfAtom} (nd : os.Nodup)
    (read : ∀ i, atomTouchesVar i a = true → i ∈ os ∨ i ∈ bs)
    (D : Decls) (n f : Nat) (facts : VarBits) :
    Accept D js [] bs os (.ret a) (bodyIn J D (n+1) facts os f (.ret a)).1 := by
  have fl : os.filter (fun _ => true) = os := List.filter_eq_self.mpr (by simp)
  cases a with
  | scalar w =>
    have endRet : Accept D js [] bs [] (.ret (.scalar w)) (.ret (.scalar w)) := by
      intro zs perm
      rw [perm.eq_nil]
      rintro loans (_|k) hk
      · contradiction
      · simp [checkAt,checkStep,Ctx.doneWith,Ctx.take,Ctx.empty]
    simp [bodyIn,elabLive,fl]
    exact fun zs perm => drops os endRet zs (by simpa)
  | var x =>
    have endRet : Accept D js [] bs [x] (.ret (.var x)) (.ret (.var x)) := by
      intro zs perm
      rw [List.perm_singleton.mp perm]
      rintro loans (_|k) hk
      · contradiction
      · simp [checkAt,checkStep,Ctx.doneWith,Ctx.take,Ctx.sub,Ctx.empty]
    by_cases h : x ∈ os
    · simp [bodyIn,elabLive,h,show (fun y => ![x].contains y) = (fun y => y != x) by
        funext y; apply Bool.eq_iff_iff.mpr; simp]
      rw [show (fun v => !decide (v = x)) = (fun v => v != x) by funext v; apply Bool.eq_iff_iff.mpr; simp,
        ← nd.erase_eq_filter]
      intro zs perm
      exact drops (os.erase x) endRet zs ((perm.trans (List.perm_cons_erase h)).trans
        (List.perm_append_comm (l₁ := [x])))
    · have hb := (read x (by simp [atomTouchesVar])).resolve_left h
      simp [bodyIn,elabLive,h,fl]
      intro zs perm
      rintro loans (_|k) hk
      · simp [height] at hk
      rw [height,Nat.succ_le_succ_iff] at hk
      rw [checkAt,checkStep,Bool.and_eq_true]
      exact ⟨by simp [hb],drops os endRet (x::zs)
        ((perm.cons x).trans (List.perm_append_comm (l₁ := [x]))) loans k hk⟩

abbrev perceusBody := bodyIn {}

/-- Conditionals and bindings may nest arbitrarily. Higher-order calls may have arbitrary
callees, including calls back into the same declaration table. -/
inductive Flow : AnfExp → Prop where
  | ret (a) : Flow (.ret a)
  | bind {x : AnfVar} {r : AnfRhs} {as : List AnfAtom} {b : AnfExp} {rep : SlotRep} :
      Op r as → Flow b → Flow (.letVal x r b rep)
  | branch {a l u} : Flow l → Flow u → Flow (.ifScalar a l u)

open AlphaHygiene in
private theorem Flow.keeps (src : Flow b) {seen out : BitSet} (ok : scan b seen = some out)
    (i : Nat) (h : seen.contains i = true) : out.contains i = true := by
  induction src generalizing seen out with
  | ret => cases ok; exact h
  | bind _ _ ih =>
    simp only [scan,mark] at ok
    split at ok <;> try contradiction
    apply ih (seen := seen.insert _) ok
    simp [BitSet.contains_insert,h]
  | branch _ _ left right =>
    rw [scan,Option.bind_eq_some_iff] at ok
    obtain ⟨_,hl,hr⟩ := ok
    exact right hr (left hl h)

theorem Flow.live (src : Flow b) :
    (LiveInfo.build b).free.Valid ∧
    ∀ i, expMentionsVar i b = true → (LiveInfo.build b).free.contains i = true := by
  induction src with
  | ret a =>
    obtain ⟨v,h⟩ := atom_live a VarBits.empty_valid
    exact ⟨v,fun i => by simp [LiveInfo.build,h,VarBits.contains_empty,expMentionsVar]⟩
  | @bind x r as b rep op _ ih =>
    obtain ⟨v,h⟩ := VarBits.bind_valid ih.1 x false
    obtain ⟨u,t⟩ := op.live v
    refine ⟨u,fun i => ?_⟩
    intro use
    rw [expMentionsVar,Bool.or_eq_true] at use
    simp only [LiveInfo.build,VarBits.erase,t,h,Bool.or_eq_true]
    apply use.imp_right
    split <;> simp_all
  | @branch a l u _ _ il iu =>
    obtain ⟨v,h⟩ := VarBits.union_valid il.1 iu.1
    obtain ⟨ok,t⟩ := atom_live a v
    refine ⟨ok,fun i use => ?_⟩
    simp only [expMentionsVar,Bool.or_eq_true] at use
    simp only [LiveInfo.build,t,Bool.or_eq_true]
    rcases use with (ha | hl) | hu
    · exact .inl ha
    · exact .inr (h i (.inl (il.2 i hl)))
    · exact .inr (h i (.inr (iu.2 i hu)))

def Reads (os bs : Vars) (e : AnfExp) : Prop :=
  ∀ i, expMentionsVar i e = true → i ∈ os ∨ i ∈ bs

open AlphaHygiene in
theorem Flow.linear (src : Flow b) (nd : os.Nodup) (scope : Reads os bs b)
    {seen out : BitSet} (scanOK : scan b seen = some out)
    (bound : ∀ i, i ∈ os ∨ i ∈ bs → seen.contains i = true)
    (D : Decls) (n f : Nat) (facts : VarBits) (enough : elabDepth b ≤ n) :
    Accept D [] [] bs os b (perceusBody D n facts os f b).1 := by
  induction src generalizing os seen out n f facts with
  | ret a =>
    cases n with
    | zero => contradiction
    | succ => exact retStep nd scope D _ f facts
  | @bind x r as b rep op sub ih =>
    simp only [scan,mark] at scanOK
    split at scanOK <;> try contradiction
    rename_i new
    have fresh : x ∉ os ∧ x ∉ bs :=
      ⟨fun h => new (bound _ (.inl h)),fun h => new (bound _ (.inr h))⟩
    cases n with
    | zero => simp [elabDepth] at enough
    | succ n =>
      obtain ⟨more,eq⟩ := emitted {} op fresh.1 D n f facts b rep
      rw [eq]
      apply letStep (J := {}) op nd fresh (by simp [reserved]) (fun i h => scope i (by simp [expMentionsVar,h]))
      apply ih (seen := seen.insert x) _ _ scanOK _ n f more (by rw [elabDepth] at enough; omega)
      · exact List.nodup_cons.mpr ⟨by simp [fresh.1],nd.filter _⟩
      · intro i hi
        by_cases e : x = i
        · exact .inl (List.mem_cons.mpr (.inl e.symm))
        apply (scope i (by simp [expMentionsVar,e,hi])).imp_left
        intro h
        simp [keep,liveWithJps,h,sub.live.2 _ hi,Ne.symm e]
      · intro i hi
        rw [BitSet.contains_insert]
        simp only [List.mem_cons,List.mem_filter] at hi
        by_cases e : x = i
        · simp [e]
        rw [Bool.or_eq_true]; exact .inr (bound i (by grind))

  | @branch a l u sl _ il iu =>
    rw [scan,Option.bind_eq_some_iff] at scanOK
    obtain ⟨mid,hl,hu⟩ := scanOK
    rw [elabDepth] at enough
    cases n with
    | zero => omega
    | succ n =>
      let left := perceusBody D n facts os f l
      let right := perceusBody D n facts os left.2 u
      change Accept D [] [] bs os _ (.ifScalar a left.1 right.1)
      intro zs perm loans k hk
      cases k with
      | zero => simp [height] at hk
      | succ k =>
        rw [height] at hk
        rw [checkAt,checkStep]
        have read := peek (ts := []) (ls := loans) (os := zs) (bs := bs) (a := a) fun i hi =>
          (scope i (by simp [expMentionsVar,hi])).imp_left perm.mem_iff.mpr
        simp only [decide_true,read,Bool.true_and,Bool.and_eq_true]
        exact ⟨il nd (fun i hi => scope i (by simp [expMentionsVar,hi])) hl bound
                 n f facts (by omega) zs perm loans k (show height left.1 ≤ k by omega),
               iu nd (fun i hi => scope i (by simp [expMentionsVar,hi])) hu
                 (fun i hi => sl.keeps hl i (bound i hi))
                 n left.2 facts (by omega) zs perm loans k (show height right.1 ≤ k by omega)⟩

theorem Flow.elab (src : Flow b) (nd : os.Nodup) (scope : Reads os bs b)
    {seen : BitSet} (clean : NoShadowExp seen b = true)
    (bound : ∀ i, i ∈ os ∨ i ∈ bs → seen.contains i = true)
    (D : Decls) (n f : Nat) (enough : elabDepth b ≤ n) :
    checkPerceusExp D {owned := os,borrowed := bs} b (perceusElabExp n D os f b).1 = true := by
  obtain ⟨out,scan⟩ := Option.isSome_iff_exists.mp clean
  exact src.linear nd scope scan bound D n f {} enough os (.refl _) [] _ (Nat.le_refl _)

end Sinter.Perceus.Production
