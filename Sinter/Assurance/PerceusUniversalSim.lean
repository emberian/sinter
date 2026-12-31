/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.RcSound

/-! # Production Perceus

Root names form a bag because a dup can materialize another copy of the
same variable. The closed invariant includes suspended owners. A borrow
adds no incoming edge. Logical cells count every incoming edge, including
two different fields of the same parent. RC zero on a *physical* immortal
header has no counterpart in the reference interpreter.
-/

set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Perceus
open RcSound

abbrev VarSet := List AnfVar

structure RcHeapSimulates (pureEnv : PureEnv) (rcEnv : RcEnv)
    (ownedLive borrowedLive : VarSet) (heap : RcHeap) : Prop where
  roots : (rcEnv.owned.map Prod.fst).Perm ownedLive
  owned : ∀ x v, (x,v) ∈ rcEnv.owned → Den heap pureEnv x v
  borrowed : ∀ x ∈ borrowedLive, ∃ v,
    rcEnv.borrowed.find? (fun p => p.1 == x) = some (x,v) ∧ Den heap pureEnv x v
  balanced : Balanced heap (owns rcEnv) (tickets rcEnv.reuses)

namespace RcHeapSimulates
variable {pe : PureEnv} {e : RcEnv} {xs ys : VarSet} {h : RcHeap}

theorem counts (sim : RcHeapSimulates pe e xs ys h) (a : Nat) :
    count (h.getCell a) = heapRefs h a + envRefs a e.owned :=
  sim.balanced.exactRC a

theorem reachable (sim : RcHeapSimulates pe e xs ys h) {a n pl}
    (cell : h.getCell a = .live n pl) (S : Nat → Prop) (roots : Covers S (owns e))
    (closed : Closed h S) : S a :=
  sim.balanced.rooted S roots closed a n pl cell

theorem read (sim : RcHeapSimulates pe e xs ys h) {x : Nat} (hx : x ∈ xs ∨ x ∈ ys) :
    ∃ v, e.peekVar? x = some v ∧ Den h pe x v := by
  unfold RcEnv.peekVar?
  cases find : e.owned.find? (fun p => p.1 == x) with
  | some pair =>
    obtain ⟨i,v⟩ := pair
    have eq := List.find?_some find
    simp at eq
    subst i
    exact ⟨_,rfl,sim.owned _ _ (List.mem_of_find?_eq_some find)⟩
  | none =>
    have ne : x ∉ xs := by
      intro hx
      obtain ⟨_,hit,_⟩ := envOwned_find_of_mem_fst (sim.roots.mem_iff.mpr hx)
      rw [hit] at find
      contradiction
    obtain ⟨v,hit,den⟩ := sim.borrowed x (hx.resolve_left ne)
    rw [hit]
    exact ⟨_,rfl,den⟩

theorem noDangling (sim : RcHeapSimulates pe e xs ys h) {x a : Nat}
    (hx : x ∈ xs ∨ x ∈ ys) (hit : e.peekVar? x = some (.ptr a)) :
    ∃ n pl, h.getCell a = .live n pl ∧ 0 < n := by
  obtain ⟨v,hv,_,_,rel⟩ := sim.read hx
  rw [hit] at hv
  cases hv
  cases rel with
  | ctor hn he _ | pap hn he _ | array hn he _ => exact ⟨_,_,he,hn⟩

/-- Closing the operational invariant after merging all suspended roots. -/
theorem of_match {s : Store} {c : Ctx} {frame : Counts}
    (m : Match h frame pe s c e) (bank : Balanced h (owns e) (tickets e.reuses)) :
    RcHeapSimulates pe e c.owned (c.borrowed ++ c.loans) h := by
  obtain ⟨vs,perm,eq⟩ := m.own
  refine ⟨?_,?_,?_,bank⟩
  · simpa [eq,bindings,Function.comp_def] using perm
  · intro x v hx
    rw [eq] at hx
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hx
    cases he
    exact m.den _ (.inl (perm.mem_iff.mp hi))
  · intro x hx
    have inScope := List.mem_append.mp hx
    exact ⟨_,m.loan x inScope,m.den x (.inr inScope)⟩

/-- A dup materializes exactly one new linear binding, including when
the source is a borrowed projection. Old bindings keep their denotation. -/
theorem dup (sim : RcHeapSimulates pe e xs ys h) {x : Nat} (hx : x ∈ xs ∨ x ∈ ys) :
    ∃ v g, e.peekVar? x = some v ∧ h.dupVal v = .ok g ∧
      RcHeapSimulates pe (e.bindOwned x v) (x :: xs) ys g := by
  obtain ⟨v,hv,p,hp,rel⟩ := sim.read hx
  obtain ⟨g,hd,bg,keeps⟩ := duplicate sim.balanced rel
  have next : Balanced g (owns (e.bindOwned x v)) (tickets e.reuses) := bg
  have preserved {i w} (den : Den h pe i w) : Den g pe i w := by
    obtain ⟨q,look,r⟩ := den
    exact ⟨q,look,keeps _ _ r⟩
  refine ⟨v,g,hv,hd,sim.roots.cons x,?_,?_,next⟩
  · intro i w hw
    rcases List.mem_cons.mp hw with eq | mem
    · cases eq; exact preserved ⟨p,hp,rel⟩
    · exact preserved (sim.owned i w mem)
  · intro i hi
    obtain ⟨w,hit,den⟩ := sim.borrowed i hi
    exact ⟨w,hit,preserved den⟩

theorem result {v : RcVal} {p : PureVal} (rel : ValRel h v p)
    (out : Balanced h (ref v) (tickets [])) :
    RcHeapSimulates [(0,p)] {owned := [(0,v)]} [0] [] h := by
  refine ⟨.refl _,?_,by simp,?_⟩
  · intro x w hw
    simp only [List.mem_singleton,Prod.mk.injEq] at hw
    obtain ⟨rfl,rfl⟩ := hw
    exact ⟨_,rfl,rel⟩
  · have eq : owns {owned := [(0,v)]} = ref v := by
      funext a
      simp [owns,ref,envRefs]
    rw [eq]
    exact out

end RcHeapSimulates

namespace Production

/-- A stable, closed execution with no orphan cells or outstanding holes. -/
def Sound (m : AnfModule) (args : List PureVal) (p : PureVal) :=
  ∃ v h, Eventually (fun k => evalRcModule k (perceusCompileModule m) args = .ok (v,h)) ∧
    ValRel h v p ∧ Exact h v ∧ RcHeapSimulates [(0,p)] {owned := [(0,v)]} [0] [] h

theorem finish {m : AnfModule} {args : List PureVal} {p : PureVal} {fuel : Nat}
    (compiled : checkPerceusModule m (perceusCompileModule m) = true)
    (run : evalPureModule fuel m args = some p) : Sound m args p := by
  obtain ⟨v,h,n,ev,r,b⟩ := checkPerceusModule_balanced compiled run
  exact ⟨v,h,⟨n,ev⟩,r,b.exact,.result r b⟩

/-! ## External callers with arbitrary mixed signatures -/

private theorem transferredCtx (ps : Params) :
    formal (transferred ps) = {owned := ps.map Prod.fst} := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change {formal (transferred ps) with owned := p.1 :: (formal (transferred ps)).owned} = _
    rw [ih]
    rfl

private theorem pins (ps : Params) (pre : Vars) (nd : (ps.map Prod.fst).Nodup)
    (sep : ∀ x ∈ ps.map Prod.fst, x ∉ pre) :
    Ctx.call {owned := pre ++ ps.map Prod.fst} ps (actuals ps) =
      some {owned := pre ++ (formal ps).borrowed} := by
  induction ps generalizing pre with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,m⟩ := p
    simp only [List.map_cons,List.nodup_cons] at nd sep
    have hx := sep x (by simp)
    have rest : ∀ y ∈ ps.map Prod.fst, y ∉ pre := fun y hy => sep y (by simp [hy])
    cases m with
    | owned =>
      simp only [actuals,List.map_cons,Ctx.call,Ctx.take,List.mem_append,List.mem_cons,
        true_or,or_true,↓reduceIte,Ctx.sub,List.erase_append_right _ hx,
        List.erase_cons_head,Option.bind_some,formal]
      exact ih pre nd.2 rest
    | borrowed =>
      have h := ih (pre ++ [x]) nd.2 (by
        intro y hy
        have ne : y ≠ x := by rintro rfl; exact nd.1 hy
        simp [rest y hy,ne])
      simp only [List.append_assoc,List.singleton_append] at h
      simp only [actuals] at h
      simp [actuals,Ctx.call,h,Ctx.peek,formal]

private theorem afterPins (ds : Decls) (xs : Vars) (x : Nat) (hx : x ∉ xs)
    (k : Nat) (enough : height (prependDrops xs (.ret (.var x))) ≤ k) (bs : Vars) :
    checkAt ds k [] {owned := x::xs,borrowed := bs} (.ret (.var x)) (prependDrops xs (.ret (.var x))) = true := by
  induction xs generalizing k with
  | nil =>
    cases k
    · contradiction
    · simp [prependDrops,checkAt,checkStep,Ctx.doneWith,Ctx.empty,Ctx.take,Ctx.sub]
  | cons y ys ih =>
    cases k with
    | zero => simp [prependDrops,height] at enough
    | succ k =>
      simp only [List.mem_cons,not_or] at hx
      simp only [prependDrops,List.foldr_cons,height,Nat.succ_le_succ_iff] at enough
      simp [prependDrops,checkAt,checkStep,Ctx.clear,Ctx.sub,
        List.erase_cons_tail (show ¬(x == y) from by simpa using hx.1)]
      exact ih hx.2 k enough

private theorem maxBound (xs : Vars) (z : Nat) :
    z ≤ xs.foldl max z ∧ ∀ x ∈ xs, x ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp
  | cons i is ih =>
    obtain ⟨big,rest⟩ := ih (max z i)
    rw [List.foldl_cons]
    refine ⟨by omega,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) big
    exact rest x h

/-- The external caller supplies one pin per borrow, even when owned
and borrowed parameters alternate. All pins survive the transfers and
are released after the result has its own owner. -/
theorem entry_total {m : AnfModule} {d : AnfFunDecl}
    (lookup : m.funcs[m.entryFunc]? = some d) (nd : (d.params.map Prod.fst).Nodup) :
    checkEntry m d = true := by
  unfold checkEntry
  split
  · rfl
  let x := (d.params.map Prod.fst).foldl max 0 + 1
  have fresh : x ∉ d.params.map Prod.fst := by
    intro h
    have := (maxBound (d.params.map Prod.fst) 0).2 x h
    exact Nat.not_succ_le_self _ this
  have bor : x ∉ (formal d.params).borrowed := by
    intro h
    apply fresh
    suffices ∀ ps : Params, x ∈ (formal ps).borrowed → x ∈ ps.map Prod.fst from this _ h
    intro ps
    induction ps with
    | nil => simp [formal]
    | cons p ps ih =>
      obtain ⟨i,mode⟩ := p
      cases mode <;> simp [formal] <;> grind
  have call := pins d.params [] nd (by simp)
  simp only [List.nil_append] at call
  have fr : Ctx.fresh {owned := d.params.map Prod.fst} [] [x] = true := by
    unfold Ctx.fresh
    apply decide_eq_true
    simpa [reserved] using fresh
  simp only [checkPerceusExp,entryCaller,height,transferredCtx,checkAt,checkStep,
    decide_true,checkLet,fr,Bool.true_and,checkRhs,Ctx.clear,Ctx.callTo,lookup,
    Option.bind_some,call,Option.any_some]
  exact Bool.and_eq_true_iff.mpr ⟨fr,afterPins m.funcs _ _ bor _ (Nat.le_refl _) []⟩

/-! ## An unbounded family of mutually recursive mixed-mode programs

This is a source grammar. It does not inspect or take a candidate target.
The value in slot 0 is transferred, the value in slot 1 is borrowed.
The table, control depth, arm counts and actual arguments are unbounded.
The grammar uses a small set of terminal computations. -/

def mixed : Params := [(0,.owned),(1,.borrowed)]

def selectJoin : AnfExp :=
  .jp 0 [2] (.ret (.var 2))
    (.ifScalar (.var 1) (.jmp 0 [.var 0]) (.jmp 0 [.var 1]))

def rebuild : AnfExp :=
  .cases 0 [
    .mk 1 false [2,3] (.letVal 4 (.ctorBox 1 [.var 3,.var 2]) (.ret (.var 4))),
    .mk 2 false [2] (.ret (.var 2))] none

mutual
inductive Body (ds : Decls) : AnfExp → Prop where
  | owned : Body ds (.ret (.var 0))
  | borrowed : Body ds (.ret (.var 1))
  | share : Body ds (.letVal 2 (.ctorBox 1 [.var 0,.var 0,.var 1]) (.ret (.var 2)))
  | project : Body ds (.letVal 2 (.projField 0 0) (.ret (.var 2)))
  | pap : Body ds (.letVal 2 (.mkPap 0 2 [.var 0])
      (.letVal 3 (.applyN (.var 2) [.var 1]) (.ret (.var 3))))
  | apply : Body ds (.letVal 2 (.applyN (.var 0) [.var 1]) (.ret (.var 2)))
  | join : Body ds selectJoin
  | rebuildTree : Body ds rebuild
  | tail {i d} : ds[i]? = some d → d.params = mixed →
      Body ds (.tailCall i [.var 0,.var 1])
  | call {i d} : ds[i]? = some d → d.params = mixed → d.signature.returns = none →
      Body ds (.letVal 2 (.directCall i [.var 0,.var 1]) (.ret (.var 2)))
  | cond {a l r} : (formal mixed).peek a = true → Body ds l → Body ds r →
      Body ds (.ifScalar a l r)
  | switch {as b} : Arms ds as → Body ds b → Body ds (.cases 1 as (some b))

inductive Arms (ds : Decls) : List AnfAlt → Prop where
  | nil : Arms ds []
  | cons {t b as} : Body ds b → Arms ds as → Arms ds (.mk t true [] b :: as)
end

private def emit (ds : Decls) (n : Nat) (facts : VarBits) (fresh : Nat) (p : AnfExp) :=
  elabLive false n (fun i => ds[i]?) {} facts [0] fresh (.build p) p

private def emitArms (ds : Decls) (n : Nat) (facts : VarBits) (fresh : Nat)
    (as : List AnfAlt) (info : LiveInfo) :=
  elabArmsLive false n (fun i => ds[i]?) {} facts 1 false [0] fresh info as

private def Linear (ds : Decls) (p r : AnfExp) : Prop :=
  ∀ k, height r ≤ k → checkAt ds k [] (formal mixed) p r = true

private theorem linearAt {ds p r} (n : Nat) (len : height r = n)
    (ok : ∀ k, checkAt ds (k+n) [] (formal mixed) p r = true) : Linear ds p r := by
  intro k hk
  rw [len] at hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  exact ok i

private theorem linearRebuild (ds : Decls) (id : Nat) :
    Linear ds rebuild (.cases 0 [
      .mk 1 false [2,3] (.reset id 0 2 [2,3]
        (.letVal 4 (.reuseCtor id 1 [.var 3,.var 2]) (.ret (.var 4)))),
      .mk 2 false [2] (.reset (id+1) 0 1 [2] (.dropReuse (id+1) (.ret (.var 2))))] none) := by
  apply linearAt 4 rfl
  intro k
  have first : Ctx.release {owned := [3,2],borrowed := [1],reuse := [(id,2)]} id =
      some (2,{owned := [3,2],borrowed := [1]}) := by
    simp [Ctx.release,RcEnv.removeFirst]
  have second : Ctx.release {owned := [2],borrowed := [1],reuse := [(id+1,1)]} (id+1) =
      some (1,{owned := [2],borrowed := [1]}) := by
    simp [Ctx.release,RcEnv.removeFirst]
  rw [rebuild,checkAt,checkStep,checkAlts,checkAlts]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨rfl,rfl⟩,⟨⟨rfl,?_⟩,⟨⟨rfl,?_⟩,rfl⟩⟩⟩,rfl⟩
  · change (((Ctx.release {owned := [3,2],borrowed := [1],reuse := [(id,2)]} id).bind
      (fun (n,c) => if reuseFits n 2 then c.takeAll [.var 3,.var 2] else none)).any
      (fun c => checkAt ds (k+1) [] (c.push 4) (.ret (.var 4)) (.ret (.var 4)))) = true
    rw [first]; rfl
  · change (Ctx.release {owned := [2],borrowed := [1],reuse := [(id+1,1)]} (id+1)).any
      (fun z => checkAt ds (k+1) [] z.2 (.ret (.var 2)) (.ret (.var 2))) = true
    rw [second]; rfl

variable {ds : Decls}

private theorem scalarArm {k : Nat} {b r : AnfExp}
    (ok : checkAt ds k [] (formal mixed) b r = true) :
    checkArm (checkAt ds k) [] (formal mixed) 1 true [] b r = true := by
  cases r <;> first | exact ok | cases k <;> contradiction

mutual
private theorem Body.linear {p : AnfExp} (src : Body ds p) (n : Nat) (facts : VarBits)
    (fresh : Nat) (budget : elabDepth p ≤ n) : Linear ds p (emit ds n facts fresh p).1 := by
  cases n with
  | zero => cases p <;> simp [elabDepth] at budget
            rename_i d; cases d <;> simp [elabDepth] at budget
  | succ n =>
    cases src with
    | owned => exact linearAt 1 rfl (fun _ => rfl)
    | borrowed => exact linearAt 3 rfl (fun _ => rfl)
    | join =>
      simp [selectJoin,elabDepth] at budget
      rcases n with _|_|n <;> try omega
      exact linearAt 5 rfl (fun _ => rfl)
    | share | project | apply | pap | rebuildTree =>
      all_goals
        simp only [elabDepth,rebuild,armsDepth] at budget
        rcases n with _|_|_|_|n <;> try omega
        all_goals first
          | exact linearAt 4 rfl (fun _ => rfl)
          | exact linearAt 3 rfl (fun _ => rfl)
          | exact linearRebuild ds fresh
    | @tail i d hit modes =>
      have eq : (emit ds (n+1) facts fresh (.tailCall i [.var 0,.var 1])).1 =
          .tailCall i [.var 0,.var 1] := by
        simp only [emit,elabLive,hit,modes]
        rfl
      rw [eq]
      apply linearAt 1 rfl
      intro k
      simp only [Nat.add_one,checkAt,checkStep,Ctx.callTo,hit,Option.bind_some,modes]
      simp
      <;> rfl
    | @call i d hit modes normal =>
      cases n with
      | zero => simp [elabDepth] at budget
      | succ n =>
        let p := AnfExp.letVal 2 (.directCall i [.var 0,.var 1]) (.ret (.var 2))
        have eq : (emit ds (n+2) facts fresh p).1 = p := by
          simp only [p,emit,elabLive,hit,modes,Option.any_some,normal]
          rfl
        rw [eq]
        apply linearAt 2 rfl
        intro k
        simp only [p,checkAt,checkStep,checkLet,checkRhs,Ctx.callTo,hit,Option.bind_some,modes]
        simp [eraseRhs]
        exact ⟨rfl,rfl⟩
    | @cond a l r read left right =>
      simp only [elabDepth] at budget
      let u := emit ds n facts fresh l
      let v := emit ds n facts u.2 r
      change Linear ds _ (.ifScalar a u.1 v.1)
      rintro (_|k) hk
      · simp [height] at hk
      simp only [height] at hk
      have hl := left.linear n facts fresh (by omega) k (show height u.1 ≤ k by omega)
      have hr := right.linear n facts u.2 (by omega) k (show height v.1 ≤ k by omega)
      simp only [checkAt,checkStep,decide_true,read,Bool.true_and]
      exact Bool.and_eq_true_iff.mpr ⟨hl,hr⟩
    | @switch as b arms fallback =>
      simp only [elabDepth] at budget
      let us := emitArms ds n facts fresh as (.buildArms as)
      let v := emit ds n facts us.2 b
      change Linear ds _ (.cases 1 us.1 (some v.1))
      rintro (_|k) hk
      · simp [height] at hk
      simp only [height] at hk
      have ha := arms.linear n facts fresh (.buildArms as) rfl (by omega) k
        (show altHeight us.1 ≤ k by omega)
      have hd := fallback.linear n facts us.2 (by omega) k (show height v.1 ≤ k by omega)
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,ha⟩,hd⟩

private theorem Arms.linear {as : List AnfAlt} (src : Arms ds as) (n : Nat) (facts : VarBits)
    (fresh : Nat) (info : LiveInfo) (ok : info.children = (LiveInfo.buildArms as).children)
    (budget : armsDepth as ≤ n) (k : Nat)
    (hk : altHeight (emitArms ds n facts fresh as info).1 ≤ k) :
    checkAlts (checkAt ds k) [] (formal mixed) 1 true as (emitArms ds n facts fresh as info).1 = true := by
  cases src with
  | nil => cases n <;> rfl
  | @cons t b as head tail =>
    cases n with
    | zero => simp [armsDepth] at budget
    | succ n =>
      simp only [armsDepth] at budget
      have first : info.first = LiveInfo.build b := by rw [LiveInfo.first,ok]; rfl
      have rest : info.rest.children = (LiveInfo.buildArms as).children := by
        simp only [LiveInfo.rest,ok]; rfl
      let u := emit ds n facts fresh b
      let us := emitArms ds n facts u.2 as info.rest
      have eq : (emitArms ds (n+1) facts fresh (.mk t true [] b :: as) info).1 =
          .mk t true [] u.1 :: us.1 := by
        simp only [emitArms,elabArmsLive,first]
        rfl
      rw [eq] at hk ⊢
      rw [altHeight] at hk
      have hl := head.linear n facts fresh (by omega) k (show height u.1 ≤ k by omega)
      have hr := tail.linear n facts u.2 info.rest rest (by omega) k
        (show altHeight us.1 ≤ k by omega)
      rw [checkAlts]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨by simp,scalarArm hl⟩,hr⟩
end

/-- Upfront elaboration of the source grammar at any sufficient budget,
including arbitrary fresh variable supplies. -/
theorem Body.elab {p : AnfExp} (src : Body ds p) (n fresh : Nat) (budget : elabDepth p ≤ n) :
    checkPerceusExp ds (formal mixed) p (perceusElabExp n ds [0] fresh p).1 = true :=
  src.linear n {} fresh budget _ (Nat.le_refl _)

/-! ## Return and branch rules for arbitrary parameter contexts -/

/-- A decision tree can transfer any owner, materialize any borrow or
discard all the inputs. Neither the arity nor the binder names are fixed. -/
inductive Route (c : Ctx) : AnfExp → Prop where
  | ret {a} : c.peek a = true → Route c (.ret a)
  | branch {a l r} : c.peek a = true → Route c l → Route c r → Route c (.ifScalar a l r)

private theorem dropAll (os bs : Vars) (w : UInt64) (k : Nat)
    (enough : height (prependDrops os (.ret (.scalar w))) ≤ k) :
    checkAt ds k [] {owned := os,borrowed := bs}
      (.ret (.scalar w)) (prependDrops os (.ret (.scalar w))) = true := by
  induction os generalizing k with
  | nil =>
    cases k
    · contradiction
    · simp [prependDrops,checkAt,checkStep,Ctx.doneWith,Ctx.empty,Ctx.take]
  | cons y ys ih =>
    cases k with
    | zero => simp [prependDrops,height] at enough
    | succ k =>
      simp only [prependDrops,List.foldr_cons,height,Nat.succ_le_succ_iff] at enough
      simp [prependDrops,checkAt,checkStep,Ctx.clear,Ctx.sub]
      exact ih k enough

private theorem dropExcept (os bs : Vars) (x : Nat) (nd : os.Nodup) (mem : x ∈ os) (k : Nat)
    (enough : height (prependDrops (os.filter fun y => y != x) (.ret (.var x))) ≤ k) :
    checkAt ds k [] {owned := os,borrowed := bs}
      (.ret (.var x)) (prependDrops (os.filter fun y => y != x) (.ret (.var x))) = true := by
  induction os generalizing k with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨ne,nodup⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | h
    · have fl : (ys.filter fun y => y != x) = ys := by
        apply List.filter_eq_self.mpr
        intro y hy
        exact bne_iff_ne.mpr (fun he => ne (he ▸ hy))
      simp only [List.filter_cons,bne_self_eq_false,fl,Bool.false_eq_true,↓reduceIte] at enough ⊢
      exact afterPins ds ys x ne k enough bs
    · have diff : (y != x) = true := bne_iff_ne.mpr (by rintro rfl; contradiction)
      simp only [List.filter_cons,diff,↓reduceIte] at enough ⊢
      cases k with
      | zero => simp [prependDrops,height] at enough
      | succ k =>
        simp only [prependDrops,List.foldr_cons,height,Nat.succ_le_succ_iff] at enough
        simp [prependDrops,checkAt,checkStep,Ctx.clear,Ctx.sub]
        exact ih nodup h k enough

private theorem Route.linear {os bs : Vars} {p : AnfExp}
    (src : Route {owned := os,borrowed := bs} p) (nd : os.Nodup) (ds : Decls)
    (n : Nat) (facts : VarBits) (fresh : Nat) (budget : elabDepth p ≤ n) :
    let r := (elabLive false n (fun i => ds[i]?) {} facts os fresh (.build p) p).1
    ∀ k, height r ≤ k → checkAt ds k [] {owned := os,borrowed := bs} p r = true := by
  induction src generalizing n fresh with
  | @ret a look =>
    cases n with
    | zero => contradiction
    | succ n =>
      have keep : os.filter (fun _ => true) = os := List.filter_eq_self.mpr (by simp)
      cases a with
      | scalar w =>
        simp [elabLive,keep]
        exact dropAll os bs w
      | var x =>
        by_cases has : x ∈ os
        · simp [elabLive,has,show (fun y => ![x].contains y) = (fun y => y != x) by
            funext y; apply Bool.eq_iff_iff.mpr; simp]
          exact dropExcept os bs x nd has
        simp [Ctx.peek,has] at look
        simp [elabLive,has,keep]
        rintro (_|k) hk
        · simp [height] at hk
        simp only [height,Nat.succ_le_succ_iff] at hk
        simp [checkAt,checkStep,look]
        exact afterPins ds os x has k hk bs
  | @branch a l r look left right il ir =>
    simp only [elabDepth] at budget
    cases n with
    | zero => omega
    | succ n =>
      let u := elabLive false n (fun i => ds[i]?) {} facts os fresh (.build l) l
      let v := elabLive false n (fun i => ds[i]?) {} facts os u.2 (.build r) r
      change ∀ k, height (.ifScalar a u.1 v.1) ≤ k → _
      rintro (_|k) hk
      · simp [height] at hk
      simp only [height] at hk
      have hl := il n fresh (by omega) k (show height u.1 ≤ k by omega)
      have hr := ir n u.2 (by omega) k (show height v.1 ≤ k by omega)
      change checkAt ds (k+1) [] _ _ (.ifScalar a u.1 v.1) = true
      rw [checkAt,checkStep]
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨by simp,look⟩,hl⟩,hr⟩

theorem ownerFilter (params : Params) :
    (params.filterMap fun (v,m) => match m with
      | .owned => some v | .borrowed => none) = (formal params).owned ∧
    (formal params).owned.Sublist (params.map Prod.fst) := by
  induction params with
  | nil => exact ⟨rfl,.slnil⟩
  | cons p ps ih =>
    obtain ⟨i,m⟩ := p
    cases m
    · exact ⟨congrArg (i :: ·) ih.1,.cons_cons _ ih.2⟩
    · exact ⟨ih.1,.cons _ ih.2⟩

theorem formalPlain (ps : Params) :
    formal ps = {owned := (formal ps).owned,borrowed := (formal ps).borrowed} := by
  have hr := formalReuse ps
  have hl := formalLoans ps
  generalize formal ps = c at *
  cases c <;> simp_all

def Supported (ds : Decls) (d : AnfFunDecl) : Prop :=
  (d.params.map Prod.fst).Nodup ∧
    ((d.params = mixed ∧ Body ds d.body) ∨ Route (formal d.params) d.body)

private theorem declarations (xs : Decls) (ok : ∀ d ∈ xs, Supported ds d) :
    checkDecls ds xs (xs.map (fun d => perceusCompileDecl ds d)) = true := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    obtain ⟨nd,src⟩ := ok d (by simp)
    rw [List.map_cons,checkDecls,Bool.and_eq_true,checkDecl,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨rfl,rfl,nd⟩,?_⟩,ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))⟩
    unfold perceusCompileDecl compileDeclWith
    rcases src with ⟨pa,b⟩ | b
    · rw [pa]
      exact b.linear _ _ _ (Nat.le_max_right _ _) _ (Nat.le_refl _)
    · rw [formalPlain d.params] at b ⊢
      obtain ⟨eq,sub⟩ := ownerFilter d.params
      have uniq := sub.nodup nd
      rw [← eq] at b uniq ⊢
      exact b.linear uniq ds _ _ _ (Nat.le_max_right _ _) _ (Nat.le_refl _)

theorem Supported.check {d : AnfFunDecl} (src : Supported ds d) :
    checkDecl ds d (perceusCompileDecl ds d) = true := by
  have one := declarations [d] (ds := ds) (by simpa using src)
  simpa [checkDecls] using one

/-- Calls can be recursive. No condition mentions an RC expression,
validation outcome, target evaluation, or the success of a recursive call. -/
theorem module_sound {m : AnfModule} {args : List PureVal} {p : PureVal} {fuel : Nat}
    (source : ∀ d ∈ m.funcs, Supported m.funcs d)
    (run : evalPureModule fuel m args = some p) : Sound m args p := by
  apply finish _ run
  unfold evalPureModule at run
  split at run <;> try contradiction
  rename_i d hd
  have nd := (source d (List.mem_of_getElem? hd)).1
  simp only [checkPerceusModule,perceusCompileModule,compileDeclsIndexed_eq,
    hd,Option.any_some,Bool.and_eq_true]
  exact ⟨⟨rfl,entry_total hd nd⟩,declarations _ source⟩

/-- The same tree worker is reached via PAP saturation, a mixed direct
call or a tail edge. Other tags branch to the local join. -/
def viaCalls : AnfModule :=
  ⟨[{name := "worker",params := mixed,body := rebuild},
    {name := "throughPap",params := mixed,body :=
      .letVal 2 (.mkPap 0 2 [.var 0]) (.letVal 3 (.applyN (.var 2) [.var 1]) (.ret (.var 3)))},
    {name := "choose",params := mixed,body := .cases 1 [
      .mk 1 true [] (.letVal 2 (.directCall 0 [.var 0,.var 1]) (.ret (.var 2))),
      .mk 2 true [] (.tailCall 1 [.var 0,.var 1])] (some selectJoin)}],2⟩

theorem viaCalls_supported : ∀ d ∈ viaCalls.funcs, Supported viaCalls.funcs d := by
  intro d hd
  simp only [viaCalls,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨by decide,.inl ⟨rfl,.rebuildTree⟩⟩
  · exact ⟨by decide,.inl ⟨rfl,.pap⟩⟩
  · exact ⟨by decide,.inl ⟨rfl,.switch (.cons (.call rfl rfl rfl)
      (.cons (.tail rfl rfl) .nil)) .join⟩⟩

set_option maxRecDepth 16384 in
theorem viaCalls_sound (x y : PureVal) :
    Sound viaCalls [.ctor 1 [x,y],.scalar 1] (.ctor 1 [y,x]) ∧
    Sound viaCalls [.ctor 1 [x,y],.scalar 2] (.ctor 1 [y,x]) ∧
    Sound viaCalls [x,.scalar 3] x :=
  ⟨module_sound (fuel := 24) viaCalls_supported rfl,
   module_sound (fuel := 24) viaCalls_supported rfl,
   module_sound (fuel := 24) viaCalls_supported rfl⟩

def alternate : AnfModule :=
  ⟨[{name := "alternate",params := [(9,.borrowed),(6,.owned),(8,.borrowed),(4,.owned)]
     body := .ifScalar (.var 9) (.ret (.var 4)) (.ret (.var 8))}],0⟩

theorem alternate_sound (x y z : PureVal) :
    Sound alternate [.scalar 1,x,y,z] z ∧ Sound alternate [.scalar 0,x,y,z] y := by
  have src : ∀ d ∈ alternate.funcs, Supported alternate.funcs d := by
    intro d hd
    simp only [alternate,List.mem_singleton] at hd
    subst d
    exact ⟨by decide,.inr (.branch rfl (.ret rfl) (.ret rfl))⟩
  exact ⟨module_sound (fuel := 4) src rfl,module_sound (fuel := 4) src rfl⟩

/-! ## Fuel for rewritten arms -/
mutual
/-- A single shell credit can introduce at most one cancellation on a
path, even when it propagates through both a switch and a join. -/
theorem reuse_depth (t w : Nat) (e : AnfExp) :
    elabDepth (tryInsertReuse t w e).1 ≤ elabDepth e + 1 := by
  cases e with
  | letVal x rhs b r =>
    have ih := reuse_depth t w b
    cases rhs <;> simp only [tryInsertReuse,elabDepth] <;> try omega
    split <;> simp only [elabDepth] <;> omega
  | ifScalar c l r =>
    have hl := reuse_depth t w l
    have hr := reuse_depth t w r
    rw [tryInsertReuse]
    dsimp only
    (repeat' split) <;> simp only [elabDepth] <;> omega
  | jp i ps l r =>
    have hl := reuse_depth t w l
    have hr := reuse_depth t w r
    rw [tryInsertReuse]
    split <;> simp only [elabDepth] <;> omega
  | cases x arms d =>
    have ha := reuse_arms_depth t w arms
    cases d with
    | none =>
      simp only [tryInsertReuse]
      split <;> simp only [elabDepth] <;> omega
    | some b =>
      have hb := reuse_depth t w b
      simp only [tryInsertReuse]
      (repeat' split) <;> simp only [elabDepth] <;> omega
  | _ => simp [tryInsertReuse]

theorem reuse_arms_depth (t w : Nat) (arms : List AnfAlt) :
    armsDepth (reuseAlts t w arms).1 ≤ armsDepth arms + 1 := by
  cases arms with
  | nil => simp [reuseAlts,armsDepth]
  | cons a arms =>
    cases a with
    | mk tag sc xs b =>
      have hb := reuse_depth t w b
      have ha := reuse_arms_depth t w arms
      simp only [reuseAlts]
      split <;> simp only [armsDepth,elabDepth] <;> omega
end

theorem rewritten_arm_budget {tag sc xs b as n} (t : Nat)
    (budget : armsDepth (.mk tag sc xs b :: as) ≤ n+1) :
    elabDepth (tryInsertReuse t xs.length b).1 ≤ n ∧ armsDepth as ≤ n := by
  have bound := reuse_depth t xs.length b
  rw [armsDepth] at budget
  omega

/-- Beyond structural depth neither the generated code nor its fresh
supply depends on the remaining fuel. This covers every ANF expression,
including the scalar-erasing variant and nonempty join environments. -/
theorem elab_stable (erase : Bool) (ds : DeclLookup) (n k : Nat) :
    (∀ e, elabDepth e ≤ n → ∀ js facts os fresh info,
      elabLive erase n ds js facts os fresh info e =
        elabLive erase (n+k) ds js facts os fresh info e) ∧
    (∀ as, armsDepth as ≤ n → ∀ js facts x owned os fresh info,
      elabArmsLive erase n ds js facts x owned os fresh info as =
        elabArmsLive erase (n+k) ds js facts x owned os fresh info as) := by
  induction n with
  | zero =>
    constructor
    · intro e h
      cases e <;> simp [elabDepth] at h
      rename_i d
      cases d <;> simp [elabDepth] at h
    · rintro (_ | ⟨⟨t,s,xs,b⟩,as⟩) h
      · intros
        cases k <;> rfl
      · simp [armsDepth] at h
  | succ n ih =>
    obtain ⟨body,arms⟩ := ih
    rw [Nat.succ_add]
    constructor
    · intro e h js facts os fresh info
      cases e with
      | ret | tailCall | jmp => rfl
      | letVal _ _ b _ | dup _ b | drop _ b | dropReuse _ b | reset _ _ _ _ b =>
        have hb := body b (by rw [elabDepth] at h; omega)
        simp only [elabLive,hb]
      | jp _ _ l r | ifScalar _ l r =>
        simp only [elabDepth] at h
        simp only [elabLive,body l (by omega),body r (by omega)]
      | cases x as d =>
        cases d with
        | none =>
          simp only [elabDepth] at h
          simp only [elabLive,arms as (by omega)]
        | some b =>
          simp only [elabDepth] at h
          simp only [elabLive,arms as (by omega),body b (by omega)]
    · rintro (_ | ⟨⟨t,s,xs,b⟩,as⟩) h js facts x owned os fresh info
      · rfl
      · obtain ⟨hw,ht⟩ := rewritten_arm_budget fresh h
        have hb := body b (by rw [armsDepth] at h; omega)
        simp only [elabArmsLive,arms as ht,hb,body _ hw]

/-- Every requested budget gives the same result. The compiler takes the
maximum with the depth of the expression it actually elaborates. -/
theorem compile_budget (ds : DeclLookup) (d : AnfFunDecl) (erase : Bool) (n k : Nat) :
    compileDeclWith ds d n erase = compileDeclWith ds d (n+k) erase := by
  have stable (e : AnfExp) (js facts os fresh info) :
      elabLive erase (max n (elabDepth e)) ds js facts os fresh info e =
      elabLive erase (max (n+k) (elabDepth e)) ds js facts os fresh info e := by
    have le : max n (elabDepth e) ≤ max (n+k) (elabDepth e) := by omega
    obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le le
    rw [eq]
    exact (elab_stable erase ds _ extra).1 e (Nat.le_max_right _ _) js facts os fresh info
  simp only [compileDeclWith,stable]

/-- A boxed arm hides a different live parameter in the raw syntax. -/
def shadow : AnfModule :=
  ⟨[{name := "shadow", params := [(0,.owned),(1,.owned)]
     body := .cases 0 [.mk 1 false [1] (.ret (.var 1))] none}],0⟩

/-- The old output, with no release between case selection and reset. -/
def shadowBefore : AnfModule :=
  ⟨[{name := "shadow", params := [(0,.owned),(1,.owned)]
     body := .cases 0 [.mk 1 false [1] (.reset 2 0 1 [1] (.dropReuse 2 (.ret (.var 1))))] none}],0⟩

set_option maxRecDepth 8192 in
/-- #tooth. The original arm returned the right scalar but orphaned a
box. The current elaborator releases the hidden root before resetting. -/
theorem tooth_shadow :
    let args := [PureVal.ctor 1 [.scalar 42],.ctor 2 []]
    let leaked : RcHeap := {cells := #[.live 1 (.ctor 2 []),.free],freshAllocs := 2,freeCount := 1}
    evalPureModule 4 shadow args = some (.scalar 42) ∧
    (∀ n, evalRcModule (n+4) shadowBefore args = .ok (.scalar 42,leaked)) ∧
    ¬ Exact leaked (.scalar 42) ∧ Sound shadow args (.scalar 42) := by
  refine ⟨rfl,fun _ => rfl,fun out => ?_,?_⟩
  · have leak : (1 : Nat) = 0 := out.counts 0
    contradiction
  let g : RcHeap := {cells := #[.free,.free],freshAllocs := 2,freeCount := 2}
  have free (i : Nat) : g.getCell i = .free := by
    rcases i with _|_|i
    · rfl
    · rfl
    · exact getCell_out_of_bounds g (by change ¬ i+2 < 2; omega)
  have bank : Balanced g (ref (.scalar 42)) (tickets []) := by
    refine ⟨fun i => ?_,fun i _ _ h => ?_,fun i j => ?_,fun _ _ i _ _ h => ?_⟩
    · rw [free]; rfl
    · rw [free] at h; contradiction
    · rw [free]; rfl
    · rw [free] at h; contradiction
  refine ⟨_,g,⟨5,?_⟩,.scalar 42,bank.exact,.result (.scalar _) bank⟩
  intro k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  rfl

/-! ## Recursive trees and higher-order callers -/

/-- Empty, leaf, and node. Prune the left spine, forget a leaf payload
and keep the right subtree. A node donates its shell across recursion. -/
def prune : AnfFunDecl :=
  { name := "prune", params := [(0,.owned)]
    body := .cases 0 [
      .mk 0 true [] (.ret (.scalar 0)),
      .mk 1 false [1] (.ret (.scalar 0)),
      .mk 2 false [2,3] (
        .letVal 4 (.directCall 0 [.var 2]) (
        .letVal 5 (.ctorBox 2 [.var 4,.var 3]) (.ret (.var 5))))] none }

/-- Keep an external snapshot alive across the same call. -/
def save : AnfFunDecl :=
  { name := "save", params := [(0,.owned)]
    body := .letVal 1 (.directCall 0 [.var 0]) (
      .letVal 2 (.ctorBox 3 [.var 0,.var 1]) (.ret (.var 2))) }

def trees (snapshot : Bool) : AnfModule := ⟨[prune,save],if snapshot then 1 else 0⟩

set_option maxRecDepth 16384 in
theorem prune_sound (snapshot : Bool) {args : List PureVal} {p : PureVal} {fuel : Nat}
    (run : evalPureModule fuel (trees snapshot) args = some p) : Sound (trees snapshot) args p :=
  finish (by cases snapshot <;> rfl) run

def tree : PureVal := .ctor 2 [.ctor 2 [.ctor 1 [.scalar 7],.scalar 0],.ctor 1 [.scalar 8]]
def pruned : PureVal := .ctor 2 [.ctor 2 [.scalar 0,.scalar 0],.ctor 1 [.scalar 8]]

set_option maxRecDepth 32768 in
/-- Compare the entire heap, including the right child which now has two
incoming edges in the saved version. Initial encoding allocates four cells. -/
theorem prune_unique_and_shared :
    evalPureModule 32 (trees false) [tree] = some pruned ∧
    evalPureModule 32 (trees true) [tree] = some (.ctor 3 [tree,pruned]) ∧
    evalRcModule 40 (perceusCompileModule (trees false)) [tree] =
      .ok (.ptr 3,{
        cells := #[.live 1 (.ctor 1 [.scalar 8]),.free,.live 1 (.ctor 2 [.scalar 0,.scalar 0]),
          .live 1 (.ctor 2 [.ptr 2,.ptr 0])]
        freshAllocs := 4, freeCount := 1, reuseHits := 2 }) ∧
    evalRcModule 40 (perceusCompileModule (trees true)) [tree] =
      .ok (.ptr 6,{
        cells := #[.live 2 (.ctor 1 [.scalar 8]),.live 1 (.ctor 1 [.scalar 7]),
          .live 1 (.ctor 2 [.ptr 1,.scalar 0]),.live 1 (.ctor 2 [.ptr 2,.ptr 0]),
          .live 1 (.ctor 2 [.scalar 0,.scalar 0]),.live 1 (.ctor 2 [.ptr 4,.ptr 0]),
          .live 1 (.ctor 3 [.ptr 3,.ptr 5])]
        freshAllocs := 7 }) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- An owned capture and a borrowed argument. The first application leaves
the same PAP live for the second one. -/
def twice : AnfModule :=
  ⟨[{name := "twice", params := [(0,.owned),(1,.owned)]
     body := .letVal 2 (.mkPap 1 2 [.var 0]) (
       .letVal 3 (.applyN (.var 2) [.var 1]) (
       .letVal 4 (.applyN (.var 2) [.var 3]) (.ret (.var 4))))},
    {name := "pair", params := [(0,.owned),(1,.borrowed)]
     body := .letVal 2 (.ctorBox 3 [.var 0,.var 1]) (.ret (.var 2))}],0⟩

set_option maxRecDepth 16384 in
theorem twice_sound (x y : PureVal) :
    Sound twice [x,y] (.ctor 3 [x,.ctor 3 [x,y]]) :=
  finish (fuel := 16) (by rfl) rfl

/-! ## Mutation tests -/

/-- #tooth. Returning a scalar can succeed even after a missing branch
drop. The untouched live cell then violates the exact postcondition. -/
theorem tooth_missing_branch_drop :
    let h : RcHeap := { cells := #[.live 1 (.ctor 2 [])] }
    let e : RcEnv := {owned := [(0,.ptr 0)]}
    let bad := AnfExp.ifScalar (.scalar 1) (.ret (.scalar 0)) (.drop 0 (.ret (.scalar 0)))
    evalRcExp 5 [] h e [] bad = .ok (.scalar 0,h) ∧ ¬Exact h (.scalar 0) := by
  refine ⟨rfl,fun leak => ?_⟩
  have eq : (1 : Nat) = 0 := leak.counts 0
  contradiction

/-- #tooth. Uniqueness alone does not authorize a borrowed reset. -/
theorem tooth_borrowed_reset :
    let h : RcHeap := { cells := #[.live 1 (.ctor 1 [.scalar 8])] }
    let e : RcEnv := {borrowed := [(0,.ptr 0)]}
    evalRcExp 6 [] h e [] (.reset 2 0 1 [1] (.dropReuse 2 (.ret (.var 1)))) =
      .error (.unboundVar 0) := rfl

/-- RC zero belongs to the native representation of static objects. -/
theorem tooth_zero_is_not_a_logical_owner :
    let h : RcHeap := {cells := #[.live 0 (.ctor 1 [])]}
    h.dupVal (.ptr 0) = .error (.zeroRefCount 0) ∧
    h.resetCtor (.ptr 0) 0 = .error (.zeroRefCount 0) := ⟨rfl,rfl⟩

/-! ## The production fuel boundary -/

def deep : Nat → AnfExp
  | 0 => .letVal 1 (.ctorBox 2 [.var 0,.var 0]) (.ret (.var 1))
  | n+1 => .ifScalar (.scalar 1) (deep n) (.ret (.scalar 0))

def boundary : AnfModule := ⟨[{name := "deep",params := [(0,.owned)],body := deep 256}],0⟩

private theorem deepPure (ds : Decls) (n : Nat) :
    evalPureExp (n+2) ds [(0,.ctor 1 [])] [] (deep n) =
      some (.ctor 2 [.ctor 1 [],.ctor 1 []]) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem deepRc (ds : Decls) (lookup : DeclLookup) (facts : VarBits)
    (n fresh k : Nat) (h : RcHeap) (v : RcVal) :
    let r := (elabLive false n lookup {} facts [0] fresh (.build (deep n)) (deep n)).1
    ∀ w g, evalRcExp k ds h {owned := [(0,v)]} [] r ≠ .ok (w,g) := by
  induction n generalizing k with
  | zero =>
    rcases k with _|_|k <;> intros <;> intro eq <;> contradiction
  | succ n ih =>
    cases k with
    | zero => intros; intro eq; contradiction
    | succ k => exact ih k

/-- #tooth. With the old budget, no evaluator fuel suffices. A single
pure use of the argument twice requires an additional owner. -/
theorem tooth_fixed_budget (ds : Decls) (fresh : Nat) (facts : VarBits) :
    ∀ k w g, evalRcExp k ds {} {owned := [(0,.scalar 7)]} []
      (elabLive false 256 (fun i => ds[i]?) {} facts [0] fresh (.build (deep 256)) (deep 256)).1 ≠
      .ok (w,g) := fun k => deepRc ds _ facts 256 fresh k {} (.scalar 7)

set_option maxRecDepth 32768 in
theorem cutoff_repaired :
    evalPureModule 258 boundary [.ctor 1 []] = some (.ctor 2 [.ctor 1 [],.ctor 1 []]) ∧
    evalRcModule 260 (perceusCompileModule boundary) [.ctor 1 []] =
      .ok (.ptr 1,{cells := #[.live 2 (.ctor 1 []),.live 1 (.ctor 2 [.ptr 0,.ptr 0])],freshAllocs := 2}) :=
  ⟨deepPure boundary.funcs 256,rfl⟩

end Production
end Sinter.Perceus
