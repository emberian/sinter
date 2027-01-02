/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipCases

/-! Source rules for structured control. Indices describe the lexical
labels and the live source names at each program point. None of the rules
asks for the emitted program, a validation result, or an execution. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Sinter.Perceus.Production
open RcSound Plan AlphaHygiene

mutual
inductive Control (D : Decls) (bs : Vars) : Labels → JoinEnv → Vars → AnfExp → Prop where
  | ret {L J os a} : (∀ v, atomTouchesVar v a = true → v ∈ os ∨ v ∈ bs) →
      Control D bs L J os (.ret a)
  | bind {L J os x r as b rep} : Op r as → (∀ v, rhsTouchesVar v r = true → v ∈ os ∨ v ∈ bs) →
      Control D bs L J (x :: os.filter (keep J x b)) b →
      Control D bs L J os (.letVal x r b rep)
  | call {L J os x i as b rep d} : D[i]? = some d → d.params.length = as.length →
      d.signature.returns = none → Accessible os bs as →
      Control D bs L J (x :: os.filter (keep J x b)) b →
      Control D bs L J os (.letVal x (.directCall i as) b rep)
  | tail {L J os i as d} : D[i]? = some d → d.params.length = as.length →
      Accessible os bs as → Control D bs L J os (.tailCall i as)
  | project {L J os x y i b rep} : (y ∈ os ∨ y ∈ bs) →
      Loan D bs L J (projectedOwners J os x y b) (if y ∈ os then [] else [x]) b →
      Control D bs L J os (.letVal x (.projField y i) b rep)
  | branch {L J os a l r} : (∀ v, atomTouchesVar v a = true → v ∈ os ∨ v ∈ bs) →
      Control D bs L J os l → Control D bs L J os r → Control D bs L J os (.ifScalar a l r)
  | jp {L J os i xs u b} : i ∉ J.targets.map Prod.fst →
      Control D bs (bodyLabels L i xs (captures J os xs u) u)
        (inside J i (captures J os xs u) u) (xs ++ captures J os xs u) u →
      Control D bs ((i,xs.length)::L) (J.push i (captures J os xs u)) os b →
      Control D bs L J os (.jp i xs u b)
  | jmp {L J os i as cap} : J.targets.find? (fun t => t.1 == i) = some (i,cap) →
      L.lookup i = some as.length → (∀ v ∈ cap, v ∈ os) → Accessible os bs as →
      Control D bs L J os (.jmp i as)
  | cases {L J os x arms d} : (x ∈ os ∨ x ∈ bs) → Branches D bs L J os x arms →
      (∀ b, d = some b → Control D bs L J os b) →
      Control D bs L J os (.cases x arms d)

inductive Loan (D : Decls) (bs : Vars) : Labels → JoinEnv → Vars → Vars → AnfExp → Prop where
  | body {L J os ls b} : Control D bs L J os b → Loan D bs L J os ls b
  | consume {L J os ls x r as b rep} : Op r as → x ∉ vars as →
      (∀ v, rhsTouchesVar v r = true → v ∈ os ∨ v ∈ bs ∨ (v ∈ vars as ∧ v ∈ ls)) →
      before os (vars as) (keep J x b) (fun i => rhsTouchesVar i r) = [] →
      Control D bs L J (x :: os.filter (keep J x b)) b → Loan D bs L J os ls (.letVal x r b rep)
  | field {L J os ls v} : v ∈ ls → v ∉ os → Loan D bs L J os ls (.ret (.var v))

inductive Branches (D : Decls) (bs : Vars) : Labels → JoinEnv → Vars → Nat → List AnfAlt → Prop where
  | nil {L J os x} : Branches D bs L J os x []
  | cons {L J os x tag sc xs b rest} : Arm D bs L J os x sc xs b →
      Branches D bs L J os x rest →
      Branches D bs L J os x (.mk tag sc xs b :: rest)

inductive Arm (D : Decls) (bs : Vars) : Labels → JoinEnv → Vars → Nat → Bool → Vars → AnfExp → Prop where
  | loan {L J os x sc xs b} : resetHere J os x sc xs b = false →
      Loan D bs L J (retained os x sc xs b ++ baseOwners os x) xs b →
      Arm D bs L J os x sc xs b
  | release {L J os x xs b} : resetHere J os x false xs b = true →
      (∀ t, (tryInsertReuse t xs.length b).2 = false) →
      Control D bs L J (xs.filter (liveWithJps J (.build b)) ++ others os x) b →
      Arm D bs L J os x false xs b
  | spend {L J os x xs b} :
      resetHere J os x false xs b = true →
      (∀ t, (tryInsertReuse t xs.length b).2 = true) →
      (∀ t, Pending D bs L J (xs ++ others os x) t xs.length b (tryInsertReuse t xs.length b).1) →
      Arm D bs L J os x false xs b

/-- A pending shell can survive ordinary bindings, including recursive
calls. Both sides of a branch must discharge the same ticket. The owner
list follows the actual rewritten continuation, which mentions the ticket. -/
inductive Pending (D : Decls) (bs : Vars) :
    Labels → JoinEnv → Vars → Nat → Nat → AnfExp → AnfExp → Prop where
  | cancel {L J os t w b} : Control D bs L J os b →
      Pending D bs L J os t w b (.dropReuse t b)
  | spend {L J os t w x tag as b rep} : sameSlabClass w as.length = true →
      Accessible os bs as → Control D bs L J (x :: os.filter (keep J x b)) b →
      Pending D bs L J os t w (.letVal x (.ctorBox tag as) b rep)
        (.letVal x (.reuseCtor t tag as) b rep)
  | bind {L J os t w x r as b u rep} : Op r as →
      (∀ v, rhsTouchesVar v r = true → v ∈ os ∨ v ∈ bs) →
      Pending D bs L J (x :: os.filter (keep J x u)) t w b u →
      Pending D bs L J os t w (.letVal x r b rep) (.letVal x r u rep)
  | call {L J os t w x i as b u rep d} : D[i]? = some d → d.params.length = as.length →
      d.signature.returns = none → Accessible os bs as →
      Pending D bs L J (x :: os.filter (keep J x u)) t w b u →
      Pending D bs L J os t w (.letVal x (.directCall i as) b rep) (.letVal x (.directCall i as) u rep)
  | branch {L J os t w a l r l' r'} : (∀ v, atomTouchesVar v a = true → v ∈ os ∨ v ∈ bs) →
      Pending D bs L J os t w l l' → Pending D bs L J os t w r r' →
      Pending D bs L J os t w (.ifScalar a l r) (.ifScalar a l' r')
end

variable {L : Labels} {D : Decls} {J : JoinEnv} {js : Joins} {bs os xs ys : Vars}
  {seen out : BitSet} {n f g x : Nat} {b : AnfExp} {arms : List AnfAlt}

theorem fold_lt (xs : Vars) (m f : Nat) :
    xs.foldl max m < f ↔ m < f ∧ ∀ i ∈ xs, i < f := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.max_lt]; grind

mutual
theorem scan_more {seen out : BitSet} (b : AnfExp) (ok : scan b seen = some out) (i : Nat)
    (h : seen.contains i = true) : out.contains i = true := by
  cases b with
  | ret | tailCall | jmp => cases ok; exact h
  | dup _ b | drop _ b | dropReuse _ b => exact scan_more b ok i h
  | letVal x _ b _ =>
    simp only [scan,mark] at ok
    split at ok <;> try contradiction
    exact scan_more b (seen := seen.insert x) ok i (by simp [BitSet.contains_insert,h])
  | reset t x w xs b =>
    obtain ⟨_,m,u⟩ := Option.bind_eq_some_iff.mp ok
    exact scan_more b u i ((marks m).2.2 i (.inr h))
  | ifScalar _ l r =>
    obtain ⟨_,a,c⟩ := Option.bind_eq_some_iff.mp ok
    exact scan_more r c i (scan_more l a i h)
  | jp _ xs u b =>
    obtain ⟨_,a,c⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,m,a⟩ := Option.bind_eq_some_iff.mp a
    exact scan_more b c i (scan_more u a i ((marks m).2.2 i (.inr h)))
  | cases x as d =>
    obtain ⟨_,a,c⟩ := Option.bind_eq_some_iff.mp ok
    have p := arms_more as a i h
    cases d with
    | none => cases c; exact p
    | some b => exact scan_more b c i p

theorem arms_more {seen out : BitSet} (as : List AnfAlt) (ok : scanArms as seen = some out) (i : Nat)
    (h : seen.contains i = true) : out.contains i = true := by
  match as with
  | [] => cases ok; exact h
  | .mk _ _ xs b :: as =>
    obtain ⟨_,a,c⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,m,a⟩ := Option.bind_eq_some_iff.mp a
    exact arms_more as c i (scan_more b a i ((marks m).2.2 i (.inr h)))
end

structure Ready (js : Joins) (bs os : Vars) (s : BitSet) (f : Nat) : Prop where
  nd : os.Nodup
  bound : ∀ v, v ∈ os ∨ v ∈ bs ∨ v ∈ reserved js → s.contains v = true ∧ v < f

theorem Ready.new (h : Ready js bs os seen f) (miss : seen.contains x ≠ true) : New js os bs x :=
  ⟨fun u => miss (h.bound x (.inl u)).1,fun u => miss (h.bound x (.inr (.inl u))).1,
   fun u => miss (h.bound x (.inr (.inr u))).1⟩

theorem Ready.advance (h : Ready js bs os seen f) (le : f ≤ g)
    (more : ∀ i, seen.contains i = true → out.contains i = true) : Ready js bs os out g :=
  ⟨h.nd,fun i hi => ⟨more i (h.bound _ hi).1,Nat.lt_of_lt_of_le (h.bound _ hi).2 le⟩⟩

theorem Ready.bind (h : Ready js bs os seen f) (miss : seen.contains x ≠ true)
    (lt : x < f) (k : Nat → Bool) : Ready js bs (x :: os.filter k) (seen.insert x) f := by
  refine ⟨List.nodup_cons.mpr ⟨by simp [(h.new miss).1],h.nd.filter _⟩,?_⟩
  intro i hi
  by_cases e : i = x
  · subst i; exact ⟨by simp [BitSet.contains_insert],lt⟩
  have a := h.bound i (hi.imp_left (fun v => (List.mem_filter.mp ((List.mem_cons.mp v).resolve_left e)).1))
  exact ⟨by simp [BitSet.contains_insert,a.1],a.2⟩

theorem Ready.sub (h : Ready js bs os seen f) (sub : ∀ v ∈ xs, v ∈ os) (nd : xs.Nodup) :
    Ready js bs xs seen f := ⟨nd,fun v hv => h.bound v (hv.imp_left (sub v))⟩

theorem Ready.extend (h : Ready js bs os seen f) (m : markAll xs seen = some out)
    (lt : ∀ i ∈ xs, i < f) (ysub : ys.Sublist xs) :
    Ready js bs (ys ++ os) out f := by
  obtain ⟨nd,absent,add⟩ := marks m
  have sep (i) (hi : i ∈ ys) : i ∉ os :=
    (h.new (x := i) (by simp [absent i (ysub.subset hi)])).1
  refine ⟨List.nodup_append.mpr ⟨ysub.nodup nd,h.nd,?_⟩,?_⟩
  · intro a ha b hb e
    subst b
    exact sep a ha hb
  · intro i hi
    rw [List.mem_append,or_assoc] at hi
    rcases hi with v | v
    · exact ⟨add i (.inl (ysub.subset v)),lt i (ysub.subset v)⟩
    · exact ⟨add i (.inr (h.bound i v).1),(h.bound i v).2⟩

theorem Ready.join {os' : Vars} {js' : Joins} {i : Nat} {cap : Vars}
    (tr : Tracks L J js) (h : Ready js bs os seen f) (h' : Ready js bs os' seen f)
    (sub : ∀ v ∈ cap, v ∈ os)
    {L' : Labels} (next : Tracks L' (J.push i cap) js') : Ready js' bs os' seen f := by
  refine ⟨h'.nd,?_⟩
  intro v hv
  rcases hv with hv | hv | hv
  · exact h'.bound v (.inl hv)
  · exact h'.bound v (.inr (.inl hv))
  have a := (next.bits v).mpr hv
  change (J.captured.add cap).contains v = true at a
  rw [(additions tr.valid cap).2,tr.bits] at a
  exact h.bound v (a.imp (sub v) Or.inr)

theorem Ready.reindex {js' : Joins} (h : Ready js bs os seen f)
    (tr : Tracks L J js) {L' : Labels} (tr' : Tracks L' J js') : Ready js' bs os seen f :=
  ⟨h.nd,fun v hv => h.bound v (hv.imp_right (fun t => t.imp_right
    (fun m => (tr.bits v).mp ((tr'.bits v).mpr m))))⟩

theorem Ready.of_perm (h : Ready js bs os seen f) (perm : os.Perm xs) :
    Ready js bs xs seen f :=
  h.sub (fun _ a => perm.mem_iff.mpr a) (perm.nodup_iff.mp h.nd)

def headArm (D : Decls) (J : JoinEnv) (os : Vars) (x : Nat) (sc : Bool) (xs : Vars)
    (b : AnfExp) (n f : Nat) (facts : VarBits) : AnfExp × Nat :=
  let s := facts.remove xs
  if resetHere J os x sc xs b then
    let a := tryInsertReuse f xs.length b
    if a.2 then
      let r := bodyIn J D n s (xs ++ others os x) (f+1) a.1
      (.reset f x xs.length xs r.1,r.2)
    else
      let live := liveWithJps J (.build b)
      let r := bodyIn J D n s (xs.filter live ++ others os x) (f+1) b
      (.reset f x xs.length xs (.dropReuse f (prependDrops (xs.filter (not ∘ live)) r.1)),r.2)
  else
    let vs := retained os x sc xs b
    let r := bodyIn J D n s (vs ++ baseOwners os x) f b
    (vs.foldr AnfExp.dup r.1,r.2)

def armsIn (D : Decls) (J : JoinEnv) (os : Vars) (x n f : Nat) (facts : VarBits)
    (info : LiveInfo) (as : List AnfAlt) :=
  elabArmsLive false n (fun i => D[i]?) J facts x (os.contains x) (others os x) f info as

theorem retained_sub (os : Vars) (x : Nat) (sc : Bool) (xs : Vars) (b : AnfExp) :
    (retained os x sc xs b).Sublist xs := by
  unfold retained
  split
  · exact List.filter_sublist
  · simp

theorem head_eq {sc : Bool} {tag : UInt16}
    (nd : os.Nodup) (miss : ∀ v ∈ xs, v ∉ os)
    (D : Decls) (J : JoinEnv) (x n f : Nat) (facts : VarBits) (info : LiveInfo)
    (eq : info.first = LiveInfo.build b) :
    let a := headArm D J os x sc xs b n f facts
    let rest := armsIn D J os x n a.2 facts info.rest arms
    armsIn D J os x (n+1) f facts info (.mk tag sc xs b :: arms) =
      (.mk tag sc xs a.1 :: rest.1,rest.2) := by
  have hidden : (others os x).filter xs.contains = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v h
    exact miss v (List.contains_iff_mem.mp (List.mem_filter.mp h).2)
      (List.mem_filter.mp (List.mem_filter.mp h).1).1
  have outer : (others os x).filter (not ∘ xs.contains) = others os x := by
    apply List.filter_eq_self.mpr
    intro v h
    have ne : v ∉ xs := fun a => miss v a (List.mem_filter.mp h).1
    simp [ne]
  have base : (baseOwners os x).filter (fun v => !(retained os x sc xs b).contains v) =
      baseOwners os x := by
    apply List.filter_eq_self.mpr
    intro v h
    have ne : v ∉ retained os x sc xs b := fun a =>
      miss v ((retained_sub ..).subset a) ((base_perm nd x).mem_iff.mpr h)
    simp [ne]
  unfold baseOwners retained at base
  cases sc <;> simp only [armsIn,elabArmsLive,eq,headArm,resetHere,retained,baseOwners,
    bodyIn,List.partition_eq_filter_filter,hidden,outer,List.filter_nil,prependDrops,
    List.foldr_nil,Bool.not_true,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte] at base ⊢
  all_goals
    try rw [base]
    repeat' first | rfl | split

theorem head_supply (D : Decls) (J : JoinEnv) (os : Vars) (x : Nat) (sc : Bool)
    (xs : Vars) (b : AnfExp) (n f : Nat) (facts : VarBits) :
    f ≤ (headArm D J os x sc xs b n f facts).2 := by
  unfold headArm
  dsimp only
  split
  · split <;> exact Nat.le_trans (Nat.le_succ f) ((supply D n).1 ..)
  · exact (supply D n).1 ..

theorem splitFields (nd : xs.Nodup) (p : Nat → Bool) :
    xs.Perm (xs.filter (not ∘ p) ++ xs.filter p) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [List.count_append,singleCount nd,singleCount (nd.filter _),singleCount (nd.filter _)]
  cases h : p i <;> simp [h]

mutual
theorem Control.linear {L J os b js seen out f n} (src : Control D bs L J os b)
    (tr : Tracks L J js) (ready : Ready js bs os seen f)
    (clean : scan b seen = some out) (lim : maxVarExp b < f)
    (facts : VarBits) (depth : elabDepth b ≤ n) :
    Accept D js [] bs os b (bodyIn J D n facts os f b).1 := by
  cases n with
  | zero =>
    cases b <;> simp [elabDepth] at depth
    rename_i d
    cases d <;> simp [elabDepth] at depth
  | succ n =>
    cases src with
    | ret read => exact retStep ready.nd read _ _ _ _
    | tail hit len read =>
      apply tail_step hit len ready.nd read
      exact ⟨fun h => (Nat.lt_irrefl _) (ready.bound _ (.inl h)).2,
        fun h => (Nat.lt_irrefl _) (ready.bound _ (.inr (.inl h))).2,
        fun h => (Nat.lt_irrefl _) (ready.bound _ (.inr (.inr h))).2⟩
    | jmp hit arity pin read => exact jump_step tr hit arity ready.nd pin read n f facts D
    | @bind _ _ _ x r as b rep op read sub =>
      simp only [scan,mark] at clean
      split at clean <;> try contradiction
      rename_i miss
      have fresh := ready.new miss
      rw [elabDepth] at depth
      rw [maxVarExp,Nat.max_lt] at lim
      obtain ⟨more,eq⟩ := emitted J op fresh.1 D n f facts b rep
      rw [eq]
      apply letStep op ready.nd ⟨fresh.1,fresh.2.1⟩ fresh.2.2 read
      exact sub.linear tr (ready.bind miss lim.1 _) clean lim.2 more (by omega)
    | call hit len ordinary read sub =>
      simp only [scan,mark] at clean
      split at clean <;> try contradiction
      rename_i miss
      rw [elabDepth] at depth
      rw [maxVarExp,Nat.max_lt] at lim
      apply direct_step hit len ordinary ready.nd (ready.new miss) read
      exact fun more => sub.linear tr (ready.bind miss lim.1 _) clean lim.2 more (by omega)
    | @project _ _ _ x y i b rep read sub =>
      simp only [scan,mark] at clean
      split at clean <;> try contradiction
      rename_i miss
      rw [elabDepth] at depth
      rw [maxVarExp,Nat.max_lt] at lim
      apply project_step ready.nd (ready.new miss) read
      intro more ls present
      have fresh := (ready.bind miss lim.1 (keep J x b))
      have r : Ready js bs (projectedOwners J os x y b) (seen.insert x) f := by
        unfold projectedOwners
        split
        · exact fresh
        · exact fresh.sub (fun _ h => List.mem_cons_of_mem _ h) (ready.nd.filter _)
      apply sub.linear tr r clean lim.2 more (by omega)
      split
      · simp
      · simpa using present (by assumption)
    | @branch _ _ _ a l r read left right =>
      rw [scan,Option.bind_eq_some_iff] at clean
      obtain ⟨mid,hl,hr⟩ := clean
      rw [elabDepth] at depth
      rw [maxVarExp,Nat.max_lt] at lim
      let a1 := bodyIn J D n facts os f l
      let a2 := bodyIn J D n facts os a1.2 r
      change Accept _ _ _ _ _ _ (.ifScalar a a1.1 a2.1)
      intro zs perm ls k hk
      cases k with
      | zero => simp [height] at hk
      | succ k =>
        rw [height,Nat.succ_le_succ_iff,Nat.max_le] at hk
        rw [checkAt,checkStep]
        simp only [Bool.and_eq_true,decide_true]
        have more : f ≤ a1.2 := (supply D n).1 ..
        exact ⟨⟨⟨trivial,peek (fun v h => (read v h).imp_left perm.mem_iff.mpr)⟩,
          left.linear tr ready hl lim.1 facts (by omega) zs perm ls k hk.1⟩,
          right.linear tr (ready.advance more (scan_more l hl)) hr
            (Nat.lt_of_lt_of_le lim.2 more) facts (by omega) zs perm ls k hk.2⟩
    | @jp _ _ _ i xs u b unused left right =>
      rw [scan,Option.bind_eq_some_iff] at clean
      obtain ⟨mid,h,hr⟩ := clean
      obtain ⟨s,m,hl⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨nd,absent,add⟩ := marks m
      rw [elabDepth] at depth
      rw [maxVarExp,fold_lt,Nat.max_lt] at lim
      have fr (v) (hv : v ∈ xs) := ready.new (x := v) (by simp [absent _ hv])
      let cap := captures J os xs u
      have sub (v) (hv : v ∈ cap) := (List.mem_filter.mp hv).1
      apply join_step tr unused nd fr
      · intro js' tr' more
        have ext := ready.extend m lim.2 (List.Sublist.refl xs)
        have ext' := ready.advance (Nat.le_refl _) (fun i hi => add i (.inr hi))
        have start : Ready js bs (xs ++ cap) s f :=
          ext.sub (by simp only [List.mem_append]; exact fun v h => h.imp_right (sub v))
            ((List.Sublist.refl xs |>.append (List.filter_sublist (l := os))).nodup ext.nd)
        apply left.linear tr' _ hl lim.1.1 more (by omega)
        unfold inside at tr'
        split at tr'
        · exact Ready.join tr ext' start sub tr'
        · exact start.reindex tr tr'
      · intro js' tr' g ge
        have start := ready.advance ge (fun i hi => scan_more u hl i (add i (.inr hi)))
        exact right.linear tr' (Ready.join tr start start sub tr') hr
          (Nat.lt_of_lt_of_le lim.1.2 ge) facts (by omega)
    | @cases _ _ _ x as d read alts fallback =>
      rw [scan,Option.bind_eq_some_iff] at clean
      obtain ⟨mid,ha,hd⟩ := clean
      rw [elabDepth.eq_def,Nat.succ_le_succ_iff,Nat.max_le] at depth
      rw [maxVarExp.eq_def,Nat.max_lt,Nat.max_lt] at lim
      let a := armsIn D J os x n f facts (.buildArms as) as
      have more : f ≤ a.2 := (supply D n).2 ..
      have aa := alts.linear tr ready ha lim.2.1 facts (n := n) depth.1
        (.buildArms as) rfl
      intro zs perm ls k hk
      have input : Ctx.peek {owned := zs,borrowed := bs,loans := ls} (.var x) = true :=
        decide_eq_true (read.imp_left perm.mem_iff.mpr)
      cases d with
      | none =>
        change height (.cases x a.1 none) ≤ k at hk
        change checkAt D k js _ _ (.cases x a.1 none) = true
        cases k with
        | zero => simp [height] at hk
        | succ k =>
          rw [height,Nat.succ_le_succ_iff,Nat.max_le] at hk
          simp only [checkAt,checkStep,Bool.and_eq_true,decide_true]
          exact ⟨⟨⟨trivial,input⟩,aa _ perm ls false k hk.1⟩,rfl⟩
      | some b =>
        let d1 := bodyIn J D n facts os a.2 b
        change height (.cases x a.1 (some d1.1)) ≤ k at hk
        change checkAt D k js _ _ (.cases x a.1 (some d1.1)) = true
        cases k with
        | zero => simp [height] at hk
        | succ k =>
          rw [height,Nat.succ_le_succ_iff,Nat.max_le] at hk
          simp only [checkAt,checkStep,Bool.and_eq_true,decide_true]
          exact ⟨⟨⟨trivial,input⟩,aa _ perm ls true k hk.1⟩,
            (fallback b rfl).linear tr (ready.advance more (arms_more as ha)) hd
              (Nat.lt_of_lt_of_le lim.2.2 more) facts depth.2 zs perm [] k hk.2⟩

termination_by 4*n + 0
decreasing_by all_goals omega

theorem Loan.linear {L J os ls b js seen out f n} (src : Loan D bs L J os ls b)
    (tr : Tracks L J js) (ready : Ready js bs os seen f)
    (clean : scan b seen = some out) (lim : maxVarExp b < f)
    (facts : VarBits) (depth : elabDepth b ≤ n) {loans : Vars} (sub : ls ⊆ loans) :
    WithLoans D js bs os loans b (bodyIn J D n facts os f b).1 := by
  cases src with
  | body t => exact fun zs perm => t.linear tr ready clean lim facts depth zs perm loans
  | @consume _ _ _ _ x r as b rep op disjoint read soon cont =>
    simp only [scan,mark] at clean
    split at clean <;> try contradiction
    rename_i miss
    rw [maxVarExp,Nat.max_lt] at lim
    rw [elabDepth] at depth
    cases n with
    | zero => omega
    | succ n =>
      have fresh := ready.new miss
      obtain ⟨more,eq⟩ := emitted J op fresh.1 D n f facts b rep
      rw [eq]
      apply loanStep op ready.nd ⟨fresh.1,fresh.2.1⟩ fresh.2.2 disjoint _ soon
      · exact cont.linear tr (ready.bind miss lim.1 _) clean lim.2 more (by omega)
      · exact fun i hi => (read i hi).imp_right (fun t =>
          t.imp_right (fun u => ⟨u.1,sub u.2⟩))
  | field mem miss =>
    cases n
    · contradiction
    · exact return_loan D js J bs _ f facts (sub mem) miss

termination_by 4*n + 1
decreasing_by all_goals omega

theorem Branches.linear {L J os x arms js seen out f n} (src : Branches D bs L J os x arms)
    (tr : Tracks L J js) (ready : Ready js bs os seen f)
    (clean : scanArms arms seen = some out) (lim : maxVarAlts arms < f)
    (facts : VarBits) (depth : armsDepth arms ≤ n) (info : LiveInfo)
    (eq : info.children = (LiveInfo.buildArms arms).children) :
    ∀ zs : Vars, zs.Perm os → ∀ ls has k, altHeight (armsIn D J os x n f facts info arms).1 ≤ k →
      checkAlts (checkAt D k) js {owned := zs,borrowed := bs,loans := ls} x has arms
        (armsIn D J os x n f facts info arms).1 = true := by
  cases src with
  | nil => intros; cases n <;> rfl
  | @cons _ _ _ _ tag sc xs b rest head tail =>
    rw [scanArms,Option.bind_eq_some_iff] at clean
    obtain ⟨mid,h,hr⟩ := clean
    obtain ⟨s,m,hl⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨nd,absent,add⟩ := marks m
    rw [maxVarAlts,fold_lt,Nat.max_lt] at lim
    rw [armsDepth] at depth
    cases n with
    | zero => omega
    | succ n =>
      let a := headArm D J os x sc xs b n f facts
      have more : f ≤ a.2 := head_supply ..
      have first : info.first = LiveInfo.build b := by rw [LiveInfo.first,eq]; rfl
      have later : info.rest.children = (LiveInfo.buildArms rest).children := by rw [LiveInfo.rest,eq]; rfl
      have miss (v) (hv : v ∈ xs) := (ready.new (x := v) (by simp [absent v hv])).1
      intro zs perm ls has k hk
      rw [head_eq ready.nd miss D J x n f facts info first] at hk ⊢
      rw [altHeight,Nat.max_le] at hk
      rw [checkAlts,Bool.and_eq_true,Bool.and_eq_true]
      exact ⟨⟨decide_eq_true ⟨rfl,rfl,rfl⟩,
        head.linear tr ready m hl lim.2 lim.1.1 facts (by omega) perm hk.1⟩,
        tail.linear tr (ready.advance more (fun i hi => scan_more b hl i (add i (.inr hi)))) hr
          (Nat.lt_of_lt_of_le lim.1.2 more) facts (by omega) info.rest later zs perm ls has k hk.2⟩

termination_by 4*n + 3
decreasing_by all_goals omega

theorem Pending.linear {L J os t w b u js seen out f n} (src : Pending D bs L J os t w b u)
    (tr : Tracks L J js) (ready : Ready js bs os seen f)
    (clean : scan b seen = some out) (lim : maxVarExp b < f)
    (facts : VarBits) (depth : elabDepth b + 1 ≤ n) :
    Accept D js [(t,w)] bs os b (bodyIn J D n facts os f u).1 := by
  cases n with
  | zero => omega
  | succ n =>
    cases src with
    | cancel sub =>
      apply cancel_step
      exact sub.linear tr ready clean lim facts (by omega)
    | spend fit read sub =>
      simp only [scan,mark] at clean
      split at clean <;> try contradiction
      rename_i miss
      rw [elabDepth] at depth
      rw [maxVarExp,Nat.max_lt] at lim
      apply rebuild_step ready.nd (ready.new miss) read fit
      exact fun more => sub.linear tr (ready.bind miss lim.1 _) clean lim.2 more (by omega)
    | @bind _ _ _ _ _ x r as b u rep op read sub =>
      simp only [scan,mark] at clean
      split at clean <;> try contradiction
      rename_i miss
      have fresh := ready.new miss
      rw [elabDepth] at depth
      rw [maxVarExp,Nat.max_lt] at lim
      obtain ⟨more,eq⟩ := emitted J op fresh.1 D n f facts u rep
      rw [eq]
      apply letStep op ready.nd ⟨fresh.1,fresh.2.1⟩ fresh.2.2 read
      exact sub.linear tr (ready.bind miss lim.1 _) clean lim.2 more (by omega)
    | call hit len ordinary read sub =>
      simp only [scan,mark] at clean
      split at clean <;> try contradiction
      rename_i miss
      rw [elabDepth] at depth
      rw [maxVarExp,Nat.max_lt] at lim
      apply direct_step hit len ordinary ready.nd (ready.new miss) read
      exact fun more => sub.linear tr (ready.bind miss lim.1 _) clean lim.2 more (by omega)
    | @branch _ _ _ _ _ a l r l' r' read left right =>
      rw [scan,Option.bind_eq_some_iff] at clean
      obtain ⟨mid,hl,hr⟩ := clean
      rw [elabDepth] at depth
      rw [maxVarExp,Nat.max_lt] at lim
      let a1 := bodyIn J D n facts os f l'
      let a2 := bodyIn J D n facts os a1.2 r'
      change Accept _ _ _ _ _ _ (.ifScalar a a1.1 a2.1)
      intro zs perm ls k hk
      cases k with
      | zero => simp [height] at hk
      | succ k =>
        rw [height,Nat.succ_le_succ_iff,Nat.max_le] at hk
        rw [checkAt,checkStep]
        simp only [Bool.and_eq_true,decide_true]
        have more : f ≤ a1.2 := (supply D n).1 ..
        exact ⟨⟨⟨trivial,peek (fun v h => (read v h).imp_left perm.mem_iff.mpr)⟩,
          left.linear tr ready hl lim.1 facts (by omega) zs perm ls k hk.1⟩,
          right.linear tr (ready.advance more (scan_more l hl)) hr
            (Nat.lt_of_lt_of_le lim.2 more) facts (by omega) zs perm ls k hk.2⟩
termination_by 4*n + 1
decreasing_by all_goals omega

theorem Arm.linear {L J os x sc xs b js seen mid out f n} (src : Arm D bs L J os x sc xs b)
    (tr : Tracks L J js) (ready : Ready js bs os seen f) (m : markAll xs seen = some mid)
    (clean : scan b mid = some out) (lt : ∀ i ∈ xs, i < f) (lim : maxVarExp b < f)
    (facts : VarBits) (depth : elabDepth b + 1 ≤ n) {zs : Vars} (perm : zs.Perm os)
    {ls : Vars} {k : Nat} (hk : height (headArm D J os x sc xs b n f facts).1 ≤ k) :
    checkArm (checkAt D k) js {owned := zs,borrowed := bs,loans := ls} x sc xs b
      (headArm D J os x sc xs b n f facts).1 = true := by
  obtain ⟨nd,absent,add⟩ := marks m
  have fr : Ctx.fresh {owned := zs,borrowed := bs,loans := ls} js xs = true := by
    rw [Ctx.fresh,decide_eq_true_eq]
    refine ⟨nd,fun v hv => ?_⟩
    rw [perm.mem_iff]
    exact ready.new (by simp [absent _ hv])
  have outer := ready.sub (xs := others os x) (fun v h => (List.mem_filter.mp h).1) (ready.nd.filter _)
  cases src with
  | @loan _ _ _ _ sc xs b miss next =>
    simp only [headArm,miss,Bool.false_eq_true,↓reduceIte] at hk ⊢
    have sub := retained_sub os x sc xs b
    have ext := (ready.of_perm (base_perm ready.nd x)).extend m lt sub
    have body := next.linear tr ext clean lim (facts.remove xs) (n := n) (by omega)
      (loans := xs.reverse) (by simp)
    apply loan_ok fr
    exact retain_fields (fun i hi => List.mem_reverse.mpr (sub.subset hi)) body _ (perm.trans (base_perm ready.nd x)) k hk
  | @release _ _ _ _ xs b reset no next =>
    have hx : x ∈ os := by simp [resetHere] at reset; grind
    simp only [headArm,reset,no,↓reduceIte,Bool.false_eq_true] at hk ⊢
    rw [height] at hk
    apply reset_ok ready.nd hx perm fr _ (Nat.le_of_succ_le hk)
    let live := liveWithJps J (.build b)
    have ext := outer.extend m lt (List.filter_sublist (p := live))
    have body := next.linear tr (ext.advance (Nat.le_succ f) (fun _ h => h)) clean (by omega)
      (facts.remove xs) (n := n) (by omega)
    apply cancel_step
    intro ws pw
    exact drops _ body ws (pw.trans (by rw [← List.append_assoc]; exact (splitFields nd live).append_right _))
  | @spend _ _ _ _ xs b reset hit next =>
    have hx : x ∈ os := by simp [resetHere] at reset; grind
    simp only [headArm,reset,hit,↓reduceIte] at hk ⊢
    rw [height] at hk
    apply reset_ok ready.nd hx perm fr _ (Nat.le_of_succ_le hk)
    have ext := outer.extend m lt (List.Sublist.refl xs)
    exact (next f).linear tr (ext.advance (Nat.le_succ f) (fun _ h => h)) clean (by omega)
      (facts.remove xs) depth
termination_by 4*n + 2
decreasing_by all_goals omega

end

theorem Arm.reuse {y : Nat} {tag : UInt16} {as : List AnfAtom} {rep : SlotRep}
    (reset : resetHere J os x false xs (.letVal y (.ctorBox tag as) b rep) = true)
    (fit : sameSlabClass xs.length as.length = true) (read : Accessible (xs ++ others os x) bs as)
    (next : Control D bs L J (y :: (xs ++ others os x).filter (keep J y b)) b) :
    Arm D bs L J os x false xs (.letVal y (.ctorBox tag as) b rep) := by
  apply Arm.spend reset
  · simp [tryInsertReuse,fit]
  · intro t
    simp only [tryInsertReuse,fit,↓reduceIte]
    exact .spend fit read next

def Structured (D : Decls) (d : AnfFunDecl) :=
  Control D (formal d.params).borrowed [] {} (formal d.params).owned d.body

theorem Structured.check {d : AnfFunDecl} (src : Structured D d)
    (clean : NoShadowDecl d = true) : checkDecl D d (perceusCompileDecl D d) = true := by
  obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp clean
  obtain ⟨seen,hs,hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nd,_,mark⟩ := marks hs
  obtain ⟨eq,sub⟩ := ownerFilter d.params
  let f := max d.nextFreshId (maxVarDecl d + 1)
  have lt : maxVarDecl d < f := Nat.lt_of_succ_le (Nat.le_max_right ..)
  obtain ⟨lim,small⟩ := (fold_lt _ _ _).mp lt
  have ready : Ready [] (formal d.params).borrowed (formal d.params).owned seen f := by
    refine ⟨eq.symm ▸ sub.nodup nd,fun i hi => ?_⟩
    have mem := (formalNames d.params i).mpr (by simpa [reserved] using hi)
    exact ⟨mark i (.inl mem),small i mem⟩
  rw [checkDecl,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨rfl,rfl,nd⟩,?_⟩
  unfold perceusCompileDecl compileDeclWith
  unfold Structured at src
  rw [formalPlain d.params]
  rw [← eq] at src ready ⊢
  exact Control.linear src Tracks.empty ready hb lim _ (Nat.le_max_right _ _)
    _ (.refl _) [] _ (Nat.le_refl _)

theorem structured_sound {m : AnfModule} {args : List PureVal} {v : PureVal} {k : Nat}
    (src : ∀ d ∈ m.funcs, Structured m.funcs d) (clean : ∀ d ∈ m.funcs, NoShadowDecl d = true)
    (run : evalPureModule k m args = some v) : Sound m args v :=
  table_sound (fun d h => (src d h).check (clean d h)) run

theorem freshen_control {m : AnfModule} {args : List PureVal} {v : PureVal} {k : Nat}
    (src : ∀ d ∈ (freshenModule m).funcs, Structured (freshenModule m).funcs d)
    (run : evalPureModule k m args = some v) : Sound (freshenModule m) args v :=
  structured_sound src (freshenModule_noShadow m) (by rwa [freshenModule_evalPure_eq])

namespace DefaultArm

def source : AnfModule :=
  ⟨[{name := "tagOrDefault", params := [(0,.borrowed)],
     body := .cases 0 [.mk 3 false [1] (.ret (.var 1))] (some (.ret (.scalar 42)))}],0⟩

theorem structured : ∀ d ∈ source.funcs, Structured source.funcs d := by
  intro d h
  obtain rfl := List.mem_singleton.mp h
  refine .cases (.inr (by simp [formal])) (.cons (.loan rfl (.field (by simp) (by decide))) .nil) ?_
  rintro b hb
  cases hb
  exact .ret (by simp [atomTouchesVar])

local macro "#tooth " id:ident " : " t:term " := " prf:term : command =>
  `(theorem $id : $t := $prf)

/- Previously both live non-constructor cells faulted at the boxed test.
An invalid cell must still fault. Also exercise the field loan on a hit. -/
#tooth tooth_nonconstructor :
    let rc := perceusCompileModule source
    evalPureModule 4 source [.array []] = some (.scalar 42) ∧
    evalPureModule 4 source [.pap 0 1 []] = some (.scalar 42) ∧
    evalRcModule 16 rc [.array []] = .ok (.scalar 42,{cells := #[.free],freshAllocs := 1,freeCount := 1}) ∧
    evalRcModule 16 rc [.pap 0 1 []] = .ok (.scalar 42,{cells := #[.free],freshAllocs := 1,freeCount := 1}) ∧
    evalRcModule 16 rc [.ctor 3 [.scalar 7]] = .ok (.scalar 7,{cells := #[.free],freshAllocs := 1,freeCount := 1}) ∧
    findMatchingRcAlt {} (.ptr 0) [.mk 3 false [1] (.ret (.var 1))] = .error (.useAfterFree 0) ∧
    findMatchingRcAlt {cells := #[.live 0 (.array [])]} (.ptr 0)
      [.mk 3 false [1] (.ret (.var 1))] = .error (.zeroRefCount 0) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end DefaultArm
end Sinter.Perceus.Production
