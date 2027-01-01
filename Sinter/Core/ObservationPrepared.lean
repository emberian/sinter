-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationRuns

/-!
# Preparing observations of adjacent runs

The last consumer seeds its fold with the size of the compressed array.
A single traversal can compute the action on an arbitrary seed, count
the runs, and finally apply that action to the count. A family of queries
with different stopping points can share the traversal itself.

All generators are pure. Repeated values within a bucket have no effect,
including on the comparison with the next bucket. Different buckets can
themselves have equal values.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation.Prepared

def step {S : Type} (f : S → Nat → S) (p : Nat × S) (v : Nat) : Nat × S :=
  if p.1 = v then (v,p.2) else (v,f p.2 v)

def runs {S : Type} (f : S → Nat → S) (z : S) : List Nat → S
  | [] => z
  | v :: vs => (vs.foldl (step f) (v,f z v)).2

theorem transport {S : Type} (f : S → Nat → S) (z : S) (xs : Array Nat) :
    (Runs.compress xs).foldl f z = runs f z xs.toList := by
  let q := fun (p : Nat × Array Nat) => (p.1,p.2.toList.foldl f z)
  have eq (a : Nat × Array Nat) (b : Nat) : step f (q a) b = q (Runs.advance a b) := by
    simp only [step,Runs.advance,q]
    split <;> simp
  rcases xs with ⟨_|⟨x,xs⟩⟩
  · rfl
  rw [Runs.compress, dite_eq_left (by simp)]
  dsimp only
  rw [← Array.foldl_toList, Runs.foldTail]
  exact (congrArg Prod.snd (List.foldl_hom q (l := xs) (init := (x,#[x])) eq)).symm

def scan {S : Type} (f : S → Nat → S) (gen : Nat → Nat) :
    Nat → Nat → Nat → S → S
  | 0, _, _, a => a
  | k+1,i,last,a =>
    let v := gen i
    scan f gen k (i+1) v (if last = v then a else f a v)

theorem scanEq {S : Type} (f : S → Nat → S) (g : Nat → Nat) (k i last : Nat) (a : S) :
    scan f g k i last a = (((List.range' i k).map g).foldl (step f) (last,a)).2 := by
  induction k generalizing last a i with
  | zero => rfl
  | succ k ih =>
    rw [scan,ih,List.range'_succ,List.map_cons,List.foldl_cons]
    simp only [step]
    split <;> rfl

def stream {S : Type} (f : S → Nat → S) (gen : Nat → Nat) (n : Nat) (z : S) : S :=
  match n with
  | 0 => z
  | k+1 => let v := gen 0; scan f gen k 1 v (f z v)

/-- Follow the range builder in order. No intermediate random-access
    indexing lemma is needed to recover the traversal. -/
private theorem rangeList (n : Nat) : (Array.range n).toList = List.range n := by
  have aux (k : Nat) (xs : Array Nat) (h : k ≤ n) :
      (Array.ofFn.go (fun i : Fin n => i.val) xs k h).toList =
        xs.toList ++ List.range' (n-k) k := by
    induction k generalizing xs with
    | zero => simp [Array.ofFn.go]
    | succ k ih =>
      rw [Array.ofFn.go, ih, Array.toList_push, List.append_assoc, List.range'_succ]
      have h₁ : n - (k + 1) = n - k - 1 := (Nat.sub_sub _ _ _).symm
      have h₂ : n - k - 1 + 1 = n - k := Nat.sub_add_cancel (Nat.sub_pos_of_lt h)
      rw [h₁, h₂]
      rfl
  rw [Array.range, Array.ofFn, aux, Nat.sub_self]
  exact List.range_eq_range'.symm

theorem streamEq {S : Type} (f : S → Nat → S) (g : Nat → Nat) (n : Nat) (a : S) :
    stream f g n a = (Runs.compress ((Array.range n).map g)).foldl f a := by
  rw [transport, Array.toList_map, rangeList, List.range_eq_range']
  cases n with
  | zero => rfl
  | succ k => simp only [stream,scanEq,List.range'_succ,List.map_cons,runs]

def count (k _ : Nat) := k+1

theorem countEq (xs : Array Nat) : xs.foldl count 0 = xs.size := by
  rw [← Array.foldl_toList]
  have aux (l : List Nat) (n : Nat) : l.foldl count n = n + l.length := by
    induction l generalizing n with
    | nil => rfl
    | cons x l ih => simp only [List.foldl_cons,ih,count,List.length_cons,Nat.succ_add]; rfl
  simp [aux]

/-- Run count, slope and intercept. The latter two act on a later seed. -/
abbrev Action := Nat × Nat × Nat
def roll (b m h v : Nat) := (h*b+v)%m
def push (b m : Nat) (s : Action) (v : Nat) : Action :=
  (s.1+1,s.2.1*b%m,roll b m s.2.2 v)
def read (m : Nat) (s : Action) (h : Nat) := (h*s.2.1+s.2.2)%m

theorem readPush (b m : Nat) (s : Action) (v h : Nat) :
    read m (push b m s v) h = roll b m (read m s h) v := by
  rcases s with ⟨n,a,c⟩
  simp only [read,push,roll]
  rw [Nat.add_mod_mod, Nat.add_mod (h*(a*b%m)), Nat.mul_mod_mod, ← Nat.add_mod,
      Nat.add_mod ((h*a+c)%m*b), Nat.mod_mul_mod, ← Nat.add_mod, Nat.add_mul,
      Nat.mul_assoc, Nat.add_assoc]

theorem action (b m : Nat) (xs : Array Nat) :
    let a := xs.foldl (push b m) (0,1,0)
    a.1 = xs.size ∧ ∀ h, read m a h = xs.foldl (roll b m) h % m := by
  dsimp only
  constructor
  · rw [← Array.foldl_toList, ← countEq xs, ← Array.foldl_toList]
    exact (List.foldl_hom (fun s : Action => s.1) (g₁ := push b m) (g₂ := count)
      (init := (0,1,0)) (l := xs.toList) (by intros; rfl)).symm
  intro h
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have aux (l : List Nat) (s : Action) : read m (l.foldl (push b m) s) h = l.foldl (roll b m) (read m s h) := by
    induction l generalizing s with
    | nil => rfl
    | cons x l ih => simp only [List.foldl_cons,ih,readPush]
  rw [aux]
  have reduce (l : List Nat) (z : Nat) : l.foldl (roll b m) (z%m) = l.foldl (roll b m) z % m := by
    induction l generalizing z with
    | nil => rfl
    | cons x l ih =>
      rw [List.foldl_cons,List.foldl_cons,← ih]
      simp only [roll,Nat.mod_mod,Nat.add_mod (z%m*b),Nat.mod_mul_mod]
      rw [← Nat.add_mod]
  simpa [read] using reduce xs.toList h

/-- For empty input the supplied seed is itself zero. -/
theorem seeded (b m : Nat) (ys : Array Nat) :
    ys.foldl (roll b m) ys.size % m = ys.foldl (roll b m) ys.size := by
  rw [← Array.foldl_toList, Array.size_eq_length_toList]
  have result (l : List Nat) (h : Nat) :
      l.foldl (roll b m) (h%m) % m = l.foldl (roll b m) (h%m) := by
    induction l generalizing h with
    | nil => exact Nat.mod_mod _ _
    | cons x l ih => exact ih (h%m*b + x)
  cases ys.toList with
  | nil => exact Nat.zero_mod _
  | cons x l => exact result l ((x::l).length*b+x)

def one (b m : Nat) (g : Nat → Nat) (n : Nat) : Nat :=
  let a := stream (push b m) g n (0,1,0)
  read m a a.1

def spec (b m : Nat) (g : Nat → Nat) (n : Nat) : Nat :=
  let ys := Runs.compress ((Array.range n).map g)
  ys.foldl (roll b m) ys.size

theorem one_eq (b m : Nat) (g : Nat → Nat) (n : Nat) :
    spec b m g n = one b m g n := by
  unfold one spec
  rw [streamEq]
  let ys := Runs.compress ((Array.range n).map g)
  have h := action b m ys
  exact ((h.2 _).trans (by rw [h.1]; exact seeded b m ys)).symm

/-! ## Omitting repeated indices -/

def prefixState {S : Type} (f : S → Nat → S) (g : Nat → Nat) (z : S) (n : Nat) :=
  ((List.range' 1 n).map g).foldl (step f) (g 0, f z (g 0))

theorem prefixSucc {S : Type} (f : S → Nat → S) (g : Nat → Nat) (z : S) (n : Nat) :
    prefixState f g z (n+1) = step f (prefixState f g z n) (g (n+1)) := by
  simp [prefixState,List.range'_1_concat,Nat.add_comm 1]

theorem last {S : Type} (f : S → Nat → S) (g : Nat → Nat) (z : S) (n : Nat) :
    (prefixState f g z n).1 = g n := by
  cases n with
  | zero => rfl
  | succ n => rw [prefixSucc]; unfold step; split <;> rfl

theorem streamPrefix {S : Type} (f : S → Nat → S) (g : Nat → Nat) (z : S) (n : Nat) :
    stream f g (n+1) z = (prefixState f g z n).2 := by
  exact scanEq _ _ n 1 (g 0) _

/-- A schedule may repeat an index any number of times. It cannot
    skip ahead, go backwards, or start midway through the generator. -/
def UnitSteps (h : Nat → Nat) : Prop :=
  h 0 = 0 ∧ ∀ i, h (i+1) = h i ∨ h (i+1) = h i + 1

theorem UnitSteps.comp {h k : Nat → Nat} (a : UnitSteps h) (b : UnitSteps k) :
    UnitSteps (fun i => h (k i)) := by
  refine ⟨(congrArg h b.1).trans a.1, ?_⟩
  intro i
  rcases b.2 i with eq | eq
  · exact .inl (congrArg h eq)
  · simp only [eq]
    exact a.2 (k i)

/-- Preserve the last value as well as the fold state. A later
    observation can resume at the next index without emitting a
    duplicate run across the boundary. -/
theorem stutterPrefix {S : Type} (f : S → Nat → S) (g : Nat → Nat) (z : S)
    {h : Nat → Nat} (ok : UnitSteps h) (k : Nat) :
    prefixState f (fun i => g (h i)) z k = prefixState f g z (h k) := by
  induction k with
  | zero => simp [prefixState, ok.1]
  | succ k ih =>
    rw [prefixSucc, ih]
    rcases ok.2 k with eq | eq
    · rw [eq]
      simp only [step, last, ite_true]
      exact Prod.ext (by simp [last]) rfl
    · rw [eq, prefixSucc]

theorem UnitSteps.div (w : Nat) : UnitSteps (fun i => i/w) := by
  refine ⟨Nat.zero_div _, ?_⟩
  intro k
  have lo : k/w ≤ (k+1)/w := Nat.div_le_div_right (Nat.le_succ k)
  have hi : (k+1)/w ≤ k/w+1 := by
    by_cases hw : w = 0
    · simp [hw]
    rw [← Nat.add_div_right _ (Nat.pos_of_ne_zero hw)]
    exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.pos_of_ne_zero hw) k)
  rcases Nat.le_or_eq_of_le_succ hi with h | h
  · exact .inl (Nat.le_antisymm h lo)
  · exact .inr h

theorem quotient {S : Type} (f : S → Nat → S) (g : Nat → Nat) (z : S) (w k : Nat) :
    prefixState f (fun i => g (i/w)) z k = prefixState f g z (k/w) :=
  stutterPrefix f g z (UnitSteps.div w) k

theorem stutter_eq (b m : Nat) (g : Nat → Nat) {h : Nat → Nat} (ok : UnitSteps h) (k : Nat) :
    spec b m (fun i => g (h i)) (k+1) = one b m g (h k+1) := by
  rw [one_eq]
  simp only [one, streamPrefix, stutterPrefix _ _ _ ok]

/-- Nat division by zero gives a constant index. -/
def bucketCount (n w : Nat) : Nat :=
  match n with
  | 0 => 0
  | k+1 => k/w+1

theorem bucket_eq (b m : Nat) (g : Nat → Nat) (n w : Nat) :
    spec b m (fun i => g (i/w)) n = one b m g (bucketCount n w) := by
  cases n with
  | zero => rw [one_eq]; rfl
  | succ k => exact stutter_eq b m g (UnitSteps.div w) k

theorem bucketCount_bound (n w u l : Nat) (hu : n ≤ u) (hl : l ≤ w) (pos : 0 < l) :
    bucketCount n w ≤ bucketCount u l := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    cases u with
    | zero => contradiction
    | succ u =>
      apply Nat.succ_le_succ
      exact Nat.le_trans (Nat.div_le_div_right (Nat.le_of_succ_le_succ hu))
        (Nat.div_le_div_left hl pos)

/-! ## One traversal for every stopping point -/

variable {S R : Type}

/-- The arrays contain final answers only. The running state never
    escapes to the bank. -/
private def fill (next : S → Nat → S) (answer : S → R) :
    Nat → Nat → S → Array R → Array R
  | 0, _, _, xs => xs
  | k+1, i, s, xs =>
    let t := next s i
    fill next answer k (i+1) t (xs.push (answer t))

/-- Column zero corresponds to no steps. The step index is zero based. -/
def prefixes (next : S → Nat → S) (answer : S → R) (start : S)
    (bound : Nat) : Array R :=
  fill next answer bound 0 start ((Array.emptyWithCapacity (bound+1)).push (answer start))

private def Covers (want : Nat → R) (k : Nat) (xs : Array R) :=
  xs.size = k+1 ∧ ∀ i, i ≤ k → xs[i]? = some (want i)

private theorem Covers.push {want : Nat → R} {k : Nat} {xs : Array R}
    (h : Covers want k xs) : Covers want (k+1) (xs.push (want (k+1))) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i hi
  rcases Nat.le_or_eq_of_le_succ hi with lt | eq
  · have valid : i < xs.size := by rw [h.1]; exact Nat.lt_succ_of_le lt
    rw [Array.getElem?_push_lt valid, ← Array.getElem?_eq_getElem valid]
    exact h.2 i lt
  · subst i
    have same := Array.getElem?_push_size (xs := xs) (x := want (k+1))
    rw [h.1] at same
    exact same

/-- A step equation suffices for the entire table. No per-entry
    certificates or comparisons with the original program are needed. -/
theorem prefixes_eq (next : S → Nat → S) (answer : S → R) (state : Nat → S)
    (law : ∀ i, next (state i) i = state (i+1)) (bound : Nat) :
    let xs := prefixes next answer (state 0) bound
    xs.size = bound+1 ∧ ∀ i, i ≤ bound → xs[i]? = some (answer (state i)) := by
  let want := fun i => answer (state i)
  have aux (k i : Nat) (xs : Array R) (h : Covers want i xs) :
      Covers want (i+k) (fill next answer k i (state i) xs) := by
    induction k generalizing i xs with
    | zero => exact h
    | succ k ih =>
      rw [fill, law, ← Nat.add_assoc i k 1, Nat.add_right_comm i k 1]
      exact ih _ _ h.push
  have init : Covers want 0 ((Array.emptyWithCapacity (bound+1)).push (answer (state 0))) := by
    refine ⟨rfl,?_⟩
    intro i h
    rw [Nat.eq_zero_of_le_zero h]
    rfl
  have out := aux bound 0 _ init
  rw [Nat.zero_add] at out
  exact out

private def update (b m : Nat) (g : Nat → Nat) (s : Nat × Action) (i : Nat) :=
  let v := g i
  if i == 0 then (v,push b m s.2 v) else step (push b m) s v

private def answer (m : Nat) (s : Nat × Action) := read m s.2 s.2.1

def row (b m : Nat) (g : Nat → Nat) (bound : Nat) : Array Nat :=
  prefixes (update b m g) (answer m) (0,(0,1,0)) bound

theorem row_eq (b m : Nat) (g : Nat → Nat) (bound : Nat) :
    (row b m g bound).size = bound+1 ∧
      ∀ i, i ≤ bound → (row b m g bound)[i]? = some (one b m g i) := by
  let state : Nat → Nat × Action
    | 0 => (0,(0,1,0))
    | k+1 => prefixState (push b m) g (0,1,0) k
  have law (i : Nat) : update b m g (state i) i = state (i+1) := by
    cases i with
    | zero => rfl
    | succ i => exact (prefixSucc (push b m) g (0,1,0) i).symm
  have ok := prefixes_eq _ (answer m) state law bound
  refine ⟨ok.1,?_⟩
  intro i hi
  apply (ok.2 i hi).trans
  cases i with
  | zero => rfl
  | succ i => simp only [one, streamPrefix, state, answer]

/-- The same traversal builds the rows without an intermediate array
    of row indices. Each row is a separate traversal of its generator. -/
def bank (b m : Nat) (family : Nat → Nat → Nat) (classes maxLen : Nat) : Array (Array Nat) :=
  match classes with
  | 0 => #[]
  | k+1 => prefixes (fun i _ => i+1) (fun i => row b m (family i) maxLen) 0 k

def lookup (table : Array (Array Nat)) (row len : Nat) : Nat :=
  ((table[row]?).getD #[])[len]?.getD 0

/-- The fallback in lookup is unreachable under the two index proofs. -/
theorem lookup_eq (b m : Nat) (family : Nat → Nat → Nat) (classes maxLen row len : Nat)
    (valid : row < classes) (fits : len ≤ maxLen) :
    one b m (family row) len = lookup (bank b m family classes maxLen) row len := by
  cases classes with
  | zero => exact False.elim (Nat.not_lt_zero _ valid)
  | succ k =>
    have ok := prefixes_eq (fun i _ => i+1) (fun i => Prepared.row b m (family i) maxLen)
      id (fun _ => rfl) k
    have atRow := ok.2 row (Nat.le_of_lt_succ valid)
    simp only [id_eq] at atRow
    simp only [lookup, bank, atRow, Option.getD_some, (row_eq b m (family row) maxLen).2 len fits]

/-! ## Deciding when to share a traversal -/

/-- A row takes one transition per bucket and publishes one answer per
    stopping point, including zero. The units are structural work, not
    elapsed time. Caller work common to both arms cancels. -/
def preparationWork (classes bound : Nat) := classes * (bound + (bound+1))

/-- Pay down a budget from the actual sequence of prefix lengths.
    The decision stops as soon as the accumulated work pays for the bank. -/
def coversWork (cost : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, debt => debt == 0
  | k+1, i, debt =>
    let c := cost i
    if debt ≤ c then true else coversWork cost k (i+1) (debt-c)

theorem coversWork_eq (cost : Nat → Nat) (n i debt : Nat) :
    coversWork cost n i debt = true ↔
      debt ≤ ((List.range' i n).map cost).sum := by
  induction n generalizing i debt with
  | zero =>
    change (debt == 0) = true ↔ debt ≤ 0
    cases debt with
    | zero => exact iff_of_true rfl (Nat.zero_le 0)
    | succ k => exact iff_of_false Bool.false_ne_true (Nat.not_succ_le_zero k)
  | succ k ih =>
    rw [coversWork,List.range'_succ,List.map_cons,List.sum_cons]
    dsimp only
    split
    · rename_i h
      exact iff_of_true rfl (Nat.le_add_right_of_le h)
    · rw [ih,Nat.sub_le_iff_le_add,Nat.add_comm]

/-- Short and long batches bypass even the extent scan. In the middle
    only the scalar cost is evaluated, never the queried generator. -/
def worth (cost : Nat → Nat) (lo hi debt n : Nat) : Bool :=
  if n*hi < debt then false else if debt ≤ n*lo then true else coversWork cost n 0 debt

theorem worth_eq (cost : Nat → Nat) (lo hi debt n : Nat)
    (bounds : ∀ i, lo ≤ cost i ∧ cost i ≤ hi) :
    worth cost lo hi debt n = true ↔ debt ≤ ((List.range n).map cost).sum := by
  have aux (k i : Nat) : k*lo ≤ ((List.range' i k).map cost).sum ∧
      ((List.range' i k).map cost).sum ≤ k*hi := by
    induction k generalizing i with
    | zero =>
      change 0 * lo ≤ 0 ∧ 0 ≤ 0 * hi
      rw [Nat.zero_mul]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | succ k ih =>
      rw [List.range'_succ,List.map_cons,List.sum_cons,Nat.succ_mul,Nat.succ_mul,
        Nat.add_comm (k*lo),Nat.add_comm (k*hi)]
      exact ⟨Nat.add_le_add (bounds i).1 (ih _).1,Nat.add_le_add (bounds i).2 (ih _).2⟩
  rw [List.range_eq_range',worth]
  split
  · rename_i h
    exact iff_of_false (by decide) (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (aux n 0).2 h))
  split
  · rename_i h
    exact iff_of_true rfl (Nat.le_trans h (aux n 0).1)
  exact coversWork_eq ..

/-! When a query depends on an earlier answer, discovering its extent
    in advance could require running the entire client. Carry a debt
    through the direct prefix instead. Once paid, build exactly once
    and consume the suffix with the same state and next index. -/

abbrev Turn := Nat → Nat → Nat

def finish (f : Turn) : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | k+1, i, s => finish f k (i+1) (f s i)

def online (direct : Turn) (build : Unit → Turn) (cost : Turn) (budget hi : Nat) :
    Nat → Nat → Nat → Nat → Nat
  | 0, _, s, _ => s
  | k+1, i, s, debt =>
    if debt == 0 then
      -- Don't pay for a table when even the largest remaining
      -- requests could not pay it back.
      let use := if (k+1)*hi < budget then direct else build ()
      finish use (k+1) i s
    else online direct build cost budget hi k (i+1) (direct s i) (debt-cost s i)

private theorem online_eq (f direct : Turn) (build : Unit → Turn) (cost : Turn)
    (budget hi n z debt : Nat)
    (a : f = direct) (b : f = build ()) :
    finish f n 0 z = online direct build cost budget hi n 0 z debt := by
  suffices ∀ i, finish f n i z = online direct build cost budget hi n i z debt from this 0
  subst direct
  induction n generalizing z debt with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    rw [online]
    split
    · rw [← b]; simp
    · rw [finish,ih]

/-- A guaranteed short or long batch need not meter any turns. In the
    uncertain case, account for work actually encountered, without
    replaying a prior answer or predicting the next state. -/
def schedule (direct : Turn) (build : Unit → Turn) (cost : Turn) (n z debt lo hi : Nat) :=
  if n*hi < debt then finish direct n 0 z
  else if debt ≤ n*lo then finish (build ()) n 0 z
  else online direct build cost debt hi n 0 z debt

theorem schedule_eq (f direct : Turn) (build : Unit → Turn) (cost : Turn) (n z debt lo hi : Nat)
    (a : f = direct) (b : f = build ()) :
    finish f n 0 z = schedule direct build cost n z debt lo hi := by
  unfold schedule
  split
  · rw [a]
  split
  · rw [b]
  exact online_eq _ _ _ _ _ _ _ _ _ a b

private theorem finish_eq (f : Turn) (n i z : Nat) :
    finish f n i z = (List.range' i n).foldl f z := by
  induction n generalizing i z with
  | zero => rfl
  | succ n ih => rw [finish,ih,List.range'_succ,List.foldl_cons]

theorem forward (f : Turn) (n z : Nat) :
    (List.range n).foldl f z = finish f n 0 z := by rw [finish_eq,List.range_eq_range']

theorem arrayForward (f : Turn) (n z : Nat) :
    (Array.range n).foldl f z = finish f n 0 z := by
  rw [← Array.foldl_toList,rangeList,forward]

theorem backward (f : Turn) (n z : Nat) :
    (List.range n).foldr f z = finish (fun s i => f (n-1-i) s) n 0 z := by
  suffices ∀ k i, k+i = n → (List.range k).foldr f z =
      finish (fun s j => f (n-1-j) s) k i z from this n 0 rfl
  intro k
  induction k generalizing z with
  | zero => intros; rfl
  | succ k ih =>
    intro i hi
    have e : n-1-i = k := by rw [← hi,Nat.succ_add,Nat.succ_sub_one,Nat.add_sub_cancel]
    rw [List.range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil,finish,e,ih]
    exact (Nat.succ_add k i).symm.trans hi

theorem repeated (f : Nat → Nat) (n z : Nat) :
    Nat.repeat f n z = finish (fun s _ => f s) n 0 z := by
  have commute (k s : Nat) : f (Nat.repeat f k s) = Nat.repeat f k (f s) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg f ih
  suffices ∀ i, Nat.repeat f n z = finish (fun s _ => f s) n i z from this 0
  induction n generalizing z with
  | zero => intro i; rfl
  | succ k ih => intro i; rw [Nat.repeat,commute,finish,ih]

end Sinter.Core.Observation.Prepared
