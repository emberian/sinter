-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.AnfRegion

set_option autoImplicit false
namespace Sinter.Core.GaloisFixpoint
open Perceus

/-- Height counts strict increases, including the first step out of bottom.
    The order, rank and concretization are never inspected by the machine. -/
structure Domain (S V : Type) where
  bot : S
  join : S → S → S
  le : S → S → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  least : ∀ x, le bot x
  lub : ∀ x y z, le (join x y) z ↔ le x z ∧ le y z
  rank : S → Nat
  height : Nat
  bound : ∀ x, rank x ≤ height
  strict : ∀ {x y}, le x y → x ≠ y → rank x < rank y
  γ : S → V → Prop
  sound : ∀ {x y v}, le x y → γ x v → γ y v

variable {S V W : Type}
def Lift (r : S → W → Prop) (f : S → S) (g : W → W) :=
  ∀ {x y}, r x y → r (f x) (g y)

def iterate {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | k+1 => f (iterate f x k)

@[inline] def solve (d : Domain S V) (step : W → W) (zero : W) :=
  iterate step zero d.height

/-- A single execution can refine many independent coordinates. In particular
    no array of abstract states is constructed to run the packed solver. -/
theorem solve_least (d : Domain S V) (r : S → W → Prop) (f : S → S) (g : W → W)
    (w : W) (init : r d.bot w) (step : Lift r f g)
    (mono : ∀ {x y}, d.le x y → d.le (f x) (f y)) :
    ∃ x, r x (solve d g w) ∧ f x = x ∧ ∀ y, d.le (f y) y → d.le x y := by
  let u := iterate f d.bot
  have up (k) : d.le (u k) (u (k+1)) := by
    induction k with
    | zero => exact d.least _
    | succ k ih => exact mono ih
  have grows (k) : u k ≠ u (k+1) → k < d.rank (u (k+1)) := by
    induction k with
    | zero => exact fun h => Nat.lt_of_le_of_lt (Nat.zero_le _) (d.strict (up _) h)
    | succ k ih =>
      intro h
      exact Nat.lt_of_le_of_lt (ih fun he => h (congrArg f he)) (d.strict (up _) h)
  refine ⟨u d.height,?_,?_,?_⟩
  · unfold solve
    generalize d.height = k
    induction k with
    | zero => exact init
    | succ k ih => exact step ih
  · exact Eq.symm (Classical.byContradiction fun h =>
      Nat.not_lt_of_le (d.bound _) (grows d.height h))
  · intro y hy
    generalize d.height = k
    induction k with
    | zero => exact d.least _
    | succ k ih => exact d.trans (mono ih) hy

namespace Demand

inductive Use where
  | absent | once | many
  deriving DecidableEq, Repr

def Use.rank : Use → Nat
  | .absent => 0
  | .once => 1
  | .many => 2

def combine (seq : Bool) : Use → Use → Use
  | .absent, u | u, .absent => u
  | .once, .once => if seq then .many else .once
  | _, _ => .many

def lattice : Domain Use Nat where
  bot := .absent
  join := combine false
  le x y := x.rank ≤ y.rank
  refl _ := Nat.le_refl _
  trans := Nat.le_trans
  least _ := Nat.zero_le _
  lub := by intro x y z; cases x <;> cases y <;> cases z <;> decide
  rank := Use.rank
  height := 2
  bound := by intro x; cases x <;> decide
  strict := by intro x y; cases x <;> cases y <;> decide
  γ x n := min n 2 ≤ x.rank
  sound h g := Nat.le_trans g h

abbrev Words := Array UInt64
def low : UInt64 := 0x5555555555555555
def high : UInt64 := 0xaaaaaaaaaaaaaaaa
def lane (i : Fin 32) (w : UInt64) : Use :=
  if w.toNat.testBit (2*i.val+1) then .many
  else if w.toNat.testBit (2*i.val) then .once else .absent

/-- Parallel saturating addition (sequence) and maximum (choice). The
    carry into the next lane is always zero, including at bit 63. -/
@[inline] def merge (seq : Bool) (a b : UInt64) : UInt64 :=
  let any := a ||| b
  let hi := (any &&& high) ||| (if seq then ((a &&& b &&& low) <<< 1) else 0)
  let lo := any &&& low
  hi ||| (lo ^^^ (lo &&& (hi >>> 1)))

private theorem masks : ∀ i : Fin 32,
    low.toNat.testBit (2*i.val) = true ∧ low.toNat.testBit (2*i.val+1) = false ∧
    high.toNat.testBit (2*i.val) = false ∧ high.toNat.testBit (2*i.val+1) = true := by
  decide +kernel

theorem lane_merge (i : Fin 32) (seq : Bool) (a b : UInt64) :
    lane i (merge seq a b) = combine seq (lane i a) (lane i b) := by
  obtain ⟨l,m,h,k⟩ := masks i
  have shift (x : UInt64) : (x <<< 1).toNat.testBit (2*i.val+1) = x.toNat.testBit (2*i.val) := by
    rw [UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, show (1 : UInt64).toNat % 64 = 1 by rfl,
      Nat.testBit_shiftLeft]
    simp [show 2*i.val+1 < 64 by omega]
  have even (x : UInt64) : ((x &&& low) <<< 1).toNat.testBit (2*i.val) = false := by
    rw [UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, show (1 : UInt64).toNat % 64 = 1 by rfl,
      Nat.testBit_shiftLeft]
    by_cases p : i.val = 0
    · simp [p]
    have e := (masks ⟨i.val-1,by omega⟩).2.1
    simp only [show 2 * (i.val-1) + 1 = 2*i.val-1 by omega] at e
    simp [UInt64.toNat_and,Nat.testBit_and,e]
  have right (x : UInt64) : (x >>> 1).toNat.testBit (2*i.val) = x.toNat.testBit (2*i.val+1) := by
    rw [UInt64.toNat_shiftRight,Nat.testBit_shiftRight,Nat.add_comm]; rfl
  cases seq <;> simp only [lane,merge,ite_true,Bool.false_eq_true,ite_false,
    UInt64.toNat_or,Nat.testBit_or,UInt64.toNat_xor,Nat.testBit_xor,UInt64.toNat_and,
    Nat.testBit_and,right,shift,even,l,m,h,k, Bool.and_false,Bool.and_true,
    Bool.false_and,Bool.true_and,Bool.false_or,Bool.or_false,show (0 : UInt64).toNat = 0 by rfl,
    Nat.zero_testBit] <;>
    cases a.toNat.testBit (2*i.val+1) <;> cases b.toNat.testBit (2*i.val+1) <;>
    cases a.toNat.testBit (2*i.val) <;> cases b.toNat.testBit (2*i.val) <;> rfl

/-- Solve the back edge H = body + H without revisiting the syntax. -/
@[inline] def loop (w : UInt64) : UInt64 := solve lattice (merge true w) 0

theorem loop_eq (i : Fin 32) (w : UInt64) :
    lane i (loop w) = combine true (lane i w) (lane i (loop w)) := by
  have init : lane i 0 = .absent := by simp [lane,show (0 : UInt64).toNat = 0 by rfl]
  obtain ⟨u,hu,h,_⟩ := solve_least lattice (fun u v => lane i v = u)
    (combine true (lane i w)) (merge true w) 0 init
    (by intro x y e; rw [lane_merge,e])
    (by generalize lane i w = z; intro x y; simp only [lattice]; cases z <;> cases x <;> cases y <;> decide)
  unfold loop
  rw [hu,h]

@[inline] def word (a : Words) (k : Nat) : UInt64 := a[k]?.getD 0
def index (x : Nat) : Fin 32 := ⟨x % 32,Nat.mod_lt _ (by decide)⟩
def get (a : Words) (x : Nat) := lane (index x) (word a (x / 32))
def Live (a : Words) (x : Nat) := get a x ≠ .absent

@[inline] def grow {α : Type} (a : Array α) (k : Nat) (defaultValue : α) :=
  if k < a.size then a else a ++ Array.replicate (k+1-a.size) defaultValue

theorem size_grow {α} (a : Array α) (k : Nat) (d : α) : k < (grow a k d).size := by
  unfold grow; split
  · assumption
  · simp; omega

theorem get_grow {α} (a : Array α) (k j : Nat) (d : α) :
    ((grow a k d)[j]?).getD d = a[j]?.getD d := by
  unfold grow; split
  · rfl
  rw [Array.getElem?_append]
  split
  · rfl
  next h =>
    rw [Array.getElem?_eq_none (by omega : a.size ≤ j)]
    simp [Array.getElem?_replicate]; split <;> rfl

def one (i : Fin 32) : UInt64 := 1 <<< (2*i.val).toUInt64
theorem lane_one (i j : Fin 32) :
    lane j (one i) = if j = i then .once else .absent := by
  have h : (2*i.val).toUInt64.toNat % 64 = 2*i.val := by
    simp only [Nat.toUInt64_eq,UInt64.toNat_ofNat']; omega
  simp only [lane,one,UInt64.toNat_shiftLeft,h,Nat.shiftLeft_eq,
    show (1 : UInt64).toNat = 1 by rfl,Nat.one_mul,Nat.testBit_mod_two_pow,Nat.testBit_two_pow]
  by_cases e : j = i
  · subst j; simp [show 2*i.val+1 < 64 by omega,show 2*i.val < 64 by omega]
  · have : j.val ≠ i.val := fun p => e (Fin.ext p)
    simp [e,show 2*i.val ≠ 2*j.val+1 by omega,show 2*i.val ≠ 2*j.val by omega,
      show 2*j.val+1 ≠ 2*i.val by omega,show 2*j.val ≠ 2*i.val by omega]

def touch (a : Words) (x : Nat) : Words :=
  (grow a (x/32) 0).set (x/32) (merge true (word a (x/32)) (one (index x))) (size_grow ..)

theorem get_touch (a : Words) (x y : Nat) :
    get (touch a x) y = combine true (get a y) (if y = x then .once else .absent) := by
  unfold get touch word
  rw [Array.getElem?_set]
  by_cases e : x/32 = y/32
  · simp only [e,↓reduceIte,Option.getD_some,lane_merge,lane_one]
    have hi : index y = index x ↔ y = x := by simp [index,Fin.ext_iff]; omega
    simp [hi]
  · have ne : y ≠ x := by omega
    simp only [e,ne,↓reduceIte,get_grow]
    cases lane (index y) (a[y/32]?.getD 0) <;> rfl

def add (a : Words) (xs : List Nat) := xs.foldl touch a

theorem live_add (a : Words) (xs : List Nat) (x : Nat) :
    Live (add a xs) x ↔ Live a x ∨ x ∈ xs := by
  induction xs generalizing a with
  | nil => simp [add]
  | cons y ys ih =>
    rw [show add a (y::ys) = add (touch a y) ys by rfl,ih]
    unfold Live; rw [get_touch]
    by_cases e : x = y <;> cases get a x <;> simp [e,combine]

def union (seq : Bool) (a b : Words) : Words :=
  Array.ofFn fun i : Fin (max a.size b.size) => merge seq (word a i) (word b i)

theorem get_union (seq : Bool) (a b : Words) (x : Nat) :
    get (union seq a b) x = combine seq (get a x) (get b x) := by
  unfold get union word
  rw [Array.getElem?_ofFn]
  split
  · exact lane_merge ..
  next h =>
    rw [Array.getElem?_eq_none (by omega : a.size ≤ x/32),
      Array.getElem?_eq_none (by omega : b.size ≤ x/32)]
    simp [lane,show (0 : UInt64).toNat = 0 by rfl,combine]

theorem live_union (seq : Bool) (a b : Words) (x : Nat) :
    Live (union seq a b) x ↔ Live a x ∨ Live b x := by
  unfold Live; rw [get_union]
  cases seq <;> cases get a x <;> cases get b x <;> decide

def eraseLane (i : Fin 32) (w : UInt64) : UInt64 :=
  let mask := one i ||| (1 <<< (2*i.val+1).toUInt64)
  w ^^^ (w &&& mask)

theorem eraseLane_ok (i j : Fin 32) (w : UInt64) :
    lane j (eraseLane i w) = if j = i then .absent else lane j w := by
  have h : (2*i.val).toUInt64.toNat % 64 = 2*i.val := by
    simp only [Nat.toUInt64_eq,UInt64.toNat_ofNat']; omega
  have k : (2*i.val+1).toUInt64.toNat % 64 = 2*i.val+1 := by
    simp only [Nat.toUInt64_eq,UInt64.toNat_ofNat']; omega
  simp only [lane,eraseLane,one,UInt64.toNat_shiftLeft,h,k,Nat.shiftLeft_eq,
    show (1 : UInt64).toNat = 1 by rfl,Nat.one_mul,UInt64.toNat_xor,UInt64.toNat_and,
    UInt64.toNat_or,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_mod_two_pow,
    Nat.testBit_two_pow,show 2*j.val+1 < 64 by omega,show 2*j.val < 64 by omega,decide_true]
  by_cases eq : j = i
  · subst j; simp
  · have : j.val ≠ i.val := fun p => eq (Fin.ext p)
    simp [eq,show 2*i.val ≠ 2*j.val+1 by omega,show 2*i.val ≠ 2*j.val by omega,
      show 2*j.val+1 ≠ 2*i.val by omega,show 2*j.val ≠ 2*i.val by omega,
      show 2*i.val+1 ≠ 2*j.val by omega,show 2*j.val ≠ 2*i.val+1 by omega]

def erase (a : Words) (x : Nat) : Words :=
  if h : x/32 < a.size then a.set (x/32) (eraseLane (index x) a[x/32]) h else a

theorem get_erase (a : Words) (x y : Nat) :
    get (erase a x) y = if y = x then .absent else get a y := by
  unfold erase
  split
  next h =>
    unfold get word
    rw [Array.getElem?_set]
    by_cases e : x/32 = y/32
    · have hi : index y = index x ↔ y = x := by simp [index,Fin.ext_iff]; omega
      simp only [← e,↓reduceIte,Option.getD_some,eraseLane_ok,hi,Array.getElem?_eq_getElem h]
    · simp [e,show y ≠ x by omega]
  next h =>
    split
    next e =>
      subst y
      simp [get,word,Array.getElem?_eq_none (Nat.le_of_not_lt h),lane,
        show (0 : UInt64).toNat = 0 by rfl]
    · rfl

theorem get_hide (a : Words) (xs : List Nat) (x : Nat) (hx : x ∉ xs) :
    get (xs.foldl erase a) x = get a x := by
  induction xs generalizing a with
  | nil => rfl
  | cons y ys ih =>
    simp at hx
    rw [List.foldl_cons,ih _ hx.2,get_erase,ite_eq_right hx.1]

def backEdge (a : Words) := a.map loop
theorem live_backEdge (a : Words) (x : Nat) : Live (backEdge a) x ↔ Live a x := by
  unfold Live get word backEdge
  rw [Array.getElem?_map]
  cases a[x/32]? with
  | none => rfl
  | some w =>
    change lane (index x) (loop w) ≠ .absent ↔ lane (index x) w ≠ .absent
    change lane (index x) (solve lattice (merge true w) 0) ≠ _ ↔ _
    change lane (index x) (merge true w (merge true w 0)) ≠ _ ↔ _
    rw [lane_merge,lane_merge]
    have init : lane (index x) 0 = .absent := by simp [lane,show (0 : UInt64).toNat = 0 by rfl]
    rw [init]; cases lane (index x) w <;> decide

end Demand

namespace Forward

/-- Agreement domain for a constructor tag or an unsigned bit bound.
    A disagreement loses precision. Unknown values include arrays and PAPs. -/
inductive Shape where
  | bot
  | tag (t : UInt16)
  | range (bits : UInt8)
  | top
  deriving DecidableEq, Repr

def Holds : Shape → Option PureVal → Prop
  | .bot, _ => False
  | .top, _ => True
  | .tag t, some (.ctor u _) => t = u
  | .range b, some (.scalar n) => n.toNat < 2^b.toNat
  | _, _ => False

def join (x y : Shape) :=
  if x = .bot then y else if y = .bot ∨ x = y then x else Shape.top

def lattice : Domain Shape (Option PureVal) where
  bot := .bot
  join := join
  le x y := x = .bot ∨ y = .top ∨ x = y
  refl _ := .inr (.inr rfl)
  trans := by grind
  least _ := .inl rfl
  lub := by unfold join; grind
  rank := fun x => if x = .bot then 0 else if x = .top then 2 else 1
  height := 2
  bound := by intro; split <;> first | decide | split <;> decide
  strict := by intros; grind
  γ := Holds
  sound := by
    rintro x y v (rfl|rfl|rfl) h
    · cases v <;> contradiction
    · cases v <;> trivial
    · exact h

def encode : Shape → UInt64
  | .bot => 0
  | .top => 1
  | .range b => 2 + b.toUInt64
  | .tag t => 258 + t.toUInt64

theorem inj {a b : Shape} : encode a = encode b ↔ a = b := by
  have t (n : UInt16) : (258+n.toNat) % 18446744073709551616 = 258+n.toNat :=
    Nat.mod_eq_of_lt (by have : n.toNat < 65536 := n.toNat_lt; omega)
  have s (n : UInt8) : (2+n.toNat) % 18446744073709551616 = 2+n.toNat :=
    Nat.mod_eq_of_lt (by have : n.toNat < 256 := n.toNat_lt; omega)
  cases a <;> cases b <;>
    simp [encode,← UInt64.toNat_inj,UInt64.toNat_add,← UInt8.toNat_inj,← UInt16.toNat_inj,s,t]
  all_goals
    first | omega | rename_i x y; have hx := x.toNat_lt; have hy := y.toNat_lt; omega

@[inline] def merge (x y : UInt64) : UInt64 :=
  if x == 0 then y else if y == 0 || x == y then x else 1

def Rel (a : Shape) (w : UInt64) := encode a = w

theorem transfer (a : Shape) : Lift Rel (join a) (merge (encode a)) := by
  intro b w h
  change encode b = w at h
  subst w
  unfold Rel join merge
  simp only [← show encode .bot = 0 by rfl,beq_iff_eq,Bool.or_eq_true,inj]
  split <;> first | rfl | split <;> rfl

@[inline] def flow (input : UInt64) := solve lattice (merge input) 0

theorem flow_ok (a : Shape) : flow (encode a) = encode a := by
  obtain ⟨u,hu,h,minimal⟩ := solve_least lattice Rel (join a) (merge (encode a)) 0
    rfl (transfer a) (by simp only [lattice,join]; grind)
  have l := minimal a (by simp [lattice,join])
  change u = .bot ∨ a = .top ∨ u = a at l
  have e : u = a := by unfold join at h; grind
  exact (show encode u = _ from hu).symm.trans (congrArg encode e)

/-- Join two reaching facts. A shared finite bound can be carried
    through word operations that preserve all common bounds. -/
@[inline] def common (x y : UInt64) : UInt64 := flow (merge x y)

theorem common_ok (a b : Shape) :
    common (encode a) (encode b) = encode (join a b) := by
  have he : encode (join a b) = merge (encode a) (encode b) := transfer a (x := b) rfl
  rw [common,← he,flow_ok]

def width (w : UInt64) : UInt8 :=
  if 2 ≤ w && w < 258 then (w - 2).toUInt8 else 64

theorem width_ok {a : Shape} {u : UInt64} (h : Holds a (some (.scalar u))) :
    u.toNat < 2^(width (encode a)).toNat := by
  cases a with
  | top => exact u.toNat_lt
  | range b =>
    have hb : b.toNat < 256 := b.toNat_lt
    have hw : width (encode (.range b)) = b := by
      have le : 2 ≤ 2 + b.toUInt64 := by
        simp [UInt64.le_iff_toNat_le,UInt64.toNat_add]; omega
      have lt : 2 + b.toUInt64 < 258 := by
        simp [UInt64.lt_iff_toNat_lt,UInt64.toNat_add]; omega
      simp only [width,encode,le,lt,decide_true,Bool.and_self,ite_true]
      rw [UInt64.add_comm,UInt64.add_sub_cancel]; simp
    rw [hw]; exact h
  | _ => contradiction

theorem union_ok {a b : Shape} {u v : UInt64}
    (l : Holds a (some (.scalar u))) (r : Holds b (some (.scalar v))) :
    let w := width (common (encode a) (encode b))
    u.toNat < 2^w.toNat ∧ v.toNat < 2^w.toNat := by
  rw [common_ok]
  have h := (lattice.lub a b (join a b)).mp (lattice.refl _)
  exact ⟨width_ok (a := join a b) (lattice.sound h.1 l),
         width_ok (a := join a b) (lattice.sound h.2 r)⟩

end Forward
end Sinter.Core.GaloisFixpoint
