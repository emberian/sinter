-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationSideInfo

/-! The same five-cycle with the edge disclosed at two different times.
The receiver may ask several questions, with a different question type
at each edge. The first question alone determines the endpoint. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.SideInfo.Pentagon
open Sinter.Core.Omni

abbrev Vertex := Fin 5
abbrev Question (y : Vertex) := Fin (y.val + 1)

def request : Demand Vertex Vertex Question Nat where
  legal x y := x = y ∨ x = y+1
  want x _ q := x.val + q.val

instance (x y : Vertex) : Decidable (request.legal x y) := by
  unfold request
  infer_instance

private theorem distinct : ∀ y : Vertex, y+1 ≠ y := by decide +kernel

/-- Early disclosure needs just one bit. -/
def early : Code request id Bool where
  encode x y := decide (x = y)
  read bit y q := some ((if bit then y else y+1).val + q.val)
  correct x y h q := by
    rcases h with rfl | rfl <;> simp [request,distinct]

private theorem endpoint {M : Type} {f : Vertex → Vertex → M} (safe : Safe request id f)
    {x z y} (hx : request.legal x y) (hz : request.legal z y) (eq : f x y = f z y) :
    x = z := by
  have h := safe y x z eq y rfl hx hz 0
  exact Fin.ext h

theorem early_coarsest : Coarsest request id early.encode := by
  refine ⟨early.safe,?_⟩
  rintro M f safe y x z ⟨_,rfl,hx⟩ ⟨v,hv,hz⟩ eq
  change v = _ at hv
  subst v
  rw [endpoint safe hx hz eq]

instance (p x : Vertex) : Decidable (Live request id p x) := by
  unfold Live
  infer_instance

instance (p x z : Vertex) : Decidable (Agree request id p x z) := by
  unfold Agree
  infer_instance

/-- Construct the coarsest labels independently by searching the live
inputs. Edge four wraps back to zero. Vertex one is impossible there. -/
def label := representative request id (List.finRange 5)

theorem label_best : Coarsest request id label :=
  representative_coarsest _ (fun _ => by simp) (transitive_known request)

#guard label 4 4 == some 4 && label 0 4 == some 0 && label 1 4 == none

/-- When the producer cannot see the edge, every code must separate
its two endpoints on every edge simultaneously. -/
theorem two_impossible (f : Vertex → Unit → Bool) : ¬Safe request hidden f := by
  intro ok
  have h (x : Vertex) : f x () ≠ f (x+1) () := by
    intro eq
    have collision := ok () x (x+1) eq x rfl (.inl rfl) (.inr rfl) 0
    exact distinct x (Fin.ext collision).symm
  have a : f 0 () ≠ f 1 () := h 0
  have b : f 1 () ≠ f 2 () := h 1
  have c : f 2 () ≠ f 3 () := h 2
  have d : f 3 () ≠ f 4 () := h 3
  have e : f 4 () ≠ f 0 () := h 4
  have odd : ∀ p q r s t : Bool, p ≠ q → q ≠ r → r ≠ s → s ≠ t → t ≠ p → False := by
    intro p q r s t
    cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> decide
  exact odd _ _ _ _ _ a b c d e

def first (x : Vertex) (_ : Unit) : Fin 3 :=
  if x == 4 then 2 else if x == 0 || x == 2 then 0 else 1

def second (x : Vertex) (_ : Unit) : Fin 3 :=
  if x == 0 then 2 else if x == 1 || x == 3 then 0 else 1

private theorem cycle {B : Type} (f : Vertex → Unit → B)
    (ok : ∀ y, f y () ≠ f (y+1) ()) : Safe request hidden f := by
  intro _ x z eq y _ hx hz q
  rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact False.elim (ok _ eq) | exact False.elim (ok _ eq.symm)

def left : Code request hidden (Fin 3) :=
  (cycle first (by decide +kernel)).code (List.finRange 5) (fun _ _ _ => by simp)

def right : Code request hidden (Fin 3) :=
  (cycle second (by decide +kernel)).code (List.finRange 5) (fun _ _ _ => by simp)

/-- One optimum forgets 0 versus 2. The other forgets 2 versus 4.
Forgetting both would conflate the endpoints of the wraparound edge. -/
theorem no_common {M : Type} (f : Vertex → Unit → M)
    (a : Coarsens request hidden left.encode f)
    (b : Coarsens request hidden right.encode f) : ¬Safe request hidden f := by
  refine no_common_coarsening (d := request) (reveal := hidden) (f := left.encode)
    (g := right.encode) (x := 0) (mid := 2) (z := 4) (p := ())
    rfl rfl ⟨2,rfl,.inl rfl⟩ ?_ f a b
  intro agree
  have bad : 0 = (4 : Nat) := agree 4 rfl (.inr rfl) (.inl rfl) 0
  contradiction

theorem no_best {M : Type} (f : Vertex → Unit → M) : ¬Coarsest request hidden f :=
  fun h => no_common f (h.2 _ _ left.safe) (h.2 _ _ right.safe) h.1

/-- This producer has an observable prefix independent of the edge.
The sender needs only its label to emit both the event and message. -/
def source (x : Vertex) : OmniTree ObservePtE Vertex :=
  .vis 7 fun _ => .ret x

def sender (_ : Unit) : Plan source (fun x => left.encode x ()) where
  Input := Fin 3
  project x := first x ()
  run m := .vis 7 fun _ => .ret m
  correct _ _ _ := rfl

def receiver (y : Vertex) (read : Question y → Option Nat) : OmniTree ObservePtE (Option Nat) :=
  let n := (read 0).getD 0
  .vis n fun _ => .ret (read ⟨n % (y.val+1),Nat.mod_lt _ (Nat.succ_pos _)⟩)

def service := left.serve sender receiver

theorem adaptive (x y : Vertex) (h : request.legal x y) :
    let i : Input request source := ⟨x,y,fun _ => h⟩
    service.run (service.project i) =
      .vis 7 (fun _ => .vis x.val (fun _ => .ret (some (x.val + x.val % (y.val+1))))) := by
  intro i
  rw [← answers_iff.mp (service.correct i)]
  rfl

#guard (List.finRange 5).all fun y =>
  [y,y+1].all fun x => (List.finRange (y.val+1)).all fun q =>
    let answer := some (request.want x y q)
    left.read (left.encode x ()) y q == answer &&
    right.read (right.encode x ()) y q == answer &&
    early.read (early.encode x y) y q == answer

/-! The product of two optimal codes need not be optimal. The local
codes above use three labels each. A joint encoder uses five in total
for the same pair of receiver-only contexts. -/

abbrev pair := request.prod request
abbrev views : Vertex × Vertex → Unit × Unit := Prod.map hidden hidden
def separate : Code pair views (Fin 3 × Fin 3) := left.prod right

def joint (x : Vertex × Vertex) (_ : Unit × Unit) := x.1 + 2*x.2

private def pick (y : Vertex) (i : Bool) := if i then y+1 else y

private theorem represent {x y : Vertex} (h : request.legal x y) : ∃ i, x = pick y i := by
  rcases h with eq | eq
  · exact ⟨false,eq⟩
  · exact ⟨true,eq⟩

private theorem square_unique : ∀ (u v : Vertex) (i j k l : Bool),
    joint (pick u i,pick v j) ((),()) = joint (pick u k,pick v l) ((),()) →
    (i,j) = (k,l) := by decide +kernel

theorem joint_safe : Safe pair views joint := by
  rintro _ ⟨x,y⟩ ⟨z,w⟩ eq ⟨u,v⟩ _ ⟨hx,hy⟩ ⟨hz,hw⟩ q
  obtain ⟨i,rfl⟩ := represent (x := x) (y := u) hx
  obtain ⟨j,rfl⟩ := represent (x := y) (y := v) hy
  obtain ⟨k,rfl⟩ := represent (x := z) (y := u) hz
  obtain ⟨l,rfl⟩ := represent (x := w) (y := v) hw
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (square_unique u v i j k l eq)
  rfl

instance (x y : Vertex × Vertex) : Decidable (pair.legal x y) :=
  inferInstanceAs (Decidable (request.legal x.1 y.1 ∧ request.legal x.2 y.2))

def together : Code pair views Vertex :=
  joint_safe.code ((List.finRange 5).flatMap fun x => (List.finRange 5).map (x,·))
    (fun ⟨x,y⟩ _ _ => by simp)

#guard separate.read (separate.encode (0,2) ((),())) (4,1) (1,1) == some (1,3)
#guard together.read (together.encode (0,2) ((),())) (4,1) (1,1) == some (1,3)

private theorem square : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (a == 0 || b == 0) ≠ (c == 0 || d == 0) := by decide +kernel

/-- Four labels would force the presence of label zero in two
adjacent rows to alternate around the odd cycle. -/
theorem four_impossible (f : Vertex × Vertex → Unit × Unit → Fin 4) : ¬Safe pair views f := by
  intro ok
  let color := fun i => f i ((),())
  let col := fun i : Vertex => color (i,0) == 0 || color (i,1) == 0
  apply two_impossible (fun x _ => col x)
  apply cycle
  intro i
  have diff {p q : Vertex × Vertex} (hp : pair.legal p (i,0)) (hq : pair.legal q (i,0))
      (ne : p ≠ q) : color p ≠ color q := by
    intro eq
    have ans := ok ((),()) p q eq (i,0) rfl hp hq (0,0)
    exact ne (Prod.ext (Fin.ext (congrArg Prod.fst ans)) (Fin.ext (congrArg Prod.snd ans)))
  have a : pair.legal (i,0) (i,0) := ⟨.inl rfl,.inl rfl⟩
  have b : pair.legal (i,1) (i,0) := ⟨.inl rfl,.inr rfl⟩
  have c : pair.legal (i+1,0) (i,0) := ⟨.inr rfl,.inl rfl⟩
  have d : pair.legal (i+1,1) (i,0) := ⟨.inr rfl,.inr rfl⟩
  have next : i ≠ i+1 := (distinct i).symm
  have zero : (0 : Vertex) ≠ 1 := by decide
  apply square
  · exact diff a b fun h => zero (congrArg Prod.snd h)
  · exact diff a c fun h => next (congrArg Prod.fst h)
  · exact diff a d fun h => next (congrArg Prod.fst h)
  · exact diff b c fun h => next (congrArg Prod.fst h)
  · exact diff b d fun h => next (congrArg Prod.fst h)
  · exact diff c d fun h => zero (congrArg Prod.snd h)

end Sinter.Core.Observation.SideInfo.Pentagon
