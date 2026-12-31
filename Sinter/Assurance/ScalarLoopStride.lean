/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarLoop

/-! Close the residual recurrence for counted loops. On a nonzero trip
the counter can be decremented and an accumulator updated. Arithmetic
side conditions on the exit path are checked separately. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Sinter.Assurance.Lowering.ScalarFlow.Loop
open Ir Perceus Generate

/-- Uniform validity includes independence from the old register bank.
A value cannot survive the jump merely because entry initializes it to zero. -/
def Narrow (x y : UInt64) (t : Term) :=
  ∀ rest : AbiWords, (t.eval (x::y::rest)).toNat < 2^63 ∧
    t.eval (x::y::rest) = t.eval [x,y]

def Known (x y : UInt64) (ts : List Term) := ∀ t ∈ ts, Narrow x y t

def preserves : AnfPrimOp → Bool
  | .bitAnd | .bitOr | .bitXor | .eq | .lt | .le | .sub | .mask8 | .mask16 | .mask32 => true
  | _ => false

theorem preserves_sound {op : AnfPrimOp} (ok : preserves op = true)
    {a b : UInt64} (left : a.toNat < 2^63) (right : b.toNat < 2^63) :
    (evalAnfPrim op a b).toNat < 2^63 := by
  cases op <;> try contradiction
  case bitOr => rw [evalAnfPrim,UInt64.toNat_or]; exact Nat.or_lt_two_pow left right
  case bitXor => rw [evalAnfPrim,UInt64.toNat_xor]; exact Nat.xor_lt_two_pow left right
  case sub =>
    rw [evalAnfPrim]
    split
    · decide
    next h =>
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.lt_iff_toNat_lt] at h; exact Nat.le_of_not_lt h)]
      omega
  all_goals first
    | rw [evalAnfPrim,UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left left
    | rw [evalAnfPrim]; split <;> decide

def covered (known : List Term) : Term → Bool
  | .lit t => t.toNat < 2^63
  | .bin op a b => known.contains (.bin op a b) ||
      (preserves op && covered known a && covered known b)
  | t => known.contains t

theorem covered_sound {x y known t} (inv : Known x y known) (ok : covered known t = true) :
    Narrow x y t := by
  induction t with
  | lit n => exact fun _ => ⟨of_decide_eq_true ok,rfl⟩
  | bin op a b ha hb =>
    rw [covered,Bool.or_eq_true] at ok
    rcases ok with h | h
    · exact inv _ (List.contains_iff_mem.mp h)
    simp only [Bool.and_eq_true] at h
    intro rest
    obtain ⟨sa,ea⟩ := ha h.1.2 rest
    obtain ⟨sb,eb⟩ := hb h.2 rest
    exact ⟨preserves_sound h.1.1 sa sb,by rw [Term.eval,Term.eval,ea,eb]⟩
  | arg | shift | tagged | bias | xorPair => exact inv _ (List.contains_iff_mem.mp ok)

def Flow.support (active : Bool) (known : List Term) : Flow → Bool
  | .ret t => covered known t
  | .back a b => covered known a && covered known b
  | .need t tail => covered known t && tail.support active known
  | .test a y n => decide (a = .arg 0) &&
      (if active then y.support active known else n.support active known)

theorem Flow.support_sound {flow : Flow} {x y known} (inv : Known x y known)
    (small : x.toNat < 2^63) (ok : flow.support (x != 0) known = true) (rest : AbiWords) :
    flow.valid (x::y::rest) := by
  induction flow with
  | ret => exact (covered_sound inv ok rest).1
  | back =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨(covered_sound inv l rest).1,(covered_sound inv r rest).1⟩
  | need _ _ ih =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨(covered_sound inv l rest).1,ih r⟩
  | test a t n yes no =>
    rw [Flow.support,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,ok⟩ := ok
    rw [Flow.valid]
    refine ⟨small,?_⟩
    by_cases h : x = 0
    · subst x; exact no ok
    · rw [ite_eq_right (show (Term.arg 0).eval (x::y::rest) ≠ 0 from h)]
      exact yes (by simpa [h] using ok)

def counter := Term.arg 0
def acc := Term.arg 1
def dec := Term.bin .sub64 counter (.lit 1)
def inputs := [counter,acc]
def live := dec :: inputs

def countdown (t : Term) : Shape := .test counter (.back dec t) (.ret acc)

private theorem initial {x y : UInt64} (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    Known x y inputs := by
  intro t h
  rcases List.mem_cons.mp h with rfl | tail
  · exact fun _ => ⟨hx,rfl⟩
  · obtain rfl := List.mem_singleton.mp tail
    exact fun _ => ⟨hy,rfl⟩

private theorem pred_nat {x : UInt64} {n : Nat} (hx : x.toNat = n+1) : (x-1).toNat = n := by
  rw [UInt64.toNat_sub_of_le x 1 (by change 1 ≤ x.toNat; omega)]
  change x.toNat - 1 = n
  omega

private theorem step_known {x y : UInt64} {n : Nat} (hx : x.toNat = n+1)
    (sx : x.toNat < 2^63) (sy : y.toNat < 2^63) : Known x y live := by
  intro t h
  rcases List.mem_cons.mp h with rfl | tail
  · have lt : (x-1).toNat < 2^63 := by rw [pred_nat hx]; omega
    exact fun _ => ⟨lt,rfl⟩
  · exact initial sx sy _ tail

private theorem exit {flow : Flow} {op : Term} (shape : flow.shape = countdown op)
    (stop : flow.support false inputs = true) {y : UInt64} (sy : y.toNat < 2^63) :
    Runs flow 0 y y := by
  refine .done ⟨by decide,sy,fun rest => ⟨?_,?_⟩⟩
  · exact Flow.support_sound (x := 0) (initial (by decide) sy) (by decide) stop rest
  · rw [shape]; rfl

/-- An additive stride is safe if the full mathematical sum fits the
tagged ABI. The proof recovers termination and the exact modular word. -/
def increment (k : UInt64) := Term.bin .add acc (.lit k)

theorem stride_runs {flow : Flow} {k : UInt64}
    (shape : flow.shape = countdown (increment k))
    (stop : flow.support false inputs = true)
    (more : flow.support true (increment k :: live) = true)
    (x y : UInt64) (bound : x.toNat < 2^63) (fit : x.toNat*k.toNat + y.toNat < 2^63) :
    Runs flow x y (x*k+y) := by
  induction hx : x.toNat generalizing x y with
  | zero =>
    have z : x = 0 := UInt64.toNat_inj.mp hx
    subst x
    simp only [UInt64.zero_mul,UInt64.zero_add]
    exact exit shape stop (by omega)
  | succ n ih =>
    have nz : x ≠ 0 := by intro h; subst x; simp at hx
    have sy : y.toNat < 2^63 := by omega
    rw [hx,Nat.succ_mul] at fit
    have add : (y+k).toNat = y.toNat + k.toNat := by
      rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by change _ < 2^64; omega)]
    have safe : (y+k).toNat < 2^63 := by omega
    have inv : Known x y (increment k :: live) := by
      intro t h
      rcases List.mem_cons.mp h with rfl | tail
      · exact fun _ => ⟨safe,rfl⟩
      · exact step_known hx bound sy _ tail
    refine .step (a := x-1) (b := y+k) ⟨bound,sy,?_⟩ ?_
    · intro rest
      refine ⟨Flow.support_sound inv bound (by rw [show (x != 0) = true from bne_iff_ne.mpr nz]; exact more) rest,?_⟩
      rw [shape,countdown,Shape.eval,ite_eq_right (show counter.eval (x::y::rest) ≠ 0 from nz)]
      rfl
    · have next := ih (x-1) (y+k) (by rw [pred_nat hx]; omega) (by rw [pred_nat hx,add]; omega)
        (pred_nat hx)
      rw [UInt64.sub_mul,UInt64.one_mul,UInt64.add_comm y k,← UInt64.add_assoc,
        UInt64.sub_add_cancel] at next
      rw [UInt64.add_comm y k] at *
      exact next

/-- Recover the stride from the transition. Both proof components are
useful: an entry certificate can also be transplanted to another table. -/
def stride (fuel : Nat) (p : AnfModule) :
    Option {k : UInt64 // ∀ x y : UInt64, x.toNat < 2^63 →
      x.toNat*k.toNat + y.toNat < 2^63 →
      Entry (perceusCompileModule p) [x,y] (x*k+y) ∧ Verified p [x,y] (x*k+y)} := do
  let ⟨flow,proof⟩ ← derive fuel p
  let .test _ (.back _ (.bin .add _ (.lit k))) _ := flow.shape | none
  if h : flow.shape = countdown (increment k) ∧ flow.support false inputs = true ∧
      flow.support true (increment k :: live) = true then
    return ⟨k,fun x y bound fit =>
      proof _ _ _ (stride_runs h.1 h.2.1 h.2.2 x y bound fit)⟩
  else none

theorem stride_sound {fuel p k}
    (checked : (stride fuel p).map Subtype.val = some k)
    (x y : UInt64) (bound : x.toNat < 2^63) (fit : x.toNat*k.toNat + y.toNat < 2^63) :
    Entry (perceusCompileModule p) [x,y] (x*k+y) ∧ Verified p [x,y] (x*k+y) := by
  obtain ⟨⟨_,proof⟩,_,rfl⟩ := Option.map_eq_some_iff.mp checked
  exact proof x y bound fit

/-- A right-to-left fold over positive counters in descending order.
The symbolic transfer reads the current counter and accumulator. -/
def fold (op : Term) : Nat → UInt64 → UInt64
  | 0,y => y
  | n+1,y => fold op n (op.eval [(n+1).toUInt64,y])

theorem fold_runs {flow : Flow} {op : Term}
    (shape : flow.shape = countdown op)
    (stop : flow.support false inputs = true)
    (more : flow.support true live = true)
    (update : covered live op = true)
    (x y : UInt64) (sx : x.toNat < 2^63) (sy : y.toNat < 2^63) :
    Runs flow x y (fold op x.toNat y) := by
  induction hx : x.toNat generalizing x y with
  | zero =>
    have z : x = 0 := UInt64.toNat_inj.mp hx
    subst x
    exact exit shape stop sy
  | succ n ih =>
    have nz : x ≠ 0 := by intro h; subst x; simp at hx
    have inv := step_known hx sx sy
    have next := covered_sound inv update
    have word : (n+1).toUInt64 = x := by rw [← hx,Nat.toUInt64_eq,UInt64.ofNat_toNat]
    rw [fold,word]
    refine .step (a := x-1) (b := op.eval [x,y]) ⟨sx,sy,?_⟩ ?_
    · intro rest
      refine ⟨Flow.support_sound inv sx (by rw [show (x != 0) = true from bne_iff_ne.mpr nz]; exact more)
        rest,?_⟩
      rw [shape,countdown,Shape.eval,ite_eq_right (show counter.eval (x::y::rest) ≠ 0 from nz),
        Shape.eval,(next rest).2]
      rfl
    · exact ih (x-1) (op.eval [x,y]) (by rw [pred_nat hx]; omega) (next []).1 (pred_nat hx)

def boundedFold (fuel : Nat) (p : AnfModule) :
    Option {op : Term // ∀ x y : UInt64, x.toNat < 2^63 → y.toNat < 2^63 →
      Verified p [x,y] (fold op x.toNat y)} := do
  let ⟨flow,proof⟩ ← verify fuel p
  let .test _ (.back _ op) _ := flow.shape | none
  if h : flow.shape = countdown op ∧ flow.support false inputs = true ∧
      flow.support true live = true ∧ covered live op = true then
    return ⟨op,fun x y sx sy =>
      proof _ _ _ (fold_runs h.1 h.2.1 h.2.2.1 h.2.2.2 x y sx sy)⟩
  else none

theorem boundedFold_sound {fuel p op}
    (checked : (boundedFold fuel p).map Subtype.val = some op)
    (x y : UInt64) (sx : x.toNat < 2^63) (sy : y.toNat < 2^63) :
    Verified p [x,y] (fold op x.toNat y) := by
  obtain ⟨⟨_,proof⟩,_,rfl⟩ := Option.map_eq_some_iff.mp checked
  exact proof x y sx sy

end Sinter.Assurance.Lowering.ScalarFlow.Loop
