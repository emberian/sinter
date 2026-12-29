-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Splice.GF128

set_option autoImplicit false
namespace Sinter.Splice

inductive Op where
  | copy | swap | xor | pmul
  deriving DecidableEq, Repr

def swap64 (x : F) : F := lo x ++ hi x

def Op.eval (op : Op) (d s : F) : F :=
  match op with
  | .copy => s
  | .swap => swap64 s
  | .xor => d ^^^ s
  | .pmul => clmul64 (lo d) (lo s)

structure Instr (α : Type) where
  op : Op
  dst : α
  src : α
  deriving Repr

variable {α : Type}

def Instr.step [DecidableEq α] (i : Instr α) (v : α → F) : α → F :=
  fun r => if r = i.dst then i.op.eval (v i.dst) (v i.src) else v r

def interpret [DecidableEq α] (p : List (Instr α)) (v : α → F) := p.foldl (fun a i => i.step a) v

theorem bits_append {n : Nat} (x y : BitVec n) (i : Nat) :
    BitVec.getLsbD (w := no_index (n+n)) (x ++ y) i = if i < n then y.getLsbD i else x.getLsbD (i-n) :=
  BitVec.getLsbD_append
#trjitt_verify_axioms bits_append

theorem swap_lo (x : F) : lo (swap64 x) = hi x := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i h
  change ((lo x ++ hi x).extractLsb' 0 64).getLsbD i = _
  rw [BitVec.getLsbD_extractLsb', bits_append (lo x) (hi x)]
  simp [h]

theorem swap_eq (x : F) : swap64 x = (x <<< 64) ^^^ widen (hi x) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i h
  unfold swap64
  rw [bits_append (lo x) (hi x)]
  by_cases e : i < 64
  · simp [bits_append, ← BitVec.getLsbD_eq_getElem, swap64, widen, e, h]
  · simp [bits_append, ← BitVec.getLsbD_eq_getElem, swap64, lo, widen, e, h, show i - 64 < 64 by omega, BitVec.getLsbD_of_ge (hi x) i (by omega)]

/-- Swapping already contributes one copy of the outgoing high limb.
The constant for this particular reduction schedule is therefore 0x86. -/
theorem fold_swap (x : F) :
    swap64 x ^^^ clmul64 (hi x) 0x86 = fold64 x := by
  rw [fold64, swap_eq, BitVec.xor_assoc, clmul64_eq, clmul64_eq,
      show widen 0x87 = (1 : F) ^^^ widen 0x86 by rfl, Poly.add_right, Poly.mul_one]

#trjitt_verify_axioms swap_lo
#trjitt_verify_axioms swap_eq
#trjitt_verify_axioms fold_swap
end Sinter.Splice
