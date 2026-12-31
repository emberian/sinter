/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarVerify

/-! Closed checks of production scalar compilation. The inferred
expression is independent of any particular input words. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
namespace Sinter.Assurance.Lowering.ScalarFlow.Generate
open Ir Perceus

namespace Combine

def program : AnfModule := ⟨[{
  name := "combine", params := [(0,.owned),(1,.owned)],
  signature := .scalars [0,1,2,3,4,5] true,
  body := .jp 5 [4]
    (.letVal 5 (.prim .mul (.var 4) (.scalar 3)) (.ret (.var 5)))
    (.letVal 2 (.prim .mul (.var 0) (.var 1))
      (.ifScalar (.var 2)
        (.letVal 3 (.prim .add (.var 2) (.scalar 7)) (.jmp 5 [.var 3]))
        (.jmp 5 [.scalar 11])))}],0⟩

def formula :=
  let t := Term.bin .mul (.arg 0) (.arg 1)
  Shape.test t (.ret (.bin .mul (.bin .add t (.lit 7)) (.lit 3)))
    (.ret (.bin .mul (.lit 11) (.lit 3)))

theorem generated : (uniform 64 program (2^30)).map Subtype.val = some (2,formula) := by
  witness_refl

/-- Both arms feed a shared continuation through its block parameter. -/
theorem verified (x y : UInt64) (hx : x.toNat ≤ 2^30) (hy : y.toNat ≤ 2^30) :
    Verified program [x,y] ((if x*y = 0 then 11 else x*y+7)*3) := by
  have h := uniform_sound generated [x,y] rfl (by simp [hx,hy])
  by_cases zero : x*y = 0 <;> simpa [formula,Shape.eval,Term.eval,evalAnfPrim,zero] using h

/-- Refuse a budget too small to reach the join and a range that
allows the final tagged result to lose bit 63. -/
theorem rejects :
    (verify 3 program).isNone = true ∧
    (uniform 64 program (2^31)).isNone = true := by
  exact ⟨by witness_refl,by witness_refl⟩

end Combine

/-- In the existing scalar regression the carry controls an equality
test. The full unsigned interval is one input too large for this chain. -/
theorem carry_boundary :
    (uniform 32 Scalar.overflow (2^63-2)).isSome = true ∧
    (uniform 32 Scalar.overflow (2^63-1)).isNone = true := by
  exact ⟨by witness_refl,by witness_refl⟩

namespace Mask

def program : AnfModule := ⟨[{
  name := "mask", params := [(0,.owned),(1,.owned)],
  signature := .scalars [0,1,2,3,4,5] true,
  body := .jp 5 [4] (.ret (.var 4))
    (.letVal 2 (.prim .bitAnd (.var 0) (.var 1)) (.jmp 5 [.var 2]))}],0⟩

theorem generated : (uniform 32 program (2^63-1)).map Subtype.val =
    some (2,.ret (.bin .bitAnd (.arg 0) (.arg 1))) := by witness_refl

theorem verified (x y : UInt64) (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    Verified program [x,y] (x &&& y) := by
  exact uniform_sound generated [x,y] rfl (by simp; omega)

end Mask
end Sinter.Assurance.Lowering.ScalarFlow.Generate
