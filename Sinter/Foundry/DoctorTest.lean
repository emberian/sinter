/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.Doctor

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000
namespace Sinter.Foundry.DoctorTest
open Sinter.Perceus Sinter.Ir Sinter.Backend Doctor

local macro "#tooth " name:ident " : " prop:term : command =>
  `(theorem $name : $prop := by decide +kernel)

private def analyze (body : AnfExp) :=
  sourceFindings 0 {name := "probe",params := [(0,.owned),(1,.owned)],body}

private def has (xs : List Finding) (kind : String) := xs.any (·.cause.kind == kind)

private def update (v : Nat) : AnfExp :=
  .jp 7 [4] (.letVal 5 (.arrayLen 4) (.ret (.var 5)))
    (.dup 0 (.letVal 3 (.arrayPushCow 0 (.var 1)) (.jmp 7 [.var v])))

#tooth cow_join :
  ((analyze (update 0)).any fun row => match row.cause with
    | .cow p 0 q 4 => p.dst == some 3 && q.dst == some 5 && q.path.joins == [7]
    | _ => false) = true ∧
  has (analyze (update 3)) "cow_hazard" = false

private def textUpdate (v : Nat) : AnfExp :=
  .letVal 2 (.runtimeCall (.bytes .pushChar) [.var 0,.var 1])
    (.letVal 3 (.runtimeCall (.bytes .length) [.var v]) (.ret (.var 3)))

#tooth cow_straight :
  has (analyze (textUpdate 0)) "cow_hazard" = true ∧
  has (analyze (textUpdate 2)) "cow_hazard" = false ∧
  has (analyze (.reset 3 0 1 [2] (.ret (.var 0)))) "cow_hazard" = true ∧
  has (analyze (.ifScalar (.var 1) (.letVal 3 (.arrayPushCow 0 (.scalar 2)) (.ret (.var 3)))
    (.ret (.var 0)))) "cow_hazard" = false

private def pairArray (tag : UInt16) : AnfExp :=
  .letVal 2 (.ctorBox 0 [.scalar 1,.scalar 2])
    (.letVal 3 (.ctorBox tag [.scalar 3,.scalar 4])
      (.letVal 4 (.mkArray [.var 2,.var 3]) (.ret (.var 4))))

#tooth boxed_rows :
  ((analyze (pairArray 0)).any fun f => match f.cause with
    | .boxed _ 0 2 24 => true
    | _ => false) = true ∧
  has (analyze (pairArray 1)) "boxed_struct_array" = false ∧
  has (analyze (.letVal 4 (.runtimeCall (.flat 2 .literal)
    [.scalar 1,.scalar 2,.scalar 3,.scalar 4]) (.ret (.var 4)))) "boxed_struct_array" = false

private def loop (r : AnfRhs) (back := true) : AnfExp :=
  .jp 9 [2] (.letVal 3 r (if back then .jmp 9 [.var 3] else .ret (.var 3))) (.jmp 9 [.var 1])

#tooth closure_loop :
  ((analyze (loop (.applyN (.var 0) [.var 2]))).any fun f => match f.cause with
    | .closure _ reason _ => reason == "higher_order_param"
    | _ => false) = true ∧
  has (analyze (loop (.mkPap 0 2 [.var 2]))) "loop_closure_alloc" = true ∧
  has (analyze (loop (.papData 0 [(0,1)] 2 [.var 2]))) "loop_closure_alloc" = true ∧
  has (analyze (loop (.dispatch [(0,1)] (.var 0) [.var 2]))) "loop_closure_alloc" = true ∧
  has (analyze (loop (.directCall 1 [.var 2]))) "loop_closure_alloc" = false ∧
  has (analyze (loop (.applyN (.var 0) [.var 2]) false)) "loop_closure_alloc" = false

private def recycled (extra : List AnfAtom := []) : AnfExp :=
  .jp 9 [2] (.reset 3 2 2 [4,5] (.letVal 6 (.reuseCtor 3 0 ([.var 5,.var 4] ++ extra))
    (.jmp 9 [.var 6]))) (.jmp 9 [.var 0])

#tooth slab_loop :
  ((analyze (loop (.ctorBox 0 [.var 2,.scalar 3]))).any fun f => match f.cause with
    | .deficit _ ns 32 => ns == [0,1,0,0,0,0,0,0,0]
    | _ => false) = true ∧
  has (analyze (recycled [])) "loop_slab_deficit" = false ∧
  has (analyze (recycled [.scalar 1])) "loop_slab_deficit" = false ∧
  has (analyze (recycled [.scalar 1,.scalar 2])) "loop_slab_deficit" = true ∧
  has (analyze (loop (.ctorBox 0 [.var 2,.scalar 3]) false)) "loop_slab_deficit" = false

-- The true edge cycles, the other edge returns. The repair uses a word
-- operation instead of a call to the exact arithmetic runtime.
private def arithmetic (slow : Bool) : SinterFunc :=
  let op := if slow then SinterSlot.call .i64 2 3 0 0 2 1 else .alu .mul64 2 0 0
  SinterFunc.ofSlots "arith" 1 .i64 #[.i64,.tok,.i64,.tok,.tok,.tok]
    #[⟨0,1,0,1,5⟩,⟨1,4,0,0,1⟩,⟨4,5,0,0,4⟩]
    #[.br 1 0 0 5,.observePt 42 1,op,.brCond 2 1 0 0 2 0 0 (if slow then 3 else 1),
      .ret .i64 2 4] #[0,0]

private def slowFindings (slow : Bool) (rt : Nat := 1) :=
  let f := arithmetic slow
  let callee := SinterFunc.ofSlots "nat_mul_slow" 2 .i64 #[.i64,.i64,.tok,.i64]
    #[⟨0,2,0,2,2⟩] #[.alu .mul64 3 0 1,.ret .i64 3 2] #[0,1]
  nativeFindings {funcs := #[callee,f],entryFunc := 1} rt 0 f default default

#tooth bignat_loop :
  ((slowFindings true).any fun f => match f.cause with
    | .slow [(c,name)] => c.block == 1 && c.pc == 2 && name == "nat_mul_slow" && f.headers == [1]
    | _ => false) = true ∧
  has (slowFindings true 0) "bignat_slow_in_loop" = false ∧
  has (slowFindings false) "bignat_slow_in_loop" = false

private def pressure (n : Nat) :=
  let regs := (List.range n).map Nat.toUInt16 |>.toArray
  let f := SinterFunc.ofSlots "many" n.toUInt8 .i64 ((Array.replicate n .i64).push .tok)
    #[⟨0,1,0,n.toUInt8,n.toUInt16⟩] #[.tailCall 0 0 n.toUInt8 n.toUInt16] regs
  -- All arguments are simultaneously live at the transfer. Place the
  -- excess arguments in consecutive slots, just as on a frame boundary.
  let plan := fun (gprs : Nat) => AllocPlan.mk (min n gprs).toUInt8 0 (n-gprs).toUInt16 0
    ((regs.map fun i => if i.toNat < gprs then RegLoc.physGpr i.toUInt8
      else .spill (i.toNat-gprs).toUInt16).push .erased) []
  nativeFindings {funcs := #[f],entryFunc := 0} 0 0 f (plan 9) (plan 16)

#tooth spills :
  ((pressure 11).any fun f => match f.cause with
    | .spill _ 11 x a => x.slots == 2 && x.count == 2 && x.reloads == 2 && a.count == 0
    | _ => false) = true ∧
  has (pressure 8) "register_spill_cliff" = false

#tooth ranking :
  let rows := analyze (pairArray 0) ++ analyze (update 0)
  (rank rows 1).map (·.cause.kind) = ["cow_hazard"] ∧ (rank rows 0).isEmpty = true

end Sinter.Foundry.DoctorTest
