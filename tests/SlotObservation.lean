-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Anf
import Sinter.Perceus.RcSound
set_option autoImplicit false
namespace SlotObservation
open Sinter.Perceus

private def miss := AnfExp.ret (.var 0)
private def tag (use : AnfExp) :=
  AnfExp.cases 2 [.mk 0 true [] miss,.mk 1 false [3] use] none
private def tagOK (k : AnfExp) := slotTag {} 0 2 (.build k) k
#guard tagOK (tag (.letVal 4 (.arraySetCow 0 (.scalar 0) (.scalar 0)) (.ret (.var 4))))
#guard !tagOK (tag (.ret (.var 3)))
#guard !tagOK (tag (.ret (.var 2)))
#guard !tagOK (.cases 2 [.mk 1 false [3] (.ret (.scalar 0))] none)
#guard !slotTag (JoinEnv.push {} 9 [2]) 0 2 (.build (tag miss)) (tag miss)

theorem tagOwner (j : JoinEnv) (a x : Nat) (i : LiveInfo) (e : AnfExp)
    (h : slotTag j a x i e = true) : liveWithJps j i a = true := by
  cases e <;> simp only [slotTag] at h <;> try contradiction
  rename_i s arms fb
  cases fb <;> simp only [Bool.and_eq_true] at h
  · exact h.1.2
  · contradiction

private def send (a := 2) :=
  AnfExp.letVal 4 (.arrayGet a (.scalar 0)) (.jmp 5 [.var 4])
private def source := AnfExp.ifScalar (.var 1)
  (.letVal 2 (.projField 0 0) (send 2)) (.jmp 5 [.scalar 0])
private def seen (tail : AnfExp) := AnfExp.cases 3 [
  .mk 0 true [] miss,.mk 1 false [6] (.letVal 7 (.projField 6 1) tail)] none
private def cmp (k : AnfExp) :=
  AnfExp.letVal 8 (.runtimeCall (.numeric .lt) [.var 7,.scalar 12]) k
private def use := seen (cmp (.ifScalar (.var 8) miss miss))
private def accept (u b : AnfExp) := slotJoin 5 [0] [3] u b

#guard accept use source
#guard !slotJoin 5 [] [3] use source
#guard !accept use (send 9)
#guard !accept use (.ifScalar (.var 1) source (.jmp 5 [.var 0]))
#guard !accept use (.letVal 2 (.arraySetCow 0 (.scalar 0) (.scalar 0)) (send 2))
#guard !accept use (.letVal 2 (.directCall 9 [.var 0]) (send 2))
#guard !accept use (.letVal 0 (.projField 0 0) (send 0))
#guard !accept (seen (cmp (.ret (.var 6)))) source
#guard !accept (seen (cmp (.ret (.var 7)))) source
#guard !accept (seen (cmp (.ifScalar (.var 8) miss (.jmp 5 [.scalar 0])))) source
#guard !accept (seen (cmp (.ret (.var 8)))) source
#guard accept (.jp 9 [10] miss (seen (.jmp 9 [.var 7]))) source
#guard !accept (.jp 9 [10] miss (seen (.jmp 9 [.var 6]))) source

private def input : AnfModule := ⟨[{
  name := "consume",params := [(0,.owned),(1,.owned)],nextFreshId := 9
  body := .jp 5 [3] use source}],0⟩

-- The native loan removes the retain/reset pair at this jump. The
-- boxed arithmetic fallback still acquires its own projected operand.
#guard match (perceusCompileModule input true).funcs[0]!.body with
  | .jp _ _ (.cases _ [_,.mk _ _ _ (.letVal 7 _ (.dup 7 _) _)] _)
      (.ifScalar _ (.drop 1 (.letVal _ _ (.letVal _ _ (.jmp 5 [.var 4]) _) _)) _) => true
  | _ => false

-- The reference route retains its linear calling convention.
#guard match (perceusCompileModule input).funcs[0]!.body with
  | .jp _ _ (.cases _ [_,.mk _ _ _ (.reset ..)] _) _ => true
  | _ => false
end SlotObservation
