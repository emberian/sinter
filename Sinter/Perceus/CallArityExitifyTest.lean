-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.CallArityExitify
import Sinter.Perceus.Optimize

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
namespace Sinter.Perceus.CallArityTest

open CallArity Specialize

def add : AnfFunDecl :=
  {name := "add", params := [(0,.owned),(1,.owned)]
   body := .letVal 2 (.prim .add (.var 0) (.var 1)) (.ret (.var 2))}

def applyStep : AnfFunDecl :=
  {name := "apply", params := [(0,.owned),(1,.owned)]
   body := .letVal 2 (.applyN (.var 0) [.var 1]) (.ret (.var 2))}

def bench (e : AnfExp) : AnfModule :=
  ⟨[{name := "run", params := [(0,.owned)], body := e},add,applyStep],0⟩

def edit (e : AnfExp) : AnfExp := (callArityExitify (bench e)).funcs[0]!.body

def tail (a : AnfAtom) := AnfExp.letVal 4 (.applyN (.var 1) [a]) (.ret (.var 4))

def pap (b : AnfExp) := AnfExp.letVal 1 (.mkPap 1 2 [.var 0]) b

def choose := pap (.ifScalar (.var 0) (tail (.scalar 2)) (tail (.scalar 9)))

theorem exclusive :
    edit choose = .jp 0 [1000] (.tailCall 1 [.var 0,.var 1000])
      (.ifScalar (.var 0) (.jmp 0 [.scalar 2]) (.jmp 0 [.scalar 9])) ∧
    rcMeasure (bench choose) 40 = some (42,1) ∧
    rcMeasure (callArityExitify (bench choose)) 40 = some (42,0) ∧
    rcMeasure (callArityExitify (bench choose)) 0 = some (9,0) :=
  ⟨rfl,rfl,rfl,rfl⟩

def edge (arg : Nat) : AnfExp :=
  .jp 3 [5] (.ret (.var 5)) (pap
    (.letVal 4 (.applyN (.var 1) [.scalar 2]) (.jmp 3 [.var arg])))

/-- #tooth Transfer the result into the existing join. Transferring the
    closure itself would be an escape. -/
theorem joinResult :
    edit (edge 4) = .jp 3 [5] (.ret (.var 5))
      (.letVal 4 (.directCall 1 [.var 0,.scalar 2]) (.jmp 3 [.var 4])) ∧
    rcMeasure (callArityExitify (bench (edge 4))) 40 = some (42,0) ∧
    edit (edge 1) = edge 1 := ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms joinResult

theorem arityTwo :
    edit (.letVal 1 (.mkPap 1 2 []) (.cases 0
      [.mk 0 true [] (.letVal 2 (.applyN (.var 1) [.scalar 7,.scalar 8]) (.ret (.var 2)))]
      (some (.ret (.var 0))))) =
    .jp 0 [1000,1001] (.tailCall 1 [.var 1000,.var 1001]) (.cases 0
      [.mk 0 true [] (.jmp 0 [.scalar 7,.scalar 8])] (some (.ret (.var 0)))) := rfl

/-- #tooth One bad path vetoes the whole site. A second use, returning the
    closure, escaping in data, shadowing and wrong arities are all distinct. -/
theorem tooth_escape :
    let box := pap (.ifScalar (.var 0) (tail (.scalar 4))
      (.letVal 3 (.ctorBox 0 [.var 1]) (.ret (.var 3))))
    let twice := pap (.letVal 5 (.applyN (.var 1) [.scalar 3]) (tail (.var 5)))
    let short := pap (.letVal 2 (.applyN (.var 1) []) (.ret (.var 2)))
    let over := pap (.letVal 2 (.applyN (.var 1) [.scalar 1,.scalar 2]) (.ret (.var 2)))
    let shadow := pap (.letVal 1 (.atom (.scalar 0)) (tail (.scalar 0)))
    let missing := AnfExp.letVal 1 (.mkPap 1 2 [.var 7]) (tail (.scalar 0))
    edit box = box ∧ edit twice = twice ∧ edit short = short ∧ edit over = over ∧
    edit shadow = shadow ∧ edit missing = missing ∧
    edit (pap (.ret (.var 1))) = pap (.ret (.var 1)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def loop (r : AnfRhs) (entry : AnfExp := .jmp 5 [.var 0,.scalar 2]) : AnfExp :=
  .jp 5 [1,2] (.letVal 3 r
    (.ifScalar (.var 1)
      (.letVal 4 (.directCall 2 [.var 3,.var 2])
        (.letVal 5 (.prim .sub (.var 1) (.scalar 1)) (.jmp 5 [.var 5,.var 4])))
      (.ret (.var 2)))) entry

def fixed := AnfRhs.mkPap 1 2 [.var 0]

theorem once :
    (match edit (loop fixed) with
      | .letVal 3 (.mkPap ..) (.jp 6 [2] (.ret (.var 2))
          (.jp 5 _ (.ifScalar _ _ (.jmp 6 [.var 2])) _)) => true
      | _ => false) = true ∧
    rcMeasure (bench (loop fixed)) 4 = some (18,5) ∧
    rcMeasure (callArityExitify (bench (loop fixed))) 4 = some (18,1) :=
  ⟨rfl,rfl,rfl⟩

def exitCases : AnfExp :=
  .jp 7 [1,2] (.cases 1 [
    .mk 0 true [] (.letVal 3 (.prim .add (.var 2) (.var 2)) (.ret (.var 3))),
    .mk 1 false [4,5] (.ret (.var 5))]
    (some (.jmp 7 [.scalar 0,.var 2]))) (.jmp 7 [.var 0,.scalar 21])

theorem twoExits :
    edit exitCases =
      .jp 8 [2] (.letVal 3 (.prim .add (.var 2) (.var 2)) (.ret (.var 3)))
        (.jp 9 [5] (.ret (.var 5)) (.jp 7 [1,2]
          (.cases 1 [.mk 0 true [] (.jmp 8 [.var 2]),.mk 1 false [4,5] (.jmp 9 [.var 5])]
            (some (.jmp 7 [.scalar 0,.var 2]))) (.jmp 7 [.var 0,.scalar 21]))) ∧
    evalPureModule 32 (callArityExitify (bench exitCases)) [.scalar 5] = some (.scalar 42) ∧
    evalPureModule 32 (callArityExitify (bench exitCases))
      [.ctor 1 [.scalar 8,.scalar 9]] = some (.scalar 9) :=
  ⟨rfl,rfl,rfl⟩

/-- #tooth A missing free variable may be dormant. A colliding jump may
    be a transfer to an enclosing continuation. Neither is a closed exit. -/
theorem tooth_exit :
    let bad := AnfExp.jp 0 [1] (.ifScalar (.var 1) (.jmp 0 [.scalar 0]) (.ret (.var 2)))
      (.jmp 0 [.var 0])
    let collides := AnfExp.jp 0 [1] (.ifScalar (.var 1) (.jmp 0 [.scalar 0]) (.jmp 1 []))
      (.jmp 0 [.var 0])
    edit bad = bad ∧ edit collides = collides :=
  ⟨rfl,rfl⟩

def isFloated (e : AnfExp) := match edit e with | .letVal _ (.mkPap ..) _ => true | _ => false

/-- #tooth No speculative allocation in a skipped loop or branch, no
    floating an unused binding or a capture supplied by a backedge. -/
theorem tooth_float :
    let skipped := loop fixed (.ifScalar (.var 0) (.jmp 5 [.var 0,.scalar 2]) (.ret (.scalar 0)))
    let dead := AnfExp.jp 5 [1] (.letVal 3 fixed (.jmp 5 [.var 1])) (.jmp 5 [.var 0])
    let guarded := AnfExp.jp 5 [1] (.ifScalar (.var 1)
      (.letVal 3 fixed (.jmp 5 [.var 3])) (.ret (.var 1))) (.jmp 5 [.var 0])
    edit skipped = skipped ∧ edit dead = dead ∧ isFloated guarded = false ∧
    isFloated (loop (.mkPap 1 2 [.var 1])) = false ∧
    isFloated (loop (.mkPap 1 2 [.var 2])) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def fold : Carrier := ⟨5,1,1,2,3,4,5,6,7,8,.scalar 9,.var 0,.scalar 7⟩

theorem stateFold :
    edit fold.source = fold.target ∧
    rcMeasure (bench fold.source) 4 = some (22,5) ∧
    rcMeasure (callArityExitify (bench fold.source)) 4 = some (22,0) ∧
    (count (callArityExitify (bench fold.source))).pap = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- #tooth The final application cannot read the removed action. -/
theorem tooth_carrier :
    let bad := {fold with finalArg := .var fold.first}
    (carried [0] bad.source).isNone = true := rfl

def counted (cap : AnfAtom) :=
  let step := AnfExp.letVal 4 (.mkPap 1 2 [cap])
    (.letVal 5 (.directCall 2 [.var 4,.var 2])
      (.letVal 6 (.prim .add (.var 1) (.scalar 1)) (.jmp 0 [.var 6,.var 5])))
  AnfExp.jp 0 [1,2] (countedBody 1 2 3 (.var 0) step) (.jmp 0 [.scalar 0,.scalar 3])

theorem positiveTrip :
    let raw := bench (counted (.var 0))
    let opt := callArityExitify raw
    (match opt.funcs[0]!.body with
      | .ifScalar (.var 0) (.letVal 4 (.mkPap ..) (.jp ..)) (.ret (.scalar 3)) => true
      | _ => false) = true ∧
    rcMeasure raw 0 = some (3,0) ∧ rcMeasure opt 0 = some (3,0) ∧
    rcMeasure raw 4 = some (19,4) ∧ rcMeasure opt 4 = some (19,1) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- #tooth A changing index must remain in the step. -/
theorem tooth_index :
    let raw := bench (counted (.var 1))
    let opt := callArityExitify raw
    rcMeasure opt 0 = some (3,0) ∧ rcMeasure opt 4 = some (9,4) :=
  ⟨rfl,rfl⟩

/-- #tooth Even a syntactically eligible step stays under a known false
    entry predicate. -/
theorem tooth_zero :
    let e := countedBody 1 2 3 (.scalar 0) (.letVal 4 fixed (.jmp 0 [.var 1,.var 4]))
    (tryFloat 8 0 [0] [1,2] e [.scalar 0,.scalar 3]).isNone = true := rfl

#trjitt_verify_axioms tooth_zero

theorem pureConstant :
    let r := AnfRhs.prim .add (.scalar 1) (.scalar 2)
    let body := AnfExp.letVal 2 r (.ifScalar (.var 1) (.jmp 3 [.scalar 0]) (.ret (.var 2)))
    let e := AnfExp.jp 3 [1] body (.jmp 3 [.var 0])
    (match edit e with | .letVal 2 (.prim ..) (.jp ..) => true | _ => false) = true ∧
    evalPureModule 32 (callArityExitify (bench e)) [.scalar 1] = some (.scalar 3) :=
  ⟨rfl,rfl⟩

#trjitt_verify_axioms positiveTrip
#trjitt_verify_axioms tooth_index
#trjitt_verify_axioms pureConstant
#trjitt_verify_axioms exclusive
#trjitt_verify_axioms arityTwo
#trjitt_verify_axioms tooth_escape
#trjitt_verify_axioms once
#trjitt_verify_axioms twoExits
#trjitt_verify_axioms tooth_exit
#trjitt_verify_axioms tooth_float
#trjitt_verify_axioms stateFold
#trjitt_verify_axioms tooth_carrier

end Sinter.Perceus.CallArityTest
