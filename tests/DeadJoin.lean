-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Anf

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

namespace Sinter.Perceus.DeadJoinTest
open Sinter.Ir

private def run (body : AnfExp) : AnfModule :=
  perceusCompileModule ⟨[{name := "loop",params := [],body}],0⟩ true

private def back : AnfExp := .jmp 7 [.var 0]
private def done : AnfExp := .ret (.scalar 37)

/-- A back edge alone cannot enter this join. Lowering it would leave
    an unreachable, cyclic SSA component with block parameters. -/
theorem unentered :
    (match (run (.jp 7 [0] back done)).funcs with
      | [{body := .ret (.scalar 37), ..}] => true
      | _ => false) = true := by decide +kernel

private def step : AnfExp := .ifScalar (.var 0) (.jmp 7 [.scalar 0]) done
private def nested : AnfExp :=
  .jp 7 [0] step (.jp 9 [1] (.jmp 7 [.var 1]) (.jmp 9 [.scalar 1]))

/-- The initial edge can be the body of a different join. -/
theorem nestedEntry :
    (match evalPureModule 32 (run nested) [] with
      | some (.scalar 37) => true
      | _ => false) = true := by decide +kernel

/-- A branch hidden inside another dead join should vanish first. -/
theorem transitive :
    (match (run (.jp 7 [0] back (.jp 9 [1] (.jmp 7 [.var 1]) done))).funcs with
      | [{body := .ret (.scalar 37), ..}] => true
      | _ => false) = true := by decide +kernel

#guard checkModuleWf (lowerAnfToSinterModule (run (.jp 7 [0] back done)))
#guard checkModuleWf (lowerAnfToSinterModule (run nested))

end Sinter.Perceus.DeadJoinTest
