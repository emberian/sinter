-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationProject
set_option autoImplicit false
namespace Sinter.Perceus.ObservationProject.Test

-- Follow an array of parent links. Return both the root and an array
-- compressed along the visited path. Exercise both field conventions.
private def walk (s : Side) (outOfBounds := false) : AnfFunDecl :=
  let done := AnfExp.letVal 4 (.ctorBox 0 (s.pair (.var 2) (.var 0))) (.ret (.var 4))
  let w : Write := ⟨6,7,if outOfBounds then .scalar 99 else .var 1,8,9⟩
  let more := AnfExp.letVal 5 (.directCall 0 [.var 0,.var 2])
    (.cases 5 [.mk 0 false (s.pair 6 7) (w.suffix s)] none)
  {name := "chase",params := [(0,.owned),(1,.owned)],body :=
    .letVal 2 (.arrayGet 0 (.var 1) none) (
    .letVal 3 (.prim .eq (.var 1) (.var 2)) (.ifScalar (.var 3) done more))}

private def client (k : AnfExp) : AnfFunDecl :=
  {name := "client",params := [(0,.owned),(1,.owned)],
    body := .letVal 2 (.directCall 0 [.var 0,.var 1]) k}

private def getter (s : Side) := client (.letVal 3 (.projField 2 s.index) (.ret (.var 3)))

private def fixture (s : Side) (miss := false) : AnfModule :=
  ⟨[walk s miss,getter s,
    client (.cases 2 [.mk 0 false (s.pair 3 4) (.ret (.var 3))] none),
    client (.cases 2 [.mk 0 false (s.pair 3 4) (.ret (.var 4))] none),
    client (.ret (.var 2))],0⟩

private def data : PureVal := .array [.scalar 1,.scalar 2,.scalar 2]

private def test (s : Side) (miss : Bool) : Bool := Id.run do
  let m := fixture s miss
  let (out,rs) := analyze m
  let some r := rs[0]? | return false
  unless rs.size == 1 && r.source == 0 && r.worker == 5 && r.side == s &&
      r.clients == 2 && out.funcs.length == 6 do return false
  let compressed := if miss then data else PureVal.array [.scalar 2,.scalar 2,.scalar 2]
  let pair := PureVal.ctor 0 (s.pair (.scalar 2) compressed)
  for code in [m,out] do
    for (i,expected) in [(0,pair),(1,.scalar 2),(2,.scalar 2),(3,compressed),(4,pair)] do
      let got := evalPureModule 100 {code with entryFunc := i} [data,.scalar 0]
      if got != some expected then return false
      -- A partial read on an invalid link must still fail.
      if (evalPureModule 100 {code with entryFunc := i} [data,.scalar 3]).isSome then return false
  return (analyze out).2.isEmpty

#guard test .first false && test .second false && test .first true && test .second true
#print axioms Write.project
#print axioms unwind_project

private def rejects (d : AnfFunDecl) (c : AnfFunDecl) : Bool :=
  (analyze ⟨[d,c],1⟩).2.isEmpty

-- Later access through a join, escaping the pair, and an arm using
-- both fields all forbid this specialization.
#guard rejects (walk .first) (client (.letVal 3 (.projField 2 0)
    (.jp 0 [] (.ret (.var 2)) (.jmp 0 []))))
#guard rejects (walk .first) (client (.ret (.var 2)))
#guard rejects (walk .first) (client (.cases 2 [.mk 0 false [3,4]
    (.letVal 5 (.ctorBox 0 [.var 4,.var 3]) (.ret (.var 5)))] none))

-- Preserve unknown effects, nonuniform exit shapes, and raw layouts.
#guard rejects {(walk .first) with body := .letVal 20 (.directCall 1 []) (walk .first).body}
    (getter .first)
#guard rejects {(walk .first) with body := .ifScalar (.var 1) (walk .first).body (.ret (.var 0))} (getter .first)
#guard rejects {(walk .first) with signature := .words [0]} (getter .first)

end Sinter.Perceus.ObservationProject.Test
