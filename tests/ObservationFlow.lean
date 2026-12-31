-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationFlow

set_option autoImplicit false
namespace Sinter.Perceus.ObservationFlow.Tests

private def fn (ps : List Nat) (body : AnfExp) : AnfFunDecl :=
  {name := "fixture", params := ps.map (·,.owned), body}

-- Two clients of the same mutually recursive pair. One result is
-- forwarded through a join, the other through an alias. The initial
-- parameters live in a separate namespace from all later bindings.
private def cycle : AnfModule := {funcs := [
  fn [0,1] <|
    .ifScalar (.var 0)
      (.jp 7 [1]
        (.letVal 8 (.projField 1 2) (.ret (.var 8)))
        (.letVal 2 (.directCall 1 [.var 0,.var 1]) (.jmp 7 [.var 2])))
      (.letVal 2 (.directCall 2 [.var 0,.var 1])
        (.letVal 3 (.atom (.var 2))
          (.letVal 4 (.readResult 3 (some 0) false) (.ret (.var 4))))),
  fn [0,1] (.tailCall 2 [.var 0,.var 1]),
  fn [0,1] <| .ifScalar (.var 0) (.ret (.var 1))
    (.letVal 2 (.directCall 1 [.var 0,.var 1]) (.ret (.var 2)))]}

#guard (infer? cycle).any fun s =>
  (s.result 0).whole && (s.call 0).fields == 4 && (s.call 1).fields == 1 &&
  (s.result 1).fields == 5 && (s.result 2).fields == 5 &&
  (s.formal 0 1).fields == 5 && !(s.formal 0 1).tag &&
  (s.formal 1 0).whole && (s.call 2).fields == 5 && (s.call 3).fields == 5 &&
  -- Tampering with just the result of the first worker breaks closure.
  !(constraints s.graph).check (s.values.setIfInBounds (resultId s.graph 1) {})

#guard (infer? cycle [1]).any fun s =>
  (s.result 1).whole && (s.result 2).whole && (s.formal 0 1).whole &&
  (s.call 0).fields == 4 && (s.call 1).fields == 1 &&
  (s.binding s.graph.bindings.size).whole && (s.formal 1 2).whole &&
  (s.result 3).whole && (s.call 4).whole

-- Multiple consumers of one execution. Even if the tag is known at
-- construction, the analysis must keep the discriminator use distinct.
private def multiple : AnfModule := {funcs := [
  fn [0,1,2] <| .letVal 3 (.directCall 1 [.var 0,.var 1,.var 2])
    (.letVal 4 (.projField 3 2)
      (.cases 3 [.mk 7 false [5,6,7]
        (.letVal 8 (.ctorBox 0 [.var 5,.var 4]) (.ret (.var 8)))] none)),
  fn [0,1,2] (.letVal 3 (.ctorBox 7 [.var 0,.var 1,.var 2]) (.ret (.var 3)))]}

#guard (infer? multiple).any fun s =>
  (s.call 0).tag && (s.call 0).fields == 5 && !(s.call 0).whole &&
  (s.formal 0 0).whole && (s.formal 0 1).dead && (s.formal 0 2).whole

private def entry (body : AnfExp) : AnfModule :=
  {funcs := [fn [0] body, fn [0,1] (.ret (.var 0))]}

#guard (infer? (entry (.letVal 1 (.mkPap 1 2 [.var 0]) (.ret (.var 1))))).any fun s =>
  (s.result 1).whole && (s.formal 0 0).whole
#guard (infer? (entry (.letVal 1 (.applyN (.var 0) []) (.ret (.var 1))))).any fun s =>
  (s.result 1).whole && (s.formal 0 0).whole
#guard (infer? (entry (.letVal 1 (.projField 0 64) (.ret (.var 1))))).any fun s =>
  (s.formal 0 0).whole && (s.formal 0 0).needs 64
#guard (infer? (entry (.letVal 1 (.projField 0 63) (.ret (.var 1))))).any fun s =>
  !(s.formal 0 0).whole && (s.formal 0 0).needs 63 && !(s.formal 0 0).needs 64
#guard (infer? (entry (.ret (.var 3)))).isNone
#guard (infer? (entry (.tailCall 1 [.var 0]))).isNone
#guard (infer? (entry (.tailCall 2 [.var 0]))).isNone
#guard (infer? cycle [3]).isNone

-- Exceed small iteration limits in both directions along the chain.
-- The pin on the final result propagates to every worker result, then
-- the final formal transmits demand back through all argument edges.
private def chain (depth : Nat) : AnfModule :=
  let root := fn [0] <| .letVal 1 (.directCall 1 [.var 0])
    (.letVal 2 (.readResult 1 none false) (.ret (.var 2)))
  let forward := (List.range depth).map fun i => fn [0] (.tailCall (i+2) [.var 0])
  {funcs := root :: forward ++ [fn [0] (.ret (.var 0))]}

#guard (infer? (chain 96)).any fun s =>
  (s.formal 0 0).tag && !(s.formal 0 0).whole && (s.formal 0 0).fields == 0 &&
  (List.range 97).all (fun i => (s.result (i+1)).tag && !(s.result (i+1)).whole)

-- A join loop can carry a new field demand back to the initial jump.
private def swapLoop : AnfModule := {funcs := [
  fn [0,1,2] (.jp 5 [3,4]
    (.ifScalar (.var 2)
      (.jmp 5 [.var 4,.var 3])
      (.letVal 5 (.projField 3 2) (.ret (.var 5))))
    (.jmp 5 [.var 0,.var 1]))]}

#guard (infer? swapLoop).any fun s =>
  (s.formal 0 0).fields == 4 && (s.formal 0 1).fields == 4 && (s.formal 0 2).whole

end Sinter.Perceus.ObservationFlow.Tests
