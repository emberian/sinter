-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationPathAnswers

set_option autoImplicit false
namespace Sinter.Perceus.ObservationPaths.Tests

private def fn (ps : List Nat) (body : AnfExp) : AnfFunDecl :=
  {name := "fixture", params := ps.map (·,.owned), body}

-- ((a,b),c)
private def produce := fn [0,1,2] <|
  .letVal 3 (.ctorBox 0 [.var 0,.var 1])
    (.letVal 4 (.ctorBox 0 [.var 3,.var 2]) (.ret (.var 4)))

private def ask := AnfRhs.directCall 1 [.var 0,.var 1,.var 2]

-- Four calls in one client. The first question goes through an alias
-- and a join, the second through a returned slot. The third consumes
-- the entire result. The fourth combines two fields and a nested tag.
private def clients : AnfModule := {funcs := [
  fn [0,1,2] <| .letVal 3 ask (.letVal 4 (.atom (.var 3))
    (.jp 8 [5]
      (.letVal 6 (.projField 5 0)
      (.letVal 7 (.projField 6 0)
      (.letVal 8 ask
      (.letVal 9 (.readResult 8 (some 0) false)
      (.letVal 10 (.projField 9 1)
      (.letVal 11 ask
      (.letVal 12 ask
      (.letVal 13 (.projField 12 0)
      (.letVal 14 (.projField 13 0)
      (.letVal 15 (.projField 13 1)
      (.letVal 16 (.readResult 13 none false)
      (.letVal 17 (.ctorBox 0 [.var 7,.var 10,.var 11,.var 14,.var 15,.var 16])
        (.ret (.var 17))))))))))))))
      (.jmp 8 [.var 4]))),
  produce]}

#guard (infer? clients).any fun s =>
  (s.call 0).single? == some [0,0] &&
  (s.call 1).single? == some [0,1] &&
  (s.call 2).whole && (s.result 1).whole &&
  (s.call 3).single?.isNone && (s.call 3).tags == [[0]] &&
  (s.call 3).paths.contains [0,0] && (s.call 3).paths.contains [0,1] &&
  (s.call 3).paths.length == 2 && !(s.call 3).whole

-- Exercise the same queries on the actual pure evaluation. The two
-- narrow answers differ and the whole client still receives both.
#guard Id.run do
  let some s := infer? clients | return false
  let some left := (s.call 0).single? | return false
  let some right := (s.call 1).single? | return false
  let args : List PureVal := [.scalar 17,.scalar 29,.scalar 42]
  let some pair := evalPureModule 64 {clients with entryFunc := 1} args | return false
  let some a := observe left false pair | return false
  let some b := observe right false pair | return false
  let some t := observe [0] true pair | return false
  return a == .scalar 17 && b == .scalar 29 && t == .scalar 0 &&
    (observe [0,2] false pair).isNone &&
    evalPureModule 64 clients args == some (.ctor 0 [a,b,pair,a,b,t])

-- The original mask agrees at all three partial sites. It cannot detect
-- replacing the second demand with the first. The path checker must.
#guard (ObservationFlow.infer? clients).any fun s =>
  [0,1,3].all fun i => s.call i == ObservationFlow.Demand.field 0
#guard Id.run do
  let some s := infer? clients | return false
  let some c := s.graph.calls[1]? | return false
  let wrong := s.values.setIfInBounds (ObservationFlow.callId s.graph c) (s.call 0)
  return !check (ObservationFlow.constraints s.graph) wrong

-- Assemble a different pair around the call and forward it to a reader.
-- Peel exactly one path segment on the way back out of that pair.
private def wrap : AnfModule := {funcs := [
  fn [0,1,2] <| .letVal 3 ask
    (.letVal 4 (.ctorBox 0 [.var 0,.var 3]) (.tailCall 2 [.var 4])),
  produce,
  fn [0] <| .letVal 1 (.projField 0 1)
    (.letVal 2 (.projField 1 0)
    (.letVal 3 (.projField 2 1) (.ret (.var 3))))]}

#guard (infer? wrap).any fun s =>
  (s.formal 2 0).single? == some [1,0,1] && (s.call 0).single? == some [0,1] &&
  (s.result 1).single? == some [0,1] && (s.formal 0 0).dead &&
  (s.formal 0 1).whole && (s.formal 0 2).dead
#guard (infer? wrap [1]).any fun s =>
  (s.call 0).single? == some [0,1] && (s.result 1).whole && (s.formal 0 2).whole &&
  (s.formal 0 3).whole && (s.call 2).whole && (s.result 3).whole

-- A constructor arm binds both fields. Only its first binder is read,
-- and the tag obligation cannot be dropped to claim a singleton.
private def byArm : AnfModule := {funcs := [
  fn [0,1,2] <| .letVal 3 ask
    (.cases 3 [.mk 0 false [4,5] (.letVal 6 (.projField 4 1) (.ret (.var 6)))] none),
  produce]}

#guard (infer? byArm).any fun s =>
  (s.call 0).paths == [[0,1]] && (s.call 0).tags == [[]] &&
  (s.call 0).single?.isNone && (s.formal 0 1).whole &&
  (s.formal 0 0).dead && (s.formal 0 2).dead

-- Demands 1, 0.1, 0.0.1, ... pass through the join's back edge.
-- A truncated list would be unsound here.
private def growing : AnfModule := {funcs := [
  fn [0,1] <| .jp 9 [2]
    (.ifScalar (.var 0)
      (.letVal 3 (.projField 2 0) (.jmp 9 [.var 3]))
      (.letVal 4 (.projField 2 1) (.ret (.var 4))))
    (.jmp 9 [.var 1])]}

#guard (infer? growing).any fun s => (s.formal 0 1).whole

-- A copy-only back edge should stabilize without widening.
private def stable : AnfModule := {funcs := [
  fn [0,1] <| .jp 9 [2]
    (.ifScalar (.var 0)
      (.jmp 9 [.var 2])
      (.letVal 4 (.projField 2 1) (.ret (.var 4))))
    (.jmp 9 [.var 1])]}

#guard (infer? stable).any fun s => (s.formal 0 1).single? == some [1]

private def unknown : AnfModule := {funcs := [
  fn [0,1,2] <| .letVal 3 ask
    (.letVal 4 (.applyN (.var 0) [.var 3]) (.ret (.var 4))),
  produce]}

#guard (infer? unknown).any fun s => (s.call 0).whole && (s.result 1).whole
#guard (infer? wrap [7]).isNone
#guard (infer? {funcs := [fn [] (.ret (.var 0))]}).isNone

private def fan (n : Nat) : ObservationFlow.Problem :=
  {size := 2, seeds := #[(0,.all)],
   arcs := (Array.range n).map fun i => ⟨0,1,.project i⟩}

#guard (solveProblem? (fan Demand.width)).any fun v =>
  (lookup v.val 1).paths.length == Demand.width && !(lookup v.val 1).whole
#guard (solveProblem? (fan (Demand.width+1))).any fun v => (lookup v.val 1).whole
#guard (solveProblem? {fan 1 with size := 1}).isNone

private def chain (n : Nat) : ObservationFlow.Problem :=
  {size := n+1, seeds := #[(0,.all)],
   arcs := (Array.range n).map fun i => ⟨i,i+1,.project i⟩}

#guard (solveProblem? (chain (Demand.depth+1))).any fun v =>
  (lookup v.val Demand.depth).single? == some (List.range Demand.depth).reverse &&
  (lookup v.val (Demand.depth+1)).whole

-- A whole field supplies every deeper question, and its own tag. A
-- tag never answers a value or the tag of even its immediate child.
private def subtree : Demand := {paths := [[2]]}
private def redundant : Demand :=
  {paths := [[2,0],[2,3,4],[2],[2]],tags := [[2,3],[2],[2,0,7]]}
private def independent : Demand :=
  {paths := [[9],[2,0],[2],[9,1]],tags := [[3],[],[3],[9],[],[3,3]]}

#guard redundant.below subtree && subtree.below redundant
#guard redundant.normalize == subtree && redundant.normalize.single? == some [2]
#guard independent.normalize == ⟨[[2],[9]],[[],[3],[3,3]]⟩
#guard !(Demand.below ⟨[],[[]]⟩ subtree) && !(Demand.below subtree ⟨[],[[2]]⟩) &&
  !(Demand.below ⟨[],[[2,1]]⟩ ⟨[],[[2]]⟩)
#guard subtree.merge ⟨[[2,0,0,0,0,0,0]],[[2,3]]⟩ == subtree
#guard (Demand.merge ⟨[[2,0,0,0,0,0,0]],[[2,3]]⟩ subtree) == subtree
#guard (Demand.pull (.embed 2) redundant).normalize == .all

-- A back edge asks for successively deeper suffixes of an existing
-- subtree. This cycle stabilizes immediately without widening.
private def coveredCycle : ObservationFlow.Problem :=
  {size := 2,seeds := #[(0,.all)],arcs := #[⟨0,1,.project 2⟩,⟨1,1,.project 2⟩]}

#guard check coveredCycle #[.all,subtree] && check coveredCycle #[.all,redundant]
#guard !check coveredCycle #[.all,⟨[[2,2]],[[2]]⟩]
#guard (solveProblem? coveredCycle).any fun v => lookup v.val 1 == subtree

-- More than sixteen distinct descendants pass through separate edges.
-- Keeping each spelling would widen the recipient to whole.
private def many : ObservationFlow.Problem :=
  let n := Demand.width+1
  {size := n+2, seeds := #[(0,.all)], arcs := (Array.range n).foldl
    (init := #[⟨0,1,.project 2⟩]) fun es i =>
      es.push ⟨0,i+2,.project i⟩ |>.push ⟨i+2,1,.project 2⟩}

#guard (solveProblem? many).any fun v =>
  lookup v.val 1 == subtree && v.val.all fun d => d.normalize == d
#guard (solveBounded? many 0).any fun v => v.val.all (·.whole)
#guard (solveBounded? {many with size := 1} 0).isNone

-- Observe the whole inner pair, its tag and a child from a single call.
private def overlap : AnfModule := {funcs := [
  fn [0,1,2] <| .letVal 3 ask
    (.letVal 4 (.projField 3 0)
      (.letVal 5 (.projField 4 1)
        (.letVal 6 (.readResult 4 none false)
          (.letVal 7 (.ctorBox 0 [.var 4,.var 5,.var 6]) (.ret (.var 7)))))), produce]}

#guard (infer? overlap).any fun s =>
  (s.call 0).single? == some [0] && (s.formal 0 2).dead &&
  (s.formal 0 0).whole && (s.formal 0 1).whole

end Sinter.Perceus.ObservationPaths.Tests
