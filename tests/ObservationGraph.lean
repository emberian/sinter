-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationGraph

set_option autoImplicit false
namespace Sinter.Perceus.ObservationGraph.Test

private def decl (ps : List Nat) (body : AnfExp) : AnfFunDecl :=
  {name := "helper", params := ps.map (·,.owned), body}

private def roles (g : Graph) (id : Nat) := g.bindings[id]!.uses.map (·.role)

/- The RHS sees the previous x. Its two arguments are distinct uses of
   one value at one site. The shadowing let in the true branch is local. -/
private def shadow := build ⟨[
  decl [0] (.letVal 0 (.directCall 1 [.var 0,.var 0])
    (.ifScalar (.var 0)
      (.letVal 0 (.atom (.var 0)) (.ret (.var 0)))
      (.tailCall 1 [.var 0,.scalar 7]))),
  decl [0,1] (.letVal 2 (.directCall 2 [.var 1]) (.ret (.var 2))),
  decl [0] (.ret (.scalar 8))],0⟩ [2]

#guard shadow.valid && !shadow.dynamicCalls && shadow.exposed == #[true,false,true]
#guard shadow.formals == #[#[0],#[1,2],#[3]]
#guard shadow.incoming == #[#[],#[0,1],#[2]]
#guard roles shadow 0 == #[.call 0 0,.call 0 1]
#guard roles shadow 4 == #[.branch,.alias 5,.call 1 0]
#guard roles shadow 5 == #[.returned]
#guard shadow.calls.map (·.forward) == #[false,true,true]
#guard shadow.calls.map (·.result) == #[some 4,none,some 6]
#guard shadow.calls[1]!.args == #[.value 4,.literal 7]
#guard shadow.returns == #[(0,.value 5),(1,.value 6),(2,.literal 8)]
#guard shadow.calls[0]!.region == shadow.bindings[0]!.region &&
  shadow.calls[1]!.region != shadow.bindings[5]!.region &&
  shadow.calls[1]!.region != shadow.calls[0]!.region
#guard shadow.contexts[shadow.bindings[5]!.region]!.control == .branch (.value 4) true &&
  shadow.contexts[shadow.calls[1]!.region]!.control == .branch (.value 4) false

/- Back and entry edges of a recursive join use different binders. The
   join parameter cannot leak into the continuation or the fallback. -/
private def loop := build ⟨[decl [0] (.jp 2 [0]
    (.cases 0 [.mk 1 false [0] (.jmp 2 [.var 0])] (some (.ret (.var 0))))
    (.jmp 2 [.var 0]))],0⟩

#guard loop.valid && loop.joins[0]!.incoming == #[0,1] && loop.joins[0]!.params == #[1]
#guard loop.jumps.map (·.args) == #[#[.value 2],#[.value 0]]
#guard loop.bindings[2]!.kind == .arm 1 0 (.value 1)
#guard roles loop 1 == #[.cases,.returned] && roles loop 2 == #[.jump 0 0]
#guard loop.contexts.map (·.control) == #[.entry,.joinStep 0,.arm (.value 1) 0 1 false,
  .fallback (.value 1),.joinBody 0]
#guard loop.contexts.map (·.parent) == #[none,some 0,some 1,some 1,some 0]

/- A closed loop may shadow a header. Each jump resolves to the
   innermost declaration, including the back edge on the inner step. -/
private def nested : AnfModule := ⟨[decl [] (
  .jp 0 [] (.jp 0 [1] (.ifScalar (.var 1) (.jmp 0 [.scalar 0]) (.ret (.var 1)))
                        (.jmp 0 [.scalar 1])) (.jmp 0 []))],0⟩
#guard (build nested).valid && (build nested).jumps.map (·.target) == #[1,1,0]
#guard evalPureModule 20 nested [] == some (.scalar 0)

/- Jump 1 runs with the inner 0 still on the stack. Resolving its jump
   statically to the outer 0 would predict 1 instead of 2. Reject exits
   from the shadowing continuation and from the step itself. -/
private def escapesToOuter (step : Bool) : AnfModule :=
  let inner := if step then AnfExp.jp 0 [] (.jmp 1 []) (.jmp 0 [])
    else AnfExp.jp 0 [] (.ret (.scalar 2)) (.jmp 1 [])
  ⟨[decl [] (.jp 0 [] (.ret (.scalar 1)) (.jp 1 [] (.jmp 0 []) inner))],0⟩
#guard evalPureModule 20 (escapesToOuter false) [] == some (.scalar 2)
#guard !(build (escapesToOuter false)).valid && !(build (escapesToOuter true)).valid

private def updates := build ⟨[decl [0] (
  .letVal 1 (.arrayGet 0 (.scalar 7)) (
  .letVal 0 (.arraySetCow 0 (.scalar 7) (.var 1)) (
  .letVal 2 (.returnFields 0 [.var 1,.var 0]) (
  .letVal 3 (.readResult 2 none false) (
  .letVal 4 (.readResult 2 (some 1) true) (
  .ret (.var 4)))))))],0⟩

#guard updates.valid && roles updates 3 == #[.read none 4 false,.read (some 1) 5 true]
#guard updates.inputs[2]! == #[.value 0,.literal 7,.value 1]
#guard updates.inputs[3]! == #[.value 1,.value 2]
#guard updates.rhsAt? (updates.bindings[0]!.uses[1]!.site) ==
  some (2,.arraySetCow 0 (.scalar 7) (.var 1))
#guard (updates.rhsAt? updates.sites).isNone && (updates.rhsAt? 0).isNone

private def reset := build ⟨[decl [0] (
  .reset 0 0 1 [0] (.letVal 1 (.reuseCtor 0 1 [.var 0]) (.ret (.var 1))))],0⟩
#guard reset.valid && reset.inputs[3]! == #[.value 1,.value 2] &&
  reset.bindings[1]!.kind == .token && roles reset 2 == #[.field 0 3]

private def escapes := build ⟨[
  decl [0] (.letVal 1 (.mkPap 1 2 [.var 0])
    (.letVal 2 (.applyN (.var 1) [.var 0]) (.ret (.var 2)))),
  decl [0,1] (.letVal 2 (.projField 0 1) (.ret (.var 2)))],0⟩
#guard escapes.valid && escapes.dynamicCalls && escapes.exposed == #[true,true]
#guard roles escapes 0 == #[.capture,.other] && roles escapes 1 == #[.proj 1 5]

private def origin : WorkerOrigin := {decl := Sinter.Frontend.KName.mkSimple "helper", path := [("join",2)]}
private def closed := build ⟨[
  decl [0] (.letVal 1 (.papData 0 [(1,1),(2,1)] 2 [.var 0])
    (.letVal 2 (.dispatch [(1,1),(2,1)] (.var 1) [.scalar 1]) (.ret (.var 2)))),
  {decl [0,1] (.ret (.var 0)) with origin := some origin},
  decl [0,1] (.ret (.var 1))],0⟩
#guard closed.valid && closed.dynamicCalls && closed.exposed == #[true,true,true]
#guard closed.origins == #[none,some origin,none] && roles closed 0 == #[.capture]
#guard closed.inputs[6]! == #[.value 5,.literal 1] && closed.calls.isEmpty

private def rejects (body : AnfExp) := !(build ⟨[decl [0] body],0⟩).valid
#guard rejects (.jp 1 [2] (.ret (.var 2)) (.ret (.var 2)))
#guard rejects (.ifScalar (.var 0) (.letVal 1 (.atom (.var 0)) (.ret (.var 1))) (.ret (.var 1)))
#guard rejects (.jmp 0 [.var 0])
#guard rejects (.jp 1 [1] (.ret (.var 1)) (.jmp 1 []))
#guard rejects (.jp 1 [1,1] (.ret (.var 1)) (.jmp 1 [.var 0,.var 0]))
#guard rejects (.tailCall 0 [])
#guard rejects (.tailCall 1 [.var 0])
#guard rejects (.letVal 1 (.mkPap 0 2 [.var 0]) (.ret (.var 1)))
#guard rejects (.letVal 1 (.papData 1 [(0,0)] 1 []) (.ret (.var 1)))
#guard rejects (.dropReuse 0 (.ret (.var 0)))

end Sinter.Perceus.ObservationGraph.Test

namespace Sinter.Perceus.ObservationGraph.Test

-- A wide table exercises both mutable indices. Formals are allocated
-- before bodies. Every row then introduces a fresh join parameter, a
-- call result, and two incoming jumps. IDs must remain global while the
-- ANF variable names are intentionally identical across declarations.
private def batch (n : Nat) : Graph :=
  let client := decl [0] (.jp 7 [1]
    (.ifScalar (.var 1) (.jmp 7 [.var 1]) (.ret (.var 1)))
    (.letVal 2 (.directCall 0 [.var 0]) (.jmp 7 [.var 2])))
  build ⟨decl [0] (.ret (.var 0)) :: List.replicate n client,0⟩

#guard
  let n := 512
  let g := batch n
  g.valid && g.bindings.size == 1+3*n && g.joins.size == n &&
    g.incoming[0]! == Array.range n &&
    (List.range n).all fun i =>
      roles g (i+1) == #[.call i 0] &&
      roles g (n+1+2*i) == #[.branch,.jump (2*i) 0,.returned] &&
      roles g (n+2+2*i) == #[.jump (2*i+1) 0] &&
      g.joins[i]!.incoming == #[2*i,2*i+1]
end Sinter.Perceus.ObservationGraph.Test
