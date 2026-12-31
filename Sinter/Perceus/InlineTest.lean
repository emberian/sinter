-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.Specialize
namespace Sinter.Perceus.InlineTest
open Sinter.Perceus

private def inc : AnfFunDecl :=
  {name := "inc", params := [(0,.owned)], nextFreshId := 2
   signature := .words [0] true
   body := .letVal 1 (.prim .add (.var 0) (.scalar 1)) (.ret (.var 1)) (.rawWord 64)}

private def wrap : AnfFunDecl :=
  {inc with name := "wrap", body := .letVal 1 (.directCall 2 [.var 0]) (.ret (.var 1)) (.rawWord 64)}

private def caller : AnfFunDecl :=
  {name := "use", params := [(0,.owned),(1,.owned)], nextFreshId := 1
   signature := {slots := [(0,.rawWord 64,false),(1,.tagged63,false)], result := .tagged63}
   body := .jp 7 [] (.letVal 2 (.directCall 1 [.var 0])
     (.letVal 3 (.prim .eq (.var 2) (.var 0)) (.ret (.var 3))) (.rawWord 64)) (.jmp 7 [])}

private def chain : AnfModule := ⟨[caller,wrap,inc],0⟩

set_option maxRecDepth 8192 in
theorem bottom_up :
    let out := inlineSmallFuncs chain
    (Specialize.count out).calls = 0 ∧
    out.funcs[0]!.layout.scalarParams = [1] ∧ out.funcs[0]!.layout.scalarResult = true ∧
    out.funcs[0]!.layout.wide = [12,11,10,9,2,0] ∧
    evalPureModule 32 {out with entryFunc := 1} [.scalar 0x8000000000000000] =
      some (.scalar 0x8000000000000001) ∧
    evalPureModule 32 out [.scalar 41,.scalar 1] = some (.scalar 0) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- #tooth. A local mutual cycle, an open variable and an arity mismatch. -/
theorem tooth_no_capture :
    let bad := {inc with body := AnfExp.ret (.var 1)}
    let short := {inc with params := []}
    Inline.components #[[1],[0]] = [[0,1]] ∧
    (Specialize.count (inlineSmallFuncs ⟨[caller,bad],0⟩)).calls = 1 ∧
    (Specialize.count (inlineSmallFuncs ⟨[caller,short],0⟩)).calls = 1 ∧
    evalPureModule 32 (inlineSmallFuncs ⟨[caller,bad],0⟩) [.scalar 42,.scalar 1] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

open Specialize

private def word (m : AnfModule) (xs : List PureVal) : Option UInt64 := do
  let .scalar x ← evalPureModule 64 m xs | none
  return x

/-- Both the caller and the callee have a label numbered zero. There is
    one addition after the join, regardless of the selected arm. -/
private def branches : AnfModule :=
  let caller : AnfFunDecl := {
    name := "caller", params := [(0,.owned)]
    body := .jp 0 [1] (.letVal 2 (.directCall 1 [.var 1])
      (.letVal 3 (.prim .add (.var 2) (.scalar 1)) (.ret (.var 3)))) (.jmp 0 [.var 0]) }
  let choose : AnfFunDecl := {
    name := "choose", params := [(0,.owned)]
    body := .jp 0 [1] (.cases 1 [.mk 0 true [] (.ret (.scalar 41))]
      (some (.ret (.scalar 1)))) (.ifScalar (.var 0)
        (.jmp 0 [.scalar 0]) (.jmp 0 [.scalar 1])) }
  ⟨[caller,choose],0⟩

private def sharedExit : AnfExp → Bool
  | .jp 0 _ (.jp j [2] (.letVal 3 (.prim .add ..) (.ret (.var 3)) _)
      (.letVal _ _ (.jp k _ _ _) _)) _ => j != k && j != 0 && k != 0
  | _ => false

set_option maxRecDepth 32768 in
theorem lexical_exits :
    let out := inlineSmallFuncs branches
    (count out).calls = 0 ∧ sharedExit out.funcs[0]!.body = true ∧
    word out [.scalar 1] = some 42 ∧ word out [.scalar 0] = some 2 := by decide +kernel

/-- Overapplication exposes a call returning a closure on each arm.
    The two arms pass different captures to the same binary method. -/
private def stateStep : AnfModule :=
  let main : AnfFunDecl := {
    name := "run", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.mkPap 1 1 []) (.letVal 3 (.applyN (.var 2) [.var 0,.var 1])
      (.ret (.var 3))) }
  let step : AnfFunDecl := {
    name := "step", params := [(0,.owned)]
    body := .ifScalar (.var 0)
      (.letVal 1 (.mkPap 2 2 [.scalar 40]) (.ret (.var 1)))
      (.letVal 2 (.mkPap 2 2 [.scalar 5]) (.ret (.var 2))) }
  ⟨[main,step,dictBench.funcs[2]!],0⟩

private def entrySites (m : AnfModule) := count ⟨[m.funcs[m.entryFunc]!],0⟩
private def expanded := simplify (inlineSmallFuncs (simplify stateStep))

set_option maxRecDepth 32768 in
theorem one_shot :
    (entrySites (simplify stateStep)).calls = 1 ∧
    (entrySites (simplify stateStep)).apply = 1 ∧
    (entrySites expanded).pap = 0 ∧ (entrySites expanded).apply = 0 ∧
    word expanded [.scalar 1,.scalar 2] = some 42 ∧
    word expanded [.scalar 0,.scalar 2] = some 7 := by decide +kernel

/-- A method obtained from a runtime argument can name any original
    procedure. All array primitives and byte operations survive emission. -/
private def openCall : AnfModule :=
  let d : AnfFunDecl := {
    name := "caller", params := [(8,.owned)]
    body := .letVal 10 (.projField 8 0)
      (.letVal 11 (.runtimeCall (.literal [41]) [])
      (.letVal 12 (.arrayReserve (.scalar 1))
      (.letVal 13 (.arrayPushCow 12 (.scalar 1))
      (.letVal 14 (.arraySetCow 13 (.scalar 0) (.scalar 41))
      (.letVal 15 (.arraySwapCow 14 (.scalar 0) (.scalar 0))
      (.letVal 16 (.runtimeCall (.bytes .equal) [.var 11,.var 15])
      (.letVal 17 (.arrayReplicate (.var 16) (.scalar 0))
      (.letVal 18 (.arrayLen 17)
      (.letVal 19 (.arrayGet 15 (.scalar 0))
      (.letVal 20 (.applyN (.var 10) [.var 19,.var 18])
      (.letVal 21 (.mkArray [.var 20])
      (.letVal 22 (.arrayGet 21 (.scalar 0)) (.ret (.var 22)))))))))))))) }
  ⟨[d,dictBench.funcs[2]!],0⟩

set_option maxRecDepth 32768 in
theorem dynamic_slot :
    (specialize? openCall).isSome = true ∧
    (entrySites (simplify openCall)).apply = 1 ∧
    word (simplify openCall) [.ctor 0 [.pap 1 2 []]] = some 42 ∧
    word (simplify openCall) [.ctor 0 []] = none := by decide +kernel

/-- The dictionary is captured lexically. The jump carries only the loop
    index and accumulator, including on the back edge. -/
private def insideLoop : AnfModule :=
  let use : AnfFunDecl := {
    name := "loop", params := [(0,.owned),(1,.owned)]
    body := .jp 1 [2,3]
      (.ifScalar (.var 2)
        (.letVal 4 (.projField 0 0)
          (.letVal 5 (.applyN (.var 4) [.var 3])
            (.letVal 6 (.prim .sub (.var 2) (.scalar 1))
              (.jmp 1 [.var 6,.var 5]))))
        (.ret (.var 3))) (.jmp 1 [.scalar 2,.var 1]) }
  ⟨[dictBench.funcs[0]!,use,dictBench.funcs[2]!],0⟩

set_option maxRecDepth 32768 in
theorem loop_dictionary :
    let out := compact insideLoop {}
    (count out).pap = 0 ∧ (count out).apply = 0 ∧ (count out).box = 0 ∧
    word out [.scalar 15] = some 42 ∧ rcMeasure out 15 = some (42,0) := by decide +kernel

private def rawFields : AnfModule :=
  ⟨[{name := "layout", params := [(7,.owned),(9,.owned)]
     signature := {slots := [(9,.rawWord 64,false),(7,.tagged63,false)], result := .rawWord 64}
     body := .letVal 12 (.ctorBox 3 [.var 7,.var 9])
       (.letVal 13 (.projField 12 1) (.ret (.var 13)) (.rawWord 64)) (.scannedPtr 1)}],0⟩

set_option maxRecDepth 16384 in
theorem physical_slots :
    let m := simplify rawFields
    let l := m.funcs[0]!.layout
    l.wide = [3,1] ∧ l.scalarParams = [0] ∧ l.rawCounts = [(2,1)] ∧
    l.rawReads = [3] ∧ l.wideResult = true ∧
    word m [.scalar 2,.scalar 0x8000000000000000] = some 0x8000000000000000 := by decide +kernel

/-- The tagged field precedes a potentially scanned field in logical order.
    Check the physical worker order and that the consumer still selects the
    original second field. -/
private def mixedPair : AnfModule :=
  ⟨[{name := "make", params := [(5,.owned)]
     body := .letVal 6 (.ctorBox 3 [.scalar 2,.var 5]) (.tailCall 1 [.var 6])},
    {name := "second", params := [(0,.owned)]
     body := .letVal 1 (.projField 0 1) (.ret (.var 1))}],0⟩

private def unpacked : AnfExp → Bool
  | .tailCall 1 [.var 0,.scalar 2] => true
  | _ => false

set_option maxRecDepth 16384 in
theorem unpack_order :
    let m := compact mixedPair {}
    unpacked m.funcs[0]!.body = true ∧ (count m).box = 0 ∧
    word m [.scalar 42] = some 42 := by decide +kernel

/-- Two iterations of an applied state action. The loop passes an
    accumulator, builds a step, pairs it with the new state and wraps it
    in a success constructor. All three constructors are consumed locally. -/
private def stateLoop : AnfModule :=
  let step := AnfExp.letVal 3 (.directCall 1 [.var 0])
    (.letVal 4 (.applyN (.var 3) [.var 2])
      (.letVal 5 (.ctorBox 1 [.var 4])
        (.letVal 6 (.ctorBox 0 [.var 5,.var 4])
          (.letVal 7 (.ctorBox 1 [.var 6])
            (.cases 7 [.mk 1 false [8]
              (.cases 8 [.mk 0 false [9,10]
                (.cases 9 [.mk 1 false [11]
                  (.letVal 12 (.prim .sub (.var 1) (.scalar 1))
                    (.jmp 0 [.var 12,.var 10]))] none)] none)] none)))))
  let run : AnfFunDecl := {
    name := "run", params := [(0,.owned)]
    body := .jp 0 [1,2] (.ifScalar (.var 1) step (.ret (.var 2)))
      (.jmp 0 [.scalar 2,.scalar 2]) }
  ⟨run :: stateStep.funcs.tail,0⟩

private def loopOut := (Sinter.Frontend.Specialize.optimizeEntries stateLoop []).1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem state_loop_no_heap :
    (entrySites loopOut).pap = 0 ∧ (entrySites loopOut).apply = 0 ∧
    (entrySites loopOut).box = 0 ∧ word stateLoop [.scalar 0] = some 12 ∧
    word loopOut [.scalar 0] = some 12 ∧ rcMeasure loopOut 0 = some (12,0) ∧
    rcMeasure loopOut 1 = some (82,0) := by decide +kernel


/-- The dictionary is a loop parameter, and is passed back unmodified.
The counter ceases to be literal on the first edge. -/
private def carried : AnfModule :=
  let d : AnfFunDecl := {
    name := "carried", params := [(0,.owned)]
    body := .letVal 1 (.mkPap 1 2 [.var 0])
      (.letVal 2 (.ctorBox 7 [.var 1])
        (.jp 0 [3,4,5] (.ifScalar (.var 4)
          (.letVal 6 (.projField 3 0) (.letVal 7 (.applyN (.var 6) [.var 5])
            (.letVal 8 (.prim .sub (.var 4) (.scalar 1)) (.jmp 0 [.var 3,.var 8,.var 7]))))
          (.ret (.var 5))) (.jmp 0 [.var 2,.scalar 2,.scalar 12]))) }
  ⟨[d,dictBench.funcs[2]!],0⟩

set_option maxRecDepth 32768 in
theorem carried_dictionary :
    let out := simplify carried
    (entrySites out) = ⟨0,0,0,1⟩ ∧ word out [.scalar 15] = some 42 ∧
    rcMeasure out 15 = some (42,0) := by decide +kernel

private def pairJoin (different : Bool) : AnfModule :=
  let d : AnfFunDecl := {
    name := "continuation", params := [(0,.owned)]
    body := .jp 0 [1] (.cases 1
      [.mk 0 false [2,3] (.letVal 4 (.prim .add (.var 2) (.var 3)) (.ret (.var 4))),
       .mk 1 false [5] (.ret (.var 5))] none)
      (.ifScalar (.var 0)
        (.letVal 6 (.ctorBox 0 [.var 0,.scalar 2]) (.jmp 0 [.var 6]))
        (if different then .letVal 7 (.ctorBox 1 [.scalar 7]) (.jmp 0 [.var 7])
         else .letVal 7 (.ctorBox 0 [.scalar 5,.scalar 2]) (.jmp 0 [.var 7]))) }
  ⟨[d],0⟩

set_option maxRecDepth 32768 in
theorem case_of_join :
    [true,false].all (fun b =>
      let m := simplify (pairJoin b)
      (entrySites m).box == 0 && rcMeasure m 40 == some (42,0) &&
      rcMeasure m 0 == some (7,0)) = true := by decide +kernel

/-- Exercise the actual result join introduced by branching inlining.
The two exits carry a common product with a varying first field. -/
private def branchPair : AnfModule :=
  let choose : AnfFunDecl := {
    name := "choose", params := [(0,.owned)]
    body := .ifScalar (.var 0)
      (.letVal 1 (.ctorBox 0 [.var 0,.scalar 2]) (.ret (.var 1)))
      (.letVal 2 (.ctorBox 0 [.scalar 5,.scalar 2]) (.ret (.var 2))) }
  let caller : AnfFunDecl := {
    name := "caller", params := [(0,.owned)]
    body := .letVal 1 (.directCall 1 [.var 0]) (.cases 1
      [.mk 0 false [2,3] (.letVal 4 (.prim .add (.var 2) (.var 3)) (.ret (.var 4)))] none) }
  ⟨[caller,choose],0⟩

set_option maxRecDepth 32768 in
theorem inlined_pair :
    let expanded := inlineSmallFuncs branchPair
    let out := simplify expanded
    (entrySites expanded).box = 2 ∧ entrySites out = ⟨0,0,0,0⟩ ∧
    rcMeasure out 40 = some (42,0) ∧ rcMeasure out 0 = some (7,0) := by decide +kernel

/-- An escaping method preserves its public target. The two saturated
uses of the dictionary share a single one-argument worker. -/
private def escaping : AnfModule :=
  let call := AnfExp.letVal 2 (.ctorBox 7 [.var 1])
    (.letVal 3 (.directCall 1 [.var 2,.scalar 12])
      (.tailCall 1 [.var 2,.scalar 12]))
  let main : AnfFunDecl := {
    name := "escape", params := [(0,.owned)]
    body := .letVal 1 (.mkPap 2 2 [.var 0])
      (.ifScalar (.var 0) call (.letVal 4 (.mkPap 2 2 []) (.ret (.var 4)))) }
  ⟨main :: dictBench.funcs.tail,0⟩

private def splitCalls : AnfExp → Bool
  | .ifScalar _ (.letVal _ (.directCall f [_]) (.tailCall g [_])) _ => f == 3 && g == f
  | _ => false

private def splitOpen := openBundle escaping {inlineDepth := 0}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1500000 in
theorem hybrid_slots :
    let m := splitOpen.out
    (m.funcs.take 3).map (·.params.length) = [1,2,2] ∧
    splitOpen.keys.take 3 = [plain 0 1,plain 1 2,plain 2 2] ∧
    splitCalls m.funcs[0]!.body = true ∧
    word m [.scalar 15] = some 42 ∧
    (match evalPureModule 32 m [.scalar 0] with
     | some (.pap 2 2 []) => true | _ => false) = true := by decide +kernel

/-- Both stages receive an argument in the same application. Even with
ordinary inlining disabled, no intermediate closure needs a heap slot. -/
private def curried : AnfModule :=
  let main : AnfFunDecl := {
    name := "curried", params := [(0,.owned)]
    body := .letVal 1 (.mkPap 1 1 []) (.letVal 2 (.applyN (.var 1) [.var 0,.scalar 12])
      (.ret (.var 2))) }
  let make : AnfFunDecl := {
    name := "make", params := [(4,.owned)]
    body := .letVal 5 (.mkPap 2 2 [.var 4]) (.ret (.var 5)) }
  ⟨[main,make,dictBench.funcs[2]!],0⟩

set_option maxRecDepth 32768 in
theorem curried_call :
    let out := simplify curried noInline
    entrySites out = ⟨0,0,0,1⟩ ∧ word curried [.scalar 30] = some 42 ∧
    rcMeasure out 30 = some (42,0) := by decide +kernel

/-- A raw machine word crosses the generic PAP interface in a box.
The identity callee uses the ordinary scanned calling convention. -/
private def genericWord : AnfModule :=
  let main : AnfFunDecl := {
    name := "wide", params := [(0,.owned)], signature := .words [0]
    body := .letVal 1 (.mkPap 1 1 [])
      (.letVal 2 (.applyN (.var 1) [.var 0]) (.ret (.var 2))) }
  let ident : AnfFunDecl := {name := "id", params := [(0,.owned)], body := .ret (.var 0)}
  ⟨[main,ident],0⟩

set_option maxRecDepth 16384 in
theorem keep_generic_box :
    let out := simplify genericWord
    (entrySites out).apply = 1 ∧
    word out [.scalar 0x8000000000000000] = some 0x8000000000000000 := by decide +kernel

/-- An untrusted function value can name the next unallocated slot with
the right arity. Appending an accessible worker here would change failure
into success. -/
private def forged : AnfModule :=
  let main := { escaping.funcs[0]! with
    params := [(0,.owned),(8,.owned)]
    body := .letVal 9 (.applyN (.var 8) [.var 0]) escaping.funcs[0]!.body }
  ⟨main :: escaping.funcs.tail,0⟩

set_option maxRecDepth 32768 in
theorem forged_slot :
    let out := (openBundle forged {inlineDepth := 0}).out
    out.funcs.length = 3 ∧ word out [.scalar 15,.pap 3 1 []] = none ∧
    word out [.scalar 15,.pap 2 2 [.scalar 0]] = some 42 := by decide +kernel

/-- Two copies each fit the callee and growth budgets. The wide join
already consumes most of the caller's total budget. Retain both call
boundaries there, and still expand the same pair in a small caller. -/
private def pair (width : Nat) : AnfFunDecl :=
  { name := "branch", params := [(0,.owned)]
    body := .jp 1 ((List.range width).map (· + 2)) (.ret (.scalar 0))
      (.ifScalar (.var 0) (.tailCall 1 [.var 0]) (.tailCall 1 [.scalar 3])) }

set_option maxRecDepth 32768 in
theorem aggregate_growth :
    let rhs := AnfRhs.prim .add (.var 0) (.scalar 1)
    let plus := {inc with signature := {}, body := .letVal 1 rhs (.ret (.var 1))}
    let plan : Inline.Plan := {cost := fun _ _ => 16, hot := false, growth := 768}
    let expand := fun n => Inline.visit [pair n,plus] plan (pair n)
    Inline.size (pair 250).body = 255 ∧ (expand 250).isNone = true ∧
      (expand 2).any (fun a => (Inline.edges a.exp).isEmpty) = true := by decide +kernel

/-- A loop passes a word through a boxed continuation and a forwarding
    adapter. The resulting self edge must still pass all 64 bits. -/
private def viaBox (callee : Nat) : AnfModule :=
  let loop : AnfFunDecl := {
    name := "loop", params := [(0,.owned),(1,.owned)]
    signature := (FieldLayout.words [0] true).bind 2 (.scannedPtr 1)
    body := .ifScalar (.var 1)
      (.letVal 2 (.ctorBox 0 [.var 0])
        (.letVal 3 (.directCall 1 [.var 2]) (.ret (.var 3)) (.rawWord 64)))
      (.ret (.var 0)) }
  let pass : AnfFunDecl := {
    name := "pass", params := [(0,.owned)], signature := .words [] true
    body := .letVal 1 (.directCall 2 [.var 0]) (.ret (.var 1)) (.rawWord 64) }
  let step : AnfFunDecl := {
    name := "step", params := [(0,.owned)], signature := .words [] true
    body := .letVal 1 (.projField 0 0)
      (.tailCall callee [.var 1,.scalar 0]) (.rawWord 64) }
  ⟨[loop,pass,step],0⟩

set_option maxRecDepth 16384 in
theorem boxed_back_edge :
    let m := viaBox 0
    let out := inlineSmallFuncs m
    (Inline.adapterPlan m.funcs).length = 2 ∧
    (Inline.adapterPlan (m.funcs.map AnfFunDecl.closeSlots)).length = 2 ∧
    Inline.edges out.funcs[0]!.body = [0] ∧
    (Inline.adapterPlan (viaBox 1).funcs).isEmpty = true ∧
    word out [.scalar 0x8000000000000001,.scalar 1] = some 0x8000000000000001 := by
  decide +kernel

end Sinter.Perceus.InlineTest
