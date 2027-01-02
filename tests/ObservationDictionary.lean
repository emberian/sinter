-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationDictionary

set_option autoImplicit false
namespace Sinter.Perceus.ObservationDictionary.Tests

-- The production LowerM dictionary shape. Its eight boxes contain nine
-- partially applied functions, including a method with captures.
private def dictionary : AnfFunDecl :=
  let rs : List AnfRhs := [
    .mkPap 2 1 [],.mkPap 2 1 [],.mkPap 3 2 [],.mkPap 4 3 [.var 1,.var 2],
    .ctorBox 0 [.var 0,.var 3],
    .mkPap 2 1 [],.ctorBox 0 [.var 5],.mkPap 2 1 [],.ctorBox 0 [.var 7],
    .mkPap 2 1 [],.ctorBox 0 [.var 9],.mkPap 2 1 [],.ctorBox 0 [.var 11],
    .ctorBox 0 [.var 4,.var 6,.var 8,.var 10,.var 12],
    .mkPap 2 1 [],.ctorBox 0 [.var 14],.ctorBox 0 [.var 13,.var 15]]
  {name := "make",params := [],body :=
    rs.zipIdx.foldr (fun (r,i) k => .letVal i r k) (.ret (.var 16))}
private def row (name : String) (arity : Nat) (body : AnfExp) : AnfFunDecl :=
  {name,params := (List.range arity).map (·,.owned),body}
private def caller := row "client" 1 <| .letVal 7 (.directCall 1 [])
  (.cases 7 [.mk 0 false [8,9] (
    .letVal 10 (.projField 9 0) (
    .letVal 11 (.applyN (.var 10) [.var 0]) (.ret (.var 11))))] none)
private def m : AnfModule := ⟨[caller,dictionary,row "f" 1 (.ret (.var 0)),
    row "g" 2 (.ret (.var 0)),row "h" 3 (.ret (.var 2))],0⟩

-- A singleton case, a projection, then an oversaturated method call.
-- The client itself allocates two closures and an argument wrapper.
private def hot (n : Nat) : AnfExp :=
  .letVal n (.directCall 1 []) (.cases n [.mk 0 false [n+1,n+2] (
    .letVal (n+3) (.projField (n+2) 0) (
    .letVal (n+4) (.mkPap 6 1 []) (
    .letVal (n+5) (.ctorBox 0 [.var (n+4)]) (
    .letVal (n+6) (.mkPap 5 2 [.var 0]) (
    .letVal (n+7) (.applyN (.var (n+3)) [.var (n+5),.var (n+6)])
      (.ret (.var (n+7))))))))] none)

private def big (count padding : Nat) : AnfModule :=
  let arms := (List.range count).map fun i => AnfAlt.mk i.toUInt16 true [] (hot (1+i*8))
  let client := row "batch" 1 (.cases 0 arms none)
  let functions := [client,dictionary,row "method" 1 (.letVal 1 (.mkPap 5 2 [.var 0]) (.ret (.var 1))),
      row "g" 2 (.ret (.var 0)),row "h" 3 (.ret (.var 2)),row "k" 2 (.ret (.scalar 99)),
      row "f" 1 (.ret (.var 0))]
  ⟨functions ++ List.replicate padding (row "filler" 1 (.ret (.var 0))),0⟩

#guard Id.run do
  let t := plan m
  return t.accepted == [0] && t.removed == 1 &&
    Inline.edges t.out.funcs[0]!.body == [2] &&
    Specialize.rcMeasure m 17 == some (17,17) &&
    Specialize.rcMeasure t.out 17 == some (17,0)

-- At the real insertion point the previous virtualizer has already
-- run. All thirteen reads survive it. The path pass sees one caller
-- island, but simultaneous expansion would exceed the inliner limit.
#guard Id.run do
  let input := ObservationVirtual.run (big 13 4971)
  let t := plan input
  let q := ObservationNarrow.inspect input
  return input.funcs.length == 4978 && q.solved == 1 && q.readers == 0 &&
    q.selected.map (·.site) == [(0,131,[1])] &&
    (Inline.edges input.funcs[0]!.body).count 1 == 13 &&
    Inline.size input.funcs[0]!.body == 131 && t.accepted == [0] && t.removed == 13 &&
    !(Inline.edges t.out.funcs[0]!.body).contains 1 &&
    [0,6,12].all fun x =>
      Specialize.rcMeasure input x == some (99,21) &&
      Specialize.rcMeasure t.out x == some (99,3)

-- Synthetic scaling check at the dictionary census size. Additional
-- readers near the far end of the table must participate in every
-- needed wave. Their declaration slots stay fixed across rewrites.
#guard Id.run do
  let src := big 13 4962
  let extra := (List.range 9).map fun i =>
    let d := (big (if i == 8 then 9 else 13) 0).funcs[0]!
    {d with name := "batch" ++ toString i}
  let v := ObservationVirtual.run {src with funcs := src.funcs ++ extra}
  let t := plan v
  let reads := fun a : AnfModule => (a.funcs.map fun d => (Inline.edges d.body).count 1).sum
  return v.funcs.length == 4978 && reads v == 126 && t.removed == 126 && reads t.out == 0 &&
    t.accepted == 0 :: List.range' 4969 9

private def client (body : AnfExp) : AnfModule :=
  {m with funcs := m.funcs.set 0 {caller with body}}

/-- Keep an existing lexical join on each level. A shared input can
    enter either branch, so the simplifier cannot discard the joins. -/
private def surround : Nat → AnfExp → AnfExp
  | 0,b => b
  | n+1,b =>
    let j := n+100
    .jp j [] (surround n b) (.ifScalar (.var 0) (.jmp j []) (.jmp j []))

private def read (n : Nat) (repeatMethod : Bool) : AnfExp :=
  let method := AnfAtom.var (n+3)
  let use := if repeatMethod then AnfRhs.ctorBox 0 (List.replicate 4 method)
             else AnfRhs.applyN method [.var 0]
  .letVal n (.directCall 1 []) (
    .letVal (n+1) (.projField n 0) (
    .letVal (n+2) (.projField (n+1) 1) (
    .letVal (n+3) (.projField (n+2) 0) (
    .letVal (n+4) use (.ret (.var (n+4)))))))

-- At three joins the ordinary pass can eliminate the dictionary even
-- with 400 unused helpers. At the local speculation limit the dedicated
-- dictionary pass must still expose the saturated method.
#guard [3,8].all fun depth => Id.run do
  let src := client (surround depth (read 1 false))
  let input := {src with funcs := src.funcs ++ List.replicate 400 (row "unused" 1 (.ret (.var 0)))}
  let opened := (ObservationNarrow.AtCall.step input [("client",[(1,true)])]).out
  let old := ObservationVirtual.close (ObservationVirtual.step opened [(0,15,[])]).out
  let t := plan input
  return (Specialize.count ⟨[old.funcs[0]!],0⟩).box == (if depth == 3 then 0 else 8) &&
    Specialize.rcMeasure old 17 == some (17,if depth == 3 then 0 else 17) &&
    t.removed == 1 && Inline.edges t.out.funcs[0]!.body == [2] &&
    Specialize.rcMeasure t.out 17 == some (17,0)

-- A method escaping four times would be materialized four times. In
-- either order keep the original dictionary there and specialize the
-- other occurrence. Reject the optimistic all-at-once alternative.
#guard [true,false].all fun badFirst => Id.run do
  let input := client (.ifScalar (.var 0) (read 1 badFirst) (read 10 (!badFirst)))
  let opened := (ObservationNarrow.AtCall.stepClosed input [("client",[(1,true),(1,true)])]).out
  let all := ObservationVirtual.close (ObservationVirtual.step opened [(0,13,[])]).out
  let t := plan input
  let hot := if badFirst then 0 else 17
  return (Specialize.count ⟨[all.funcs[0]!],0⟩).pap == 4 &&
    t.removed == 1 && (Inline.edges t.out.funcs[0]!.body).count 1 == 1 &&
    Specialize.rcMeasure input hot == some (hot,17) &&
    Specialize.rcMeasure t.out hot == some (hot,0) &&
    [0,17].all fun x => evalPureModule 128 input [.scalar x] == evalPureModule 128 t.out [.scalar x]

-- A whole dictionary escapes in one branch. A three-step projection
-- selects an uncaptured method in the other.
private def proj (last : Nat) : AnfExp :=
  .letVal 1 (.directCall 1 [])
    (.letVal 2 (.projField 1 0)
    (.letVal 3 (.projField 2 0)
    (.letVal 4 (.projField 3 last) (.ret (.var 4)))))

#guard Id.run do
  let input := client (.ifScalar (.var 0) (proj 0) (.letVal 5 (.directCall 1 []) (.ret (.var 5))))
  let t := plan input
  return t.removed == 1 && (Inline.edges t.out.funcs[0]!.body).count 1 == 1 &&
    evalPureModule 128 input [.scalar 0] == evalPureModule 128 t.out [.scalar 0] &&
    evalPureModule 128 t.out [.scalar 1] == some (.pap 2 1 [])

-- No arbitrary binding elision, live parent, or malformed projection.
#guard (plan (client (proj 1))).proposed.isEmpty
#guard (plan (client (proj 42))).proposed.isEmpty
#guard (plan (client (.letVal 1 (.directCall 1 [])
  (.letVal 2 (.projField 1 1)
   (.letVal 3 (.projField 2 0) (.ret (.var 1))))))).proposed.isEmpty
#guard (plan {m with funcs := m.funcs.set 2 (row "badArity" 2 (.ret (.var 0)))}).proposed.isEmpty
#guard Id.run do
  let impure := {dictionary with body := .letVal 30 (.directCall 2 [.scalar 0]) dictionary.body}
  return (plan {m with funcs := m.funcs.set 1 impure}).proposed.isEmpty
#guard (plan {m with funcs := m.funcs ++ [caller]}).proposed.isEmpty

end Sinter.Perceus.ObservationDictionary.Tests
