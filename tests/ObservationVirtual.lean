-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationVirtual
set_option autoImplicit false
namespace Sinter.Perceus.ObservationVirtual.Test
open Specialize

/-- The first and second reader share the result across an alias, a scalar
operation and a join. Returning the original object is a real escape. -/
def exampleModule : AnfModule :=
  let readers := AnfExp.letVal 6 (.directCall 2 [.var 5]) (
    .letVal 7 (.prim .add (.var 6) (.scalar 1)) (
    .letVal 8 (.directCall 3 [.var 5]) (
    .letVal 9 (.prim .add (.var 7) (.var 8)) (
    .ifScalar (.var 0) (.ret (.var 9)) (.ret (.var 5))))))
  let enter := AnfExp.letVal 1 (.directCall 1 [.var 0]) (
    .letVal 2 (.atom (.var 1)) (
    .letVal 3 (.prim .add (.var 0) (.scalar 9)) (
    .jp 0 [5] readers (.jmp 0 [.var 2]))))
  ⟨[{name := "enter",params := [(0,.owned)],body := enter},
    {name := "make",params := [(0,.owned)],body :=
      .letVal 1 (.ctorBox 9 [.var 0,.scalar 13]) (.ret (.var 1))},
    {name := "left",params := [(0,.owned)],body :=
      .letVal 1 (.projField 0 0) (.ret (.var 1))},
    {name := "right",params := [(0,.owned)],body :=
      .letVal 1 (.projField 0 1) (.ret (.var 1))}],0⟩

def resultOK (m : AnfModule) : Bool :=
  match evalPureModule 80 m [.scalar 4], evalPureModule 80 m [.scalar 0] with
  | some (.scalar 18), some (.ctor 9 [.scalar 0,.scalar 13]) => true
  | _,_ => false

#guard routes exampleModule.funcs.toArray exampleModule.funcs.head!.body ==
  [⟨⟨1,some 1,some 0⟩,5,.pass 2⟩, ⟨⟨1,some 1,some 0⟩,5,.pass 3⟩]
#guard resultOK exampleModule
#guard resultOK (run exampleModule)
#guard (count exampleModule).calls == 3
#guard (count (run exampleModule)).calls == 0
#guard rcMeasure (run exampleModule) 4 == some (18,0)

/-- A pure-result theorem alone cannot detect the dropped slot metadata
that broke native code after simplification. Require normalization in run. -/
def pending : AnfModule :=
  ⟨[{name := "pending",params := [(0,.owned)],
     body := .letVal 1 (.atom (.var 0)) (.ret (.var 1)),
     signature := .scalars [0,1] true}],0⟩

#guard (match (run pending).funcs.head!.body with
  | .letVal 1 _ _ .tagged63 => true
  | _ => false)
#guard (run pending).funcs.head!.signature.slots == [(0,.tagged63,false)]

end Sinter.Perceus.ObservationVirtual.Test
