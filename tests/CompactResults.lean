-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.MonadUnbox
set_option autoImplicit false
namespace CompactResults
open Sinter.Perceus Sinter.Core.MonadUnbox

def mkTest (c : AnfExp) : AnfModule :=
  let t : ResultShape := ⟨[⟨0,[.scannedPtr 0,.scannedPtr 0]⟩],false,1,none⟩
  {funcs := [
    { name := "main", params := [], body := c},
    { name := "worker", params := [], body := .letVal 0 (.returnFields 0 [.scalar 1,.scalar 2]) (.ret (.var 0)), signature := {returns := some t}}]}

def reads (i j : Nat) :=
  AnfExp.letVal 0 (.directCall 1 [])
    (.letVal 1 (.readResult 0 (some i) false)
     (.letVal 2 (.readResult 0 (some j) false) (.ret (.var 1))))
#guard validPacket (mkTest (reads 0 1))
#guard !(validPacket (mkTest (reads 0 0)))
#guard !(validPacket (mkTest (reads 1 0)))
#guard !(validPacket (mkTest (.tailCall 1 [])))
#guard !(validPacket (mkTest (.letVal 1 (.mkPap 1 0 []) (.ret (.var 1)))))
#guard !(validPacket (mkTest (.letVal 1 (.directCall 1 []) (.ret (.var 1)))))
#guard !(validPacket (mkTest (.letVal 1 (.readResult 0 (some 0) false) (.ret (.var 1)))))
#guard (CprUnbox.restore [none,some 3,none] [.var 1,.var 2]).isSome
#guard (CprUnbox.restore [none,some 3,none] [.var 1]).isNone
#guard CprUnbox.restore [none,some 3,none] [.var 4,.var 9] == some [.var 4,.scalar 3,.var 9]
#guard CprUnbox.restore [none,some 3,none] [.var 4,.var 9,.var 10] == none
#guard CprUnbox.restore [some 1,some 2] [] == some [.scalar 1,.scalar 2]
#guard CprUnbox.patternFor true [.var 4,.scalar 3,.var 9] == [none,some 3,none]
#guard CprUnbox.keptFields true [.var 4,.scalar 3,.var 9] == [.var 4,.var 9]
#guard CprUnbox.keptFields false [.var 4,.scalar 3,.var 9] == [.var 4,.scalar 3,.var 9]

-- An existing private worker returning an outer sum and an inner product.
-- The public entry still builds the boxed representation. The caller only
-- needs a payload and the producer supplies a constant on one inner lane.
private def table (alt : AnfExp) : AnfModule :=
  let f : AnfFunDecl := {
    name := "produce", params := [(0,.owned),(1,.owned)]
    body := .ifScalar (.var 1)
      (.letVal 2 (.ctorBox 1 [.var 0,.scalar 73])
        (.letVal 3 (.ctorBox 0 [.var 2]) (.ret (.var 3)))) alt }
  let caller : AnfFunDecl := {
    name := "observe", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.directCall 0 [.var 0,.var 1])
      (.cases 2 [
       .mk 0 false [3] (.cases 3 [.mk 1 false [4,5] (.ret (.var 5))] none),
       .mk 1 false [6] (.ret (.var 6))] none) }
  CprUnbox.run ⟨[f,caller],1⟩

private def leaf (k : UInt64) : AnfExp :=
  .letVal 7 (.ctorBox 1 [.var 0,.scalar k])
    (.letVal 8 (.ctorBox 0 [.var 7]) (.ret (.var 8)))

private def trial (k : UInt64) :=
  compactResults? (table (.ifScalar (.var 0) (leaf k)
    (.letVal 9 (.ctorBox 1 [.var 0]) (.ret (.var 9))))) (fun _ => false)

#guard (trial 73).any validPacket
-- A second producer with a different fixed literal invalidates the plan.
#guard (trial 74).isNone

-- Both the directly specialized caller and an independent user of the
-- retained boxed entry must agree. In particular a nonzero inner tag
-- cannot be reconstructed with the default product tag.
#guard (trial 73).any fun m =>
  let publicEntry := { m with entryFunc := 0 }
  let args : List PureVal := [.scalar 19, .scalar 1]
  (evalPureModule 100 m args matches some (.scalar 73)) &&
  (evalPureModule 100 publicEntry args matches
    some (.ctor 0 [.ctor 1 [.scalar 19, .scalar 73]])) &&
  (evalPureModule 100 m [.scalar 0, .scalar 0] matches some (.scalar 0)) &&
  (evalPureModule 100 publicEntry [.scalar 0, .scalar 0] matches some (.ctor 1 [.scalar 0]))

end CompactResults
