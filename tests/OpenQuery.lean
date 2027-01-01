-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenQuery

set_option autoImplicit false
namespace Sinter.Jit.OpenQueryTest
open Frontend Term OpenNbe NatPrefix

private def tail := Neutral.head (.fvar (.mkSimple "tail"))
private def allTail := all .zero ty tail.read (predicate 1)
private def listOf := source [2,3,4] 1 tail
private def pending := (inspect {} 1 listOf).get (by decide +kernel)

-- Direct evaluation and repeated resume must expose the same cut.
private def ready (t : Task {} listOf) :=
  (t.ask (bool true) 0 8).any fun d =>
    d.need == tail.read && d.expected == nil .zero ty && (d.try? 4).isNone

#guard ready pending && ((pending.resume 3).task?).any ready
#guard (inspect {} 8 allTail).any fun t =>
  t.frames.length == 1 && (t.ask (bool true) 0 8).length == 1
#guard (inspect {} 8 (all .zero ty tail.read (predicate 3))).any fun t =>
  (t.ask (bool false) 0 8).isEmpty

-- Two different sufficient questions for the same target. At the case
-- frame we need proof of the entire guard. A further step exposes the
-- empty-suffix alternative, keeping all earlier computation suspended.
private def m := KExpr.lam .anonymous (.const (.mkSimple "Bool") []) ty
private def ctx := pending.extend [.cases .casesBool (.succ .zero) m (nat 2) (nat 8),
  .left .add (nat 3)]
private def qs := ctx.ask (nat 11) 1 10
#guard qs.length == 1 && (ctx.ask (nat 42) 1 10).isEmpty
#guard qs.any fun d => d.need == allTail && d.expected == bool true &&
  (d.expand 0 10).any fun q =>
    q.need == tail.read && q.expected == nil .zero ty && (q.try? 16).isNone
#guard (ctx.ask (nat 5) 1 10).any fun d =>
  d.expected == bool false && (d.expand 0 10).isEmpty

-- A real proof, rather than hypothetical evidence about the rigid input.
private def delayed := KExpr.app (.lam .anonymous (.const (.mkSimple "Bool") []) (.bvar 0)) (bool false)
private def test := andThen delayed (.fvar (.mkSimple "opaque"))
private def premise :=
  ((inspect {} 1 test).get (by decide +kernel) |>.ask (bool false) 0 3).head (by decide +kernel)

theorem resolved : CicDefEq {} test (bool false) :=
  premise.close (CicDefEq.beta (n := .anonymous) (a := .const (.mkSimple "Bool") [])
    (b := .bvar 0) (x := bool false))
#guard (premise.try? 4).isSome
end Sinter.Jit.OpenQueryTest

namespace Sinter.Jit.OpenQueryTest
open Frontend Term OpenNbe NatPrefix

-- One program, three different instantiations. The concrete inputs
-- yield opposite answers. The rigid input still carries its demand.
private def code := NatPrefix.prepare {} 1 (List.replicate 1024 7)
#guard reifyNbe (code.supply 12 (quoteList [3,4])).val == bool true
#guard reifyNbe (code.supply 12 (quoteList [0])).val == bool false
#guard (code.supply 12 tail.read).task?.any fun t => t.frames.length == 1
#guard (NatPrefix.prepare {} 7 [8,0]).residual tail.read == bool false
#guard let p := code.extend [.cases .casesBool (.succ .zero) m (nat 2) (nat 8)]
  reifyNbe (p.supply 16 (quoteList [3])).val == nat 8 &&
  reifyNbe (p.supply 16 (quoteList [0])).val == nat 2

end Sinter.Jit.OpenQueryTest

namespace Sinter.Jit.OpenQueryTest
open Frontend Term OpenNbe NatPrefix

-- A prefix exactly at the threshold still needs the suffix. An empty
-- prefix must not imply all of an unknown suffix either.
#guard (schedule {} 3 [] 8).keys == [8] &&
  (schedule {} 3 [7,3] 8).keys == [8] && (schedule {} 3 [7,2] 8).keys == []

-- A user-defined binary source needs only its second argument.
private def binary (x : KExpr × KExpr) := andThen x.2 (andThen (bool false) x.1)
private def family : Family {} (KExpr × KExpr) binary :=
  ⟨fun x => andThen x.2 (bool false),fun _ => .binary .refl .andFalse⟩
private def rightOnly : Family.Support family where
  keys := [3]
  project x := [x.2]
  read xs := andThen (xs.headD default) (bool false)
  enough _ := rfl

example (x y v : KExpr) : family.residual (x,v) = family.residual (y,v) :=
  rightOnly.agree rfl

end Sinter.Jit.OpenQueryTest
