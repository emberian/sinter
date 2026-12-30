/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf
import Sinter.Opt.SsaMin

/-! Exercise the fast lookups against independent specifications. Run with
    lake env lean --run tests/anf_liveness_check.lean. -/

open Sinter.Perceus Sinter.Opt

private def names := #[0, 1, 15, 16, 17, 62, 63, 64, 65, 127, 128, 1023, 1024,
  262143, 262144, 1000000, 1000001, 2^72]

private def values (x y z : Nat) : List AnfRhs :=
  let a := AnfAtom.var y
  let b := AnfAtom.var z
  let xs := [a,.scalar 3,b,a]
  [.atom a,.prim .add a b,.ctorBox 1 xs,.reuseCtor x 2 xs,.projField x 0,.directCall 1 xs,
   .returnFields 1 xs,.readResult x (some 1) true,.papData 2 [] 4 xs,.dispatch [] (.var x) xs,
   .mkPap 1 4 xs,.applyN (.var x) xs,.mkArray xs,.arrayReserve a,.arrayReplicate a b,
   .arraySwapCow x a b,.arrayLen x,.arrayGet x b,.arraySetCow x a b,.arrayPushCow x a,
   .runtimeCall (.ref .ptrEq) xs]

private def check (e : AnfExp) (l : LiveInfo) : IO Unit := do
  for x in names do
    unless l.free.contains x == expMentionsVar x e do
      throw (IO.userError s!"incorrect liveness for {x} in {repr e}")

def main : IO Unit := do
  for i in [:names.size] do
    let x := names[i]!
    let y := names[(i+1)%names.size]!
    let z := names[(i+7)%names.size]!
    let w := names[(i+11)%names.size]!
    for r in values x y z do
      let a := AnfExp.letVal w r (.dup w (.drop x (.ret (.var w))))
      let b := AnfExp.reset x z 1 [y] (.dropReuse x (.jmp 0 [.var y, .var w]))
      let c := AnfExp.ifScalar (.var y) b (.tailCall 1 [.var w, .var x])
      let d := AnfExp.cases w [.mk 0 false [y] a,.mk 1 false [z] c] (some b)
      let e := AnfExp.jp 0 [w] d a
      let l := LiveInfo.build e
      check e l
      check a l.second
      check d l.first
      check b l.first.second
      check a l.first.first.first
      check c l.first.first.second
      check b l.first.first.second.first
  let mut small := Min.Table.empty 4096
  let mut large := Min.Table.empty 1000000000
  for i in [:8192] do
    let k := i*733 % 4096
    let v := if i % 3 == 0 then i + 0xfffffffe else i
    small := small.put k v
    large := large.put (k*200000) v
  for i in [:4096] do
    unless small.get i == large.get (i*200000) && (large.get (i*200000+1)).isNone do
      throw (IO.userError s!"incorrect next-use distance at {i}")
  IO.println "ANF liveness and next-use lookups agree"
