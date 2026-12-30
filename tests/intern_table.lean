/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Refine.InternTable

open Sinter.Frontend

private def name (i : Nat) : KName :=
  if i % 2 == 0 then .num (.mkSimple "x") (i/2)
  else .str (.mkSimple "x") (toString (i/2))

def main : IO Unit := do
  -- The two alternatives print identically but have different constructors.
  let mut ids : InternTable := {}
  let mut values : FlatSymMap Nat := {}
  let mut dense : NameMap Nat := {}
  for i in [:4096] do
    let n := name i
    let some (id,t) := ids.intern? n | throw (IO.userError "allocation failed")
    unless id.toNat == i do throw (IO.userError "aliased name")
    ids := t
    values := values.insert id i
    dense := dense.insert n i
  values := values.insert 4294967295 3
  for i in [:4096] do
    let n := name i
    let id := i.toUInt32
    unless ids.find? n == some id && ids.resolve id == some n &&
      (ids.intern n).1 == id && values.find? id == some i && dense.find? n == some i do
      throw (IO.userError "round trip failed")
    values := values.insert id (i+1)
    dense := dense.insert n (i+1)
  for i in [:4096] do
    unless values.find? i.toUInt32 == some (i+1) && dense.find? (name i) == some (i+1) do
      throw (IO.userError "shadowing failed")
  unless values.rows.size == 4097 && values.find? 4294967295 == some 3 &&
      (values.find? 4096).isNone && (ids.find? .anonymous).isNone &&
      LinearProbe.probe #[2,0,1] (· == 1) 3 2 == 0 &&
      LinearProbe.probe #[1,2,3] (fun _ => false) 3 2 == 3 do
    throw (IO.userError "sentinel or wraparound failed")
  IO.println "PASS 4096 names, dense and sparse replacement, sentinel and wrapped probes"
