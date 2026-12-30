/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.DemandUnpack

open Sinter.Perceus

private def sample (base size : Nat) : AnfFunDecl :=
  let args := (List.range 48).map (base + ·)
  let done := AnfExp.tailCall 0 (args.map .var)
  let body := (List.range size).foldr (fun i rest =>
    .letVal (base+48+i) (.prim .add (.var (base+i%48)) (.scalar 1)) rest) done
  {name := "sample", params := args.map (·, .owned), body}

def main (args : List String) : IO Unit := do
  let size := ((args.headD "12000").toNat?).getD 12000
  let ds := [sample 1234567 size,
    {name := "sparse", params := [(0,.owned),(255,.owned),(256,.owned),(2^70,.borrowed)],
      body := .jp 0 [255] (.ret (.var 255)) (.ifScalar (.var 256)
        (.letVal 0 (.atom (.var 256)) (.ret (.var 0))) (.ret (.var (2^70))))}]
  let t := [List.replicate 48 ParamDemand.usedOnce]
  IO.println s!"nodes={size} declarations={ds.length}"
  let start ← IO.monoNanosNow
  let fast := Demand.equations ds t
  let mid ← IO.monoNanosNow
  let spec := ds.map fun d => d.params.map fun p => Demand.uses (Demand.row t) d.body p.1
  let stop ← IO.monoNanosNow
  unless fast = spec do throw (IO.userError "demand mismatch")
  IO.println s!"demand mask_ns={mid-start} pointwise_ns={stop-mid}"

  -- Each step can propagate nonzero demand by just one call. The cache
  -- must distinguish changing direct or tail inputs from stable rows.
  let depth := ((args[1]?.getD "128").toNat?).getD 128
  let chain : List AnfFunDecl := (List.range depth).map fun i =>
    { name := "relay", params := [(17,.owned),(18,.owned)]
      body := if i+1 == depth then .ret (.var 17)
              else if i % 2 == 0 then .tailCall (i+1) [.var 17,.var 18]
              else .letVal 19 (.directCall (i+1) [.var 17,.var 18]) (.ret (.var 19)) }
  let init := chain.map fun d => d.params.map fun _ => ParamDemand.absent
  let before ← IO.monoNanosNow
  let cached := Demand.analyze chain
  let after ← IO.monoNanosNow
  let expected := Demand.solve chain (Demand.total (Demand.total Demand.credit) init) init
  let endTime ← IO.monoNanosNow
  unless cached = expected ∧ cached = List.replicate depth [.usedOnce,.absent] do
    throw (IO.userError "call-chain demand mismatch")
  IO.println s!"chain rows={cached.length} cached_ns={after-before} uncached_ns={endTime-after}"
