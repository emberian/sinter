/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-! Run with `lake env lean --run tests/AnfArgBounds.lean`. -/
set_option autoImplicit false
open Sinter.Ir Sinter.Perceus Sinter.Perceus.LowerM

-- Two parameters, 256 calls of arity 255 and one shorter call put the
-- final call at offsets 65534, 65535, or 65536. A truncated offset reads
-- parameter 0 instead of the requested parameter 1.
private def manyCalls (pad : Nat) : SinterFunc :=
  let call := fun target k body => AnfExp.letVal 2
    (.directCall target (List.replicate k (.var 0))) body
  let tail := call 2 pad (.tailCall 3 [.var 1])
  let body := (List.range 256).foldr (fun _ b => call 1 255 b) tail
  lowerAnfDecl #[] {name := "offset", params := [(0,.borrowed),(1,.borrowed)], body}

private def join (n : Nat) : SinterFunc :=
  lowerAnfDecl #[] {
    name := "arity", params := [(0,.borrowed)],
    body := .jp 7 (List.range n) (.ret (.var 0)) (.jmp 7 (List.replicate n (.var 0)))}

def main : IO Unit := do
  for n in [254,255,256] do
    let (wire,st) := (pushArgRegs (List.replicate n 1)).run {}
    unless st.failure?.isSome == (n == 256) && (join n).blocks.isEmpty == (n == 256) do
      throw (IO.userError s!"wrong count check for {n}")
    if n < 256 && wire.2.toNat != n then throw (IO.userError "bad arity")
  for pad in [252,253,254] do
    let f := manyCalls pad
    if pad == 254 then
      unless f.blocks.isEmpty && f.name.contains "offset exceeds" do
        throw (IO.userError "wrapped a 65536-word prefix to the first parameter")
    else
      let some (.tailCall _ off n _) := f.getSlot? (f.numOps.toNat - 1)
        | throw (IO.userError s!"missing final call: {f.name}")
      unless off.toNat == 65282 + pad && f.getArgs off n == some [1] do
        throw (IO.userError "incorrect final argument")
  IO.println "PASS ANF argument offsets 65534/65535/65536 and counts 254/255/256"
