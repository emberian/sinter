/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.ThinMask

set_option autoImplicit false
open Sinter.Object Sinter.Frontend Sinter.Ir Sinter.Perceus Sinter.Cert.LogicalRelation

private def nat := KExpr.const (.mkSimple "Nat") []
private def x := KName.mkSimple "x"
private def entry := KName.mkSimple "keepBits"
private def abi : ThinLink.EntryABI := fun t =>
  if t == .forallE x nat nat then some (1,.scalar) else none

private def compile (mask : Nat) : Except String ThinLink.Image := do
  let body := KExpr.mkApps (.const (.mkStr2 "Nat" "land") []) [.bvar 0,.lit (.natVal mask)]
  let env : KEnv := {decls := [.defn entry [] (.forallE x nat nat) (.lam x nat body)]}
  let obj ← ThinLink.compileModule .x64 false [] env {} [entry] abi
  let some ⟨img,_⟩ := ThinMask.certify abi [encodeModuleObject obj] entry entry.toString mask.toUInt64
    | throw "linked worker did not meet its semantic contract"
  return img

def main (args : List String) : IO Unit := do
  for mask in [42,255,1234567] do
    let image ← IO.ofExcept (compile mask)
    let m := image.ir
    let id := m.entryFunc
    let f := m.funcs[id.toNat]!
    let some (.call _ _ _ j ..) := f.getSlot? 6 | throw (IO.userError "missing boxed fallback")
    let accept := fun slot target =>
      checkInstalled m [(ThinMask.api slot entry.toString mask.toUInt64 target).component]
    unless id > j && accept id j do throw (IO.userError "missing runtime prefix or entry")
    if ThinMask.check m entry.toString (mask+1).toUInt64 || accept (id-1) j || accept id (j-1) then
      throw (IO.userError "accepted incorrect mask, slot or helper target")
    for arg in [0,1,42,123456,2^62-1,2^63-1] do
      let v := tagScalar arg.toUInt64
      let out := tagScalar (arg.toUInt64 &&& mask.toUInt64)
      unless (evalModule 5 m [v] #[]).isNone do throw (IO.userError "early return")
      let some (.returned y _ [snap]) := evalModule 6 m [v] #[]
        | throw (IO.userError "missing return or unexpected observations")
      unless y == out && snap.funcId == id && snap.obsId == 100 && snap.regs[0]? == some v do
        throw (IO.userError "unexpected output or observation")
    if let [dir] := args then IO.FS.writeBinFile s!"{dir}/mask{mask}.elf" image.elf
    IO.println s!"mask {mask}, entry {id}, boxed helper {j}"
