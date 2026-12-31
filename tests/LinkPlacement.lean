/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.LinkPlacement

/-! Run with `lake env lean --run tests/LinkPlacement.lean` after building sinterc.
A same-arity call back to the caller has the same object evidence and the
same ABI shape as the actual import. Check placement independently of the
native witness so the wrong provider alone must trigger rejection. -/
set_option autoImplicit false
open Sinter.Object Sinter.Object.ModuleObject Sinter.Object.ThinLink
open Sinter.Runtime Sinter.Ir Sinter.Frontend

private def source? (raw : ByteArray) : Option Source := do
  let some ⟨o,h⟩ := (decodeForLink raw).attach | none
  return ⟨raw,o,o.procedures.toArray,h,rfl⟩

private def decodeBody (cert : ByteArray) (ρ : UInt16 → UInt16) : Option Body :=
  match dec : Evidence.decode cert with
  | none => none
  | some e =>
    match hx : e.fn.decodeAllSlots with
    | none => none
    | some xs => Body.relocate cert e dec xs hx ρ

private def body? (u : Source) (ρ : UInt16 → UInt16) : Option Body := do
  decodeBody (← u.procedures[0]?).certificate ρ

private def attempt (left right : Source) : Option (List Bool) := do
  let src := runtimeSource true
  -- Keep all helpers so the first imported slot coincides with the
  -- first user slot in this candidate. Only the bad call changes.
  let roots := List.range src.funcs.size
  let some ⟨rt,ok⟩ := (Sinter.Opt.pruneUnreachableRuntime src.funcs.size roots src).attach | none
  let count := rt.rtCount
  let index : Std.HashMap Key Nat := (({} : Std.HashMap Key Nat).insert (0,0) 0).insert (1,0) 1
  let inputs := [left.bytes,right.bytes]
  let layout : Layout := ⟨#[left,right],#[(0,0),(1,0)],rt,⟨true,roots,ok⟩⟩
  let [a] := left.obj.interface.exports | none
  let [b] := right.obj.interface.exports | none
  let lookup := fun (n : KName) => if n == a.name then some (0,0) else some (1,0)
  let f ← body? left id
  let g ← body? right id
  let bad ← body? right (fun j => if j.toNat == count then (count+1).toUInt16 else j)
  guard (g.calls.any (·.1.toNat == count))
  let test := fun (bodies : Array Body) (entry : Nat) (inputs : List ByteArray) (idx : Std.HashMap Key Nat) =>
    let m : SinterModule := ⟨rt.ir.funcs ++ bodies.map Body.fn,entry.toUInt16,.empty⟩
    (certify layout inputs b.name m idx lookup bodies).isSome
  return [test #[f,g] (count+1) inputs index, test #[f,bad] (count+1) inputs index,
    test #[f,g] count inputs index, test #[f,g] (count+1) inputs.reverse index,
    test #[f,g] (count+1) inputs (index.insert (1,0) 0)]

def main (args : List String) : IO Unit := do
  let cli ← IO.FS.realPath (args.headD ".lake/build/bin/sinterc")
  let lean ← IO.appPath
  IO.FS.withTempDir fun dir => do
    let run := fun (cmd : System.FilePath) (args : Array String) =>
      IO.Process.run {cmd := cmd.toString, args, cwd := some dir, env := #[("LEAN_PATH",some dir.toString)]}
    IO.FS.writeFile (dir / "Left.lean") "def keep (x : Nat) := x\n"
    IO.FS.writeFile (dir / "Right.lean") "import Left\ndef forward (x : Nat) := keep x\n"
    for name in ["Left","Right"] do
      let _ ← run lean #["-o",name ++ ".olean",name ++ ".lean"]
    let _ ← run cli #["compile-mod","Left.olean","-o","Left.sinter.o"]
    let _ ← run cli #["compile-mod","Right.olean","--deps","Left.sinter.o","-o","Right.sinter.o"]
    let _ ← run cli #["link-mods","Right.sinter.o","Left.sinter.o","--entry","forward","-o","app"]
    let out ← run (dir / "app") #["421"]
    unless out == "421\n" do throw (IO.userError s!"wrong linked result {out}")
    let load := fun name => do
      let some u := source? (← IO.FS.readBinFile (dir / name))
        | throw (IO.userError s!"bad object {name}")
      pure u
    let some tests := attempt (← load "Left.sinter.o") (← load "Right.sinter.o")
      | throw (IO.userError "fixture has no imported call")
    unless tests == [true,false,false,false,false] do
      throw (IO.userError s!"valid, wrong import, wrong entry, swapped inputs, duplicate slot: {tests}")
    IO.println "PASS linked execution and four invalid placements"
