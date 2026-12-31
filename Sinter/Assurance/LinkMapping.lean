/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ThinProjection
import Sinter.Assurance.NativeX64LinkCall

/-! The entry is selected by the object linker, after relocation.
No re-emission of the whole module is required for native execution. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.ThinProjection
open Sinter.Ir Sinter.Cert Sinter.Perceus Sinter.Object LogicalRelation Elf64Exe
open ZellicX86

variable {abi : ThinLink.EntryABI} {inputs : List ByteArray} {name : Frontend.KName}
  {img : ThinLink.Image}

theorem mapped (link : ThinLink.linkMods abi inputs name = some img) :
    XMapping img.code img.witness.funcs[img.ir.entryFunc.toNat]!.entryOff base img.elf := by
  obtain ⟨f,atF,offset⟩ := ThinLink.linkMods_entry link
  apply XMapping.static _ (ThinLink.linkMods_standalone link)
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp atF
  rw [getElem!_pos img.witness.funcs img.ir.entryFunc.toNat lt,offset]

structure Checked (abi : ThinLink.EntryABI) (inputs : List ByteArray) (name : Frontend.KName) where
  image : ThinLink.Image
  link : ThinLink.linkMods abi inputs name = some image
  route : Route image.ir.entryFunc .tagged63
  rows : route.accepts image.ir = true
  machine : Native.LinkCall.validate image.ir image.code image.witness = true

def certify (abi : ThinLink.EntryABI) (inputs : List ByteArray) (name : Frontend.KName) :
    Option (Checked abi inputs name) := do
  match link : ThinLink.linkMods abi inputs name with
  | none => none
  | some image =>
    let r ← infer image.ir .tagged63 image.ir.funcs.size image.ir.entryFunc
    if ok : r.accepts image.ir && Native.LinkCall.validate image.ir image.code image.witness then
      return ⟨image,link,r,(Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2⟩
    else none

theorem Checked.objects (p : Checked abi inputs name) :
    ThinLink.Linked inputs name p.image ∧ checkModuleWf p.image.ir = true ∧
    writeStandaloneElf64Exe p.image.launch p.image.code = some p.image.elf ∧
    checkStandaloneElf64Exe p.image.elf = true ∧
    p.image.elf.extract codeOff p.image.elf.size = p.image.code :=
  ⟨ThinLink.linkMods_linked p.link,thinLink_wf p.link,ThinLink.linkMods_standalone p.link,
    (ThinLink.linkMods_certified p.link).2.1,(ThinLink.linkMods_certified p.link).2.2.1⟩

theorem Checked.run (p : Checked abi inputs name) {W : World} (heap : HeapOK W)
    {x : UInt64} (small : x.toNat < 2^63) {reserve table sp}
    (placed : Placement.x64 base p.image.elf p.image.code [tagScalar x] W.views reserve table sp)
    (space : 8 ≤ reserve) (can : Addr.canonical profile.feat.la57 sp = true) :
    ∃ U log, let out := StepOutcome.returned (tagScalar x) U.views log
      evalModule p.route.cost p.image.ir [tagScalar x] W.views = some out ∧
      HeapOK U ∧ U.owners = W.owners ∧ Preserves (retained W) W U ∧
      XExecution base p.image.elf p.image.code p.image.launch.entry [tagScalar x] W.views out := by
  obtain ⟨U,log,ev,ok,owners,pres⟩ := p.route.answer p.link p.rows heap small
  obtain ⟨s,_,exec⟩ := Native.LinkCall.validate_sound p.machine (mapped p.link)
    heap.spatial placed space can ev
  obtain ⟨f,atF,offset⟩ := ThinLink.linkMods_entry p.link
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp atF
  rw [getElem!_pos p.image.witness.funcs p.image.ir.entryFunc.toNat lt,offset] at exec
  exact ⟨U,log,ev,ok,owners,pres,s,exec⟩

end Sinter.Assurance.ThinProjection
