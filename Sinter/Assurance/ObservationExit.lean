-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Assurance.OleanReplay
import Sinter.Assurance.DischargedStages

/-! Postconditions for the two native images of an installed projection.
The exit test is chosen after installation. Both machines must use the
same source event, even if the test forgets part of the returned word. -/
set_option autoImplicit false
namespace Sinter.Assurance.Project
open Frontend Perceus Ir Cert Erasure Object

variable {src : Source} {entry : KName}

def encoded (n : Fin (2^62)) := (tagScalar n.val.toUInt64).toBitVec

/-- A target question pulls back to a source question by the return ABI. -/
def accepts (Q : BitVec 64 → Prop) (v : Fin (2^62)) := Q (encoded v)

/-- The decoded program evaluated to one answer. Every compatible
    continuation can interrogate that same answer through either register. -/
theorem Package.observeExit (pkg : Package src entry) (input : Fin (2^62)) :
    ∃ result : Fin (2^62),
      CicSemantics pkg.env entry ⟨[.core (.nat input.val)],.core (.nat result.val)⟩ ∧
      ∃ log,
        (∃ s, XEntry Elf64Exe.base pkg.files.elf pkg.files.xCode pkg.files.xCfg.entry
          (Identity.call input).words (Identity.call input).world.views s ∧
          ∀ oracle, IsaSimulation.X86.Quiet profile oracle → ∀ cursor,
            ∃ n t j, ZellicX86.run profile oracle n s cursor = (.running t,[],j) ∧
              XExit s t (.returned (tagScalar result.val.toUInt64) (Identity.call input).world.views log) ∧
              ∀ Q : BitVec 64 → Prop, accepts Q result ↔ Q t.cpu.gpr.rax) ∧
        (∃ s, AEntry NativePorts.Darwin.base pkg.files.mach pkg.files.aCode pkg.files.aCfg.entry
          (Identity.call input).words (Identity.call input).world.views s ∧
          ∃ n, read_err (_root_.run n s) = .None ∧
            AExit s (_root_.run n s) (.returned (tagScalar result.val.toUInt64)
              (Identity.call input).world.views log) ∧
            ∀ Q : BitVec 64 → Prop, accepts Q result ↔ Q (read_gpr 64 0 (_root_.run n s))) := by
  obtain ⟨_,runs,replay⟩ := pkg.trace [input]
  cases replay with
  | @cons _ r _ _ h _ =>
    obtain ⟨delivered,mem,w,hw,ret⟩ := h
    have eq : tagScalar input.val.toUInt64 = w := List.cons.inj hw |>.1
    subst w
    obtain ⟨_,_,_,_,_,_,xrun,arun⟩ := delivered
    rw [ret,mem] at xrun arun
    refine ⟨input,pkg.event (.nat input.val),r.log,?_,?_⟩
    · obtain ⟨s,ent,exec⟩ := xrun.complete
      refine ⟨s,ent,?_⟩
      intro oracle quiet cursor
      obtain ⟨n,t,j,ev,exit,_⟩ := exec oracle quiet cursor
      exact ⟨n,t,j,ev,exit,fun Q => by rw [exit.1]; rfl⟩
    · obtain ⟨s,ent,n,ok,exit,_⟩ := arun.complete
      exact ⟨s,ent,n,ok,exit,fun Q => by rw [exit.1]; rfl⟩

end Sinter.Assurance.Project
