-- SPDX-License-Identifier: AGPL-3.0-only
import Lean
import Sinter.Ir.SinterSsa
import Sinter.Ir.WfFast
import Sinter.Backend.RegAlloc
import Sinter.Perceus.Anf
import Sinter.Object.Elf64Exe
import Sinter.Object.MachO64Host
import Sinter.Cert.CheckNative
import Sinter.Opt.SsaDce

/-! Inspect the compiler extension itself, including private and scoped rules. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut found : NameSet := {}
  for i in [:env.header.modules.size] do
    let mod := env.header.modules[i]!.module
    unless (`Sinter).isPrefixOf mod do continue
    for entry in Compiler.CSimp.ext.ext.getModuleEntries env i do
      let e := match entry with | .global e | .scoped _ e => e
      found := found.insert e.thmName
      let axs ← collectAxioms e.thmName
      logInfo m!"{e.thmName} {axs}"
      unless axs.all (fun ax => ax == `propext || ax == `Quot.sound) do
        logError m!"{mod}: {e.thmName} depends on {axs}"
  for name in [``Sinter.Ir.SinterFunc.getArgs_eq_window, ``Sinter.Ir.SinterFunc.getTableList_eq_window] do
    let axs ← collectAxioms name
    logInfo m!"{name} {axs}"
    unless axs.all (fun ax => ax == `propext || ax == `Quot.sound) do
      throwError "{name} depends on {axs}"
  logInfo m!"Audited {found.toList.length} Sinter compiler rewrites"
