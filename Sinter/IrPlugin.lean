/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Jit.ModulePlugin

/-- Linux companion to the host compiler for Lake's precompiled modules. -/
def main (args : List String) : IO UInt32 :=
  Sinter.Jit.ModulePlugin.run args
