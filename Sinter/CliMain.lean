-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Cli

def main (args : List String) : IO UInt32 :=
  Sinter.Cli.runCli args
