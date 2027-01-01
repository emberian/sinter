-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationOptions
open Sinter.Elab.ObservationDriver

private def help := r#"Usage: lean --run tools/SinterOptimize.lean MODULE --entry NAME (-o FILE | --plan-only --report FILE)
  --laws MODULE       Load a trusted law module (repeatable)
  --explore           Compare more implementations within the attempt budget
  --skip TAG          Exclude an exact strategy (repeatable)
  --prefer TAG        Try a strategy first
  --attempts N        Limit attempts (0–4096, default 96)
  --wakeups N         Limit caller retries (0–4096, default 32)
  --block-width N     Set block width (2–64, 0 disables)
  --tune N            Run trusted standalone programs on N and select by CPU time
                      Repeat with up to 16 inputs. Requires cc and Linux.
  --tune-split        Minimize worst relative cost over distinct inputs.
                      Compile and retest one crossover if predicted useful.
  --alternatives N    Bound additional linked variants (0–8, default 4)
  --compare-native    Build the original too, report phases and compare .text
  --require-change    Require a replacement and, with comparison or tuning, different .text
  --report FILE       Write the full plan and measurement record
  --brief             Print a compact JSON result on success
  --jobs N            Native compiler jobs (default 2)
  --sinterc PATH      Override SINTERC
  --allow-partial     Accept partial definitions in native compilation
  --allow-ffi         Permit externs with --link-lib LIB (incompatible with tuning)
Modules must be prebuilt. Only load modules whose initializers you trust."#

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println help
    return 0
  try
    let started ← IO.monoNanosNow
    let c ← IO.ofExcept (parse args)
    Lean.initSearchPath (← Lean.findSysroot)
    -- Only the host opts in to executing the trusted modules' initializers.
    Lean.enableInitializersExecution
    let env ← IO.withStdout (← IO.getStderr)
      (Lean.importModules (importsFor c.app c.laws) options (loadExts := true))
    let launch ← IO.ofExcept (env.evalConstCheck Host {}
      `Sinter.Elab.ObservationDriver.Host `Sinter.Elab.ObservationDriver.runLoaded).run
    launch env c started
    return 0
  catch e =>
    IO.eprintln s!"optimization failed · {e}"
    return 1
