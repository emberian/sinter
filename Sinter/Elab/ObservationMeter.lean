/- SPDX-License-Identifier: AGPL-3.0-only -/
import Std.Data.HashMap.Basic

/-! Direct, paired CPU measurements for native entry-point selection. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationMeter

-- Lean exposes a process status without per-child resource accounting.
-- Compile this small wait4 adapter once per comparison, before any sample.
-- This path needs cc, a wait4-capable host and executable temporary storage.
private def helperSource : String := include_str "../../host/sinter_meter.c"

private def compileHelper (dir : System.FilePath) : IO System.FilePath := do
  let src := dir / "meter.c"
  let exe := dir / "meter"
  IO.FS.writeFile src helperSource
  let _ ← IO.Process.run { cmd := "cc", args := #["-std=c11", "-O2", src.toString, "-o", exe.toString] }
  return exe

/-- One row per executable, in caller order. A sample sums user + system
    microseconds over all inputs. Every invocation runs in a fresh process
    with a 15-second deadline. Repeated inputs, including those for the first
    executable, must reproduce the same bytes on each output stream. -/
def detailed (paths : Array System.FilePath) (inputs : Array Nat) : IO (Array (Array (Array Nat))) := do
  if paths.isEmpty || inputs.isEmpty then
    throw (IO.userError "native measurement requires executables and inputs")
  if paths.any (fun p => p.toString.isEmpty || p.toString.contains (Char.ofNat 0)) then
    throw (IO.userError "invalid executable path")
  IO.FS.withTempDir fun dir => do
    let helper ← compileHelper dir
    let out := dir / "stdout"
    let err := dir / "stderr"
    let mut expected : Std.HashMap Nat (ByteArray × ByteArray) := {}
    let mut samples : Array (Array (Array Nat)) := Array.replicate paths.size #[]
    for round in [:6] do
      for i in [:paths.size] do
        let j := if round % 2 == 0 then i else paths.size - 1 - i
        let path := paths[j]!
        let mut sample := #[]
        for n in inputs do
          let result ← IO.Process.output {
            cmd := helper.toString
            args := #[out.toString, err.toString, path.toString, toString n] }
          if result.exitCode != 0 then
            throw (IO.userError s!"native execution failed for {path} at {n} ({result.stderr.trimAscii})")
          let some us := result.stdout.trimAscii.toString.toNat?
            | throw (IO.userError "invalid CPU time from native meter")
          sample := sample.push us
          let stdout ← IO.FS.readBinFile out
          let stderr ← IO.FS.readBinFile err
          match expected[n]? with
          | none => expected := expected.insert n (stdout,stderr)
          | some (a,b) =>
            if a != stdout then
              throw (IO.userError s!"native stdout disagreement for {path} at {n}")
            if b != stderr then
              throw (IO.userError s!"native stderr disagreement for {path} at {n}")
        samples := samples.modify j (·.push sample)
    return samples

def measure (paths : Array System.FilePath) (inputs : Array Nat) : IO (Array (Array Nat)) := do
  return (← detailed paths inputs).map fun trials => trials.map (·.foldl (· + ·) 0)

end Sinter.Elab.ObservationMeter
