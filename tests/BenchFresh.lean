-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Data.Json
import Lean.Util.Path

/-! Compare fresh builds of a trusted executable, with separate clocks for
    source processing, each backend and the complete automatic path.
    Supply project modules in dependency order, with the driver last. -/
open Lean System
set_option autoImplicit false

private def run (dir : FilePath) (cmd : String) (args : Array String)
    (path : String) : IO Unit := do
  let r ← IO.Process.output {cmd, args, cwd := some dir, env := #[("LEAN_PATH",some path)]}
  unless r.exitCode == 0 do
    throw (IO.userError s!"{cmd} {args} failed ({r.exitCode})\n{r.stdout}{r.stderr}")

private def stage (base : FilePath) (names : List String) : IO (Array String) := do
  let mut units := #[]
  for n in names do
    unless (n.splitOn ".").all (fun part => !part.isEmpty &&
        part.toList.all fun c => c.isAlphanum || c == '_' || c == '\'') do
      throw (IO.userError s!"expected a module name, got {n}")
    let stem := n.replace "." "/"
    let src := stem ++ ".lean"
    let dst := base / src
    IO.FS.createDirAll (dst.parent.getD base)
    IO.FS.writeBinFile dst (← IO.FS.readBinFile src)
    units := units.push stem
  return units

private def ms (t u : Nat) : Float := (u-t).toFloat / 1000000

private def trial (round : Nat) (entry app : String) (n : Nat) (names : List String)
    (planner compiler : FilePath) (builder : Option FilePath) (flags : Array String) :
    IO Unit := IO.FS.withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let stock := tmp / "stock"
  let auto := tmp / "auto"
  let direct := tmp / "direct"
  let source := tmp / "source"
  let mut timings := Json.mkObj [("round",toJson round)]
  -- An explicit --sinterc selects the separate worker and disables the
  -- typed handoff. Only ask for that mode on an actual user override.
  let workerArgs := if (← IO.getEnv "SINTERC").isSome then
      #["--sinterc",compiler.toString]
    else #[]
  -- Rotate the three independent source builds so each goes first once.
  let modes := if builder.isSome then #["stock","auto","source"] else #["stock","auto"]
  for i in [:modes.size] do
    let tag := modes[(i + round - 1) % modes.size]!
    if let some binary := builder.filter (fun _ => tag == "source") then
      let src := tmp / "sources"
      discard <| stage src names
      let start ← IO.monoNanosNow
      run src binary.toString (#[".",app,"--entry",entry,
        "--jobs","2","--brief","--report","plan.json","-o",source.toString] ++ workerArgs ++ flags)
        ((← IO.getEnv "LEAN_PATH").getD "")
      let total := ms start (← IO.monoNanosNow)
      let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (src / "plan.json")))
      let info ← IO.ofExcept (j.getObjVal? "source")
      let units ← IO.ofExcept (info.getObjValAs? (Array Json) "modules")
      let actual ← units.mapM fun u => IO.ofExcept (u.getObjValAs? String "module")
      unless actual.size == names.length && names.all actual.contains do
        throw (IO.userError s!"source closure differs from stock inputs: {actual}")
      timings := timings.setObjVal! tag <| Json.mkObj [("totalMs",toJson total),
        ("frontend",info),("compiledEntry",j.getObjValD "compiledEntry"),("nativeHost",j.getObjValD "nativeHost"),
        ("stagesMs",j.getObjValD "stagesMs")]
      continue
    let stockBuild := tag == "stock"
    let dir := tmp / (if stockBuild then "c" else "olean")
    let units ← stage dir names
    let path := dir.toString
    let full := path ++ ":" ++ (← IO.getEnv "LEAN_PATH").getD ""
    let start ← IO.monoNanosNow
    for u in units do
      let extra := if stockBuild then #["-Dcompiler.postponeCompile=false","-c",u++".c"] else #[]
      run dir "lean" (#["-R",".","-o",u++".olean"] ++ extra ++ #[u++".lean"]) path
    let mid ← IO.monoNanosNow
    if stockBuild then
      run dir "leanc" (#["-O3","-DNDEBUG"] ++ units.map (· ++ ".c") ++ #["-o",stock.toString]) path
    else
      run dir planner.toString (#[app,"--entry",entry,
        "--jobs","2","--brief","--report","plan.json","-o",auto.toString] ++ workerArgs ++ flags) full
    let finish ← IO.monoNanosNow
    timings := timings.setObjVal! tag <| Json.mkObj [("sourceMs",toJson (ms start mid)),
      ("buildMs",toJson (ms mid finish)),("totalMs",toJson (ms start finish))]
  -- Time the ordinary backend independently, with precisely the original
  -- inputs identified by the planner. Never include the generated plan.
  let dir := tmp / "olean"
  let report ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "plan.json")))
  timings := timings.setObjVal! "nativeHost" (report.getObjValD "nativeHost")
  let original : Array String ← IO.ofExcept (report.getObjValAs? (Array String) "originalInputs")
  let lib := ((← findSysroot) / "lib" / "lean").toString ++ "/"
  let (libs, files) := original.partition (·.startsWith lib)
  IO.FS.writeFile (dir / "lib") (String.join (libs.toList.map (· ++ "\n")))
  let args := #["compile-olean","--lib-list","lib"] ++ files ++
    #["--entry",entry,"--jobs","2","--no-catalog","--exe","--verify","-o",direct.toString] ++
    flags.filter (· == "--allow-partial")
  let start ← IO.monoNanosNow
  run dir compiler.toString args dir.toString
  let directMs := ms start (← IO.monoNanosNow)
  for input in [0,1,17,n] do
    let invoke := fun (bin : FilePath) =>
      IO.Process.binOutput {cmd := "timeout", args := #["30",bin.toString,toString input]}
    let reference ← invoke stock
    for exe in (if builder.isSome then [direct,auto,source] else [direct,auto]) do
      let r ← invoke exe
      unless reference.exitCode == 0 && r.exitCode == 0 && r.stdout == reference.stdout &&
          r.stderr == reference.stderr do
        throw (IO.userError s!"{exe} disagreed with stock or failed at {input}")
  for key in ["compiledEntry","stagesMs"] do
    timings := timings.setObjVal! key (← IO.ofExcept (report.getObjVal? key))
  IO.println (timings.setObjVal! "directMs" (toJson directMs)).compress

def main (args : List String) : IO Unit := do
  let builder ← if args.contains "--source" then
      some <$> IO.FS.realPath ((← IO.getEnv "SINTER_BUILD").getD ".lake/build/bin/sinter-build")
    else pure none
  let args := args.filter (· != "--source")
  let (flags,args) := args.partition (fun x => x == "--allow-partial" || x == "--explore")
  let entry :: count :: names := args
    | throw (IO.userError "usage: BenchFresh.lean [--source] [--allow-partial] [--explore] ENTRY N [DEP ...] APP")
  let some app := names.getLast? | throw (IO.userError "missing application module")
  let some n := count.toNat? | throw (IO.userError "expected a natural number")
  let planner ← IO.FS.realPath ((← IO.getEnv "SINTER_OPTIMIZE").getD ".lake/build/bin/sinter-optimize")
  let compiler ← IO.FS.realPath ((← IO.getEnv "SINTERC").getD ".lake/build/bin/sinterc")
  for i in [1:4] do trial i entry app n names planner compiler builder flags.toArray
