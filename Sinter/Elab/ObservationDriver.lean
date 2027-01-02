-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationBuild
import Sinter.Elab.ObservationMeter
import Sinter.Elab.ObservationTuning
import Sinter.Elab.ObservationSplit

/-! One source search, one module containing the checked implementations,
    and a choice among their native images. Keep the output private until
    all requested checks have succeeded. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationDriver
open Lean System ObservationTuning

private def get (j : Json) (key : String) := (j.getObjVal? key).toOption.getD .null
private def array (j : Json) (key : String) := ((get j key).getArr?).toOption.getD #[]
private def string (j : Json) (key : String) := ((get j key).getStr?).toOption.getD ""

private def absolute (p : FilePath) : IO FilePath := do
  let cwd ← IO.Process.getCurrentDir
  let p := if p.isAbsolute then p else cwd / p
  let dir := p.parent.getD "."
  IO.FS.createDirAll dir
  let some name := p.fileName | throw (IO.userError s!"expected file name {p}")
  return (← IO.FS.realPath dir) / name

private def native (c : Config) (work lib : FilePath) (entry : String)
    (inputs : Array String) (generated : Bool) (dest : FilePath) : IO IO.Process.Output := do
  let (libs,files) := inputs.partition (·.startsWith (lib.toString ++ "/"))
  if let some run := c.backend then
    let rest := if generated then files.push (work / "SinterPlan.olean").toString else files
    let res ← run {
      library := libs, files := rest, entry, output := dest
      jobs := c.jobs, allowPartial := c.allowPartial, profile := c.compareNative
      allowFfi := c.allowFfi, linkLibs := c.libs.toList }
    if !c.brief then
      IO.print res.stdout
      IO.eprint res.stderr
    return res
  let catalog := work / "imports.txt"
  IO.FS.writeFile catalog (String.join (libs.toList.map (· ++ "\n")))
  let mut args := #["compile-olean","--lib-list",catalog.toString] ++ files
  if generated then args := args.push (work / "SinterPlan.olean").toString
  args := args ++ #["--entry",entry,"--exe","--verify","--no-catalog","--jobs",toString c.jobs,
                    "-o",dest.toString]
  if c.allowPartial then args := args.push "--allow-partial"
  if c.compareNative then args := args.push "--profile"
  if c.allowFfi then
    args := args.push "--allow-ffi"
    for l in c.libs do args := args ++ #["--link-lib",l]
  let mut cmd := c.compiler.getD ((← IO.getEnv "SINTERC").getD "")
  if cmd.isEmpty then cmd := if ← System.FilePath.pathExists ".lake/build/bin/sinterc" then
    ".lake/build/bin/sinterc" else "sinterc"
  let res ← IO.Process.output {cmd,args}
  if !c.brief then
    IO.print res.stdout
    IO.eprint res.stderr
  return res

private def summary (data : Json) : Json := Id.run do
  let p := get data "plan"
  let cuts := array p "cuts"
  let trials := array p "trials"
  let chosen := cuts.map fun cut => (((cut.getArrVal? 1).toOption.getD .null).getArrVal? 0).toOption.getD .null
  let parts := (trials.filter fun t => chosen.contains (get t "candidate")).flatMap (array · "components")
  let tags := (trials.filter fun t => (chosen ++ parts).contains (get t "candidate")).map (get · "strategy")
  let rows := array (get data "tuning") "results"
  let images := rows.map fun row =>
    let alt := (array data "alternatives").find? fun v => get v "entry" == get row "entry"
    let edits := (array (alt.getD .null) "edits").map (get · "strategy")
    let worst := get row "worstBasisPoints"
    Json.mkObj <| [("entry",get row "entry"),("edits",.arr edits),("cpuMs",get row "medianMs"),
      ("bytes",get row "textBytes"),("sameTextAs",get row "sameTextAs")] ++
      (if worst == .null then [] else [("worstBasisPoints",worst)])
  let dispatch := get (get data "tuning") "dispatch"
  let source := get data "source"
  return Json.mkObj <| [("selected",get p "selected"),("compiled",get data "compiledEntry"),
    ("nativeHost",get data "nativeHost"),("trials",toJson trials.size),
    ("truncated",get p "truncated"),("cuts",toJson cuts.size),
    ("strategies",.arr (tags.take 8)),("totalMs",get data "totalMs"),("images",.arr images)] ++
    (if rows.isEmpty then [] else [("inputs",get (get data "tuning") "inputs")]) ++
    (if dispatch == .null then [] else [("dispatch",dispatch)]) ++
    (if get data "comparison" == .null then [] else [("comparison",get data "comparison")]) ++
    (if source == .null then [] else [("sourceMs",get source "totalMs")])

private def ms (start : Nat) : IO Json := do
  return toJson (((← IO.monoNanosNow) - start).toFloat / 1000000)

private def publish (data : Json) (report : Option FilePath) (brief : Bool) : IO Unit := do
  if let some path := report then IO.FS.writeFile path (data.compress ++ "\n")
  if brief then IO.println (summary data).compress
  else
    let p := get data "plan"
    for row in array (get data "tuning") "results" do
      IO.println s!"{string row "entry"} · {get row "medianMs"} ms CPU"
    let final := if get data "compiledEntry" == .null then string p "selected" else string data "compiledEntry"
    IO.println s!"{string p "entry"} → {final} · {(array p "trials").size} attempts · {get data "totalMs"} ms total"
    if get data "comparison" != .null then IO.println (get data "comparison").compress

private structure Image where
  entry : String
  path : FilePath
  deriving Inhabited

/-- Decode optional diagnostics from the existing compiler profile stream.
    Unknown or missing fields stay absent. They never authorize an image
    or determine whether the machine code changed. -/
def profileFields (log : String) : Json := Id.run do
  let mut phases := Json.mkObj []
  let mut counts := Json.mkObj []
  for line in log.splitOn "\n" do
    match line.splitOn " " with
    | ["PROFILE",name,ns,"ns"] =>
      if let some t := ns.toNat? then phases := phases.setObjVal! name (toJson t)
    | ["PROFILE","ANF","slots",n,"->",r,"reachable","->",l,"lowered"] =>
      if let (some a,some b,some c) := (n.toNat?,r.toNat?,l.toNat?) then
        counts := counts.setObjVal! "anfSlots" (toJson a)
          |>.setObjVal! "reachable" (toJson b) |>.setObjVal! "lowered" (toJson c)
    | "ERASURE" :: fields | "CONE" :: fields | "SPECIALIZE" :: fields | "PREPARED" :: fields =>
      for field in fields do
        let [name,num] := field.splitOn "=" | continue
        if ["workers","exports","inputs","modules","reads","companionPairs","publicModules",
            "workerBuilds","workerReuses","workerImports","workerDeferrals"].contains name then
          if let some n := num.toNat? then counts := counts.setObjVal! name (toJson n)
    | _ => pure ()
  return Json.mkObj [("phasesNs",phases),("counts",counts)]

private def readText (img : Image) : IO ByteArray := do
  let some b := text? (← IO.FS.readBinFile img.path)
    | throw (IO.userError s!"invalid text section for {img.entry}")
  return b

/-- Return the path of the actual measured representative. Enforce
    byte and sample checks before making a candidate visible to callers. -/
private def compete (images : Array Image) (c : Config) :
    IO (Image × Array Json × Option ObservationSplit.Split) := do
  let code ← images.mapM readText
  let runs ← ObservationMeter.detailed (images.map (·.path)) c.tune
  let samples := runs.map fun trials => trials.map (·.foldl (· + ·) 0)
  let rows ← IO.ofExcept (summarize (images.map (·.entry)) code samples)
  let times ← IO.ofExcept (runs.mapM (ObservationSplit.medians c.tune))
  let details := rows.map fun r =>
    r.json.setObjVal! "perInputMs" (toJson (times[r.index]!.map (fun t => t.toFloat / 2000)))
  if c.split then
    let outcome ← IO.ofExcept (ObservationSplit.decide c.tune rows times c.requireChange)
    let ratios ← IO.ofExcept (ObservationSplit.ratios rows times c.tune.size)
    let details := details.mapIdx fun i row =>
      row.setObjVal! "worstBasisPoints" (toJson (ratios[i]!.foldl max 0))
    return (images[outcome.best]!,details,outcome.proposal)
  let some winner := choose rows c.requireChange
    | throw (IO.userError "no replacement changed the original .text section")
  return (images[winner.index]!,details,none)

private def emit (c : Config) (dir : FilePath) (prepared : ObservationBuild.Prepared)
    (data : IO.Ref Json) (stages : IO.Ref Json) : IO (Option Image) := do
  let record := prepared.manifest
  let chosen := record.plan.selected.toString
  let original := c.entry.toString
  let changed := chosen != original
  if !changed && c.requireChange then throw (IO.userError "search produced no checked replacement")
  if c.planOnly then return none
  let lib := (← findSysroot) / "lib" / "lean"
  let baseline ← IO.mkRef (none : Option ByteArray)
  let build := fun (entry : String) (args : Array String) (stage : String) => do
    let started ← IO.monoNanosNow
    let dest := dir / stage
    let r ← native c dir lib entry args (entry != original) dest
    let time ← ms started
    stages.modify (·.setObjVal! stage time)
    if c.compareNative then
      let mut unchanged := false
      let mut row := (profileFields r.stderr).setObjVal! "stage" (toJson stage)
        |>.setObjVal! "entry" (toJson entry) |>.setObjVal! "exitCode" (toJson r.exitCode.toNat)
        |>.setObjVal! "buildMs" time
      if r.exitCode == 0 then
        let bytes ← readText ⟨entry,dest⟩
        if entry == original then baseline.set (some bytes)
        let some ref ← baseline.get | throw (IO.userError "missing native comparison baseline")
        unchanged := bytes == ref
        row := row.setObjVal! "textBytes" (toJson bytes.size)
          |>.setObjVal! "sameText" (toJson unchanged)
      let record := row
      data.modify fun d => d.setObjVal! "nativeBuilds" (.arr ((array d "nativeBuilds").push record))
      if unchanged && c.requireChange && c.tune.isEmpty && entry != original then
        throw (IO.userError "replacement did not change the original .text section")
    if r.exitCode != 0 then
      if c.brief then IO.eprintln ((r.stdout ++ r.stderr).takeEnd 1000).toString
      return (none,r.exitCode)
    return (some ({entry,path := dest} : Image),r.exitCode)
  let base := fun (_ : Unit) => do
    let (some img,_) ← build original record.originalInputs "original"
      | throw (IO.userError "original entry failed native compilation")
    pure img
  unless changed do return some (← base ())
  if c.tune.isEmpty then
    let control ← if c.compareNative then some <$> base () else pure none
    let (img,code) ← build chosen record.inputs "native"
    if img.isSome then return img
    if c.requireChange then
      data.modify (·.setObjVal! "nativeError" (toJson code.toNat))
      throw (IO.userError "native compilation declined the selected entry")
    data.modify (·.setObjVal! "nativeFallback" (toJson code.toNat))
    if control.isSome then return control
    return some (← base ())
  let mut images := #[← base ()]
  let mut declined := Json.mkObj []
  let opts := #[(record.plan.selected,record.inputs)] ++
    record.alternatives.filterMap (·.linked.toOption)
  for h : i in [:opts.size] do
    let entry := opts[i].1.toString
    let (img,code) ← build entry opts[i].2 s!"native{i}"
    if let some r := img then images := images.push r
    else declined := declined.setObjVal! entry (toJson code.toNat)
  let tuning := Json.mkObj [("inputs",toJson c.tune),("declined",declined),
    ("objective",if c.split then "worstRelative" else "total")]
  data.modify (·.setObjVal! "tuning" tuning)
  let (result,rows,proposal) ← compete images c
  let initial := tuning.setObjVal! "results" (.arr rows)
  data.modify (·.setObjVal! "tuning" initial)
  if let some s := proposal then
    let l := images[s.left]!.entry
    let r := images[s.right]!.entry
    let route := Json.mkObj [("below",toJson s.below),("left",toJson l),("right",toJson r)]
    let extra ← try
      let (entry,files) ← prepared.dispatch l.toName r.toName s.below
      let (some image,_) ← build entry.toString files "split"
        | throw (IO.userError "native compilation declined the dispatcher")
      pure (Except.ok image)
    catch ex => pure (Except.error ex.toString)
    match extra with
    | .error why =>
      let diag := route.setObjVal! "refused" (toJson (why.take 240).toString)
      data.modify (·.setObjVal! "tuning" (initial.setObjVal! "dispatch" diag))
    | .ok image =>
      -- A hypothetical crossover never authorizes installing an image.
      -- Remeasure the entire panel, including both arms and the fallback.
      let (winner,actual,_) ← compete (images.push image) c
      let diag := route.setObjVal! "entry" (toJson image.entry)
      let final := tuning.setObjVal! "dispatch" diag |>.setObjVal! "screen" (.arr rows)
        |>.setObjVal! "results" (.arr actual)
      data.modify (·.setObjVal! "tuning" final)
      return some winner
  return some result

/-- Parallel builds can start on the same clock tick. Only clean up a
    directory whose exclusive creation succeeded for this invocation. -/
private def workspace (parent : FilePath) (stamp : Nat) : IO FilePath := do
  for suffix in [:64] do
    let p := parent / s!".sinter-plan-{stamp}-{suffix}"
    try
      IO.FS.createDir p
      return p
    catch e =>
      unless ← p.pathExists do throw e
  throw (IO.userError "could not allocate a private staging directory")

private def execute (c : Config) (started : Nat) (source : Option Json)
    (prepare : Option FilePath → Nat → IO ObservationBuild.Prepared) : IO Unit := do
  let report ← c.report.mapM absolute
  let dest ← c.out.mapM absolute
  if dest == report then throw (IO.userError "choose different report and executable paths")
  let target := dest.getD (report.getD ".")
  let parent := target.parent.getD "."
  let dir ← if c.planOnly then pure parent else workspace parent started
  try
    let olean := if c.planOnly then none else some (dir / "SinterPlan.olean")
    let prepared ← prepare olean (if c.tune.isEmpty then 0 else c.alternatives)
    let stages ← IO.mkRef (Json.mkObj [("elaborate",← ms started)])
    -- Only the full report exposes the two import lists. Emission uses
    -- the typed manifest, so a brief run never needs thousands of JSON
    -- path values. Keep the original manifest for every compiler call.
    let r := if report.isSome then toJson prepared.manifest else
      toJson {prepared.manifest with inputs := #[], originalInputs := #[]}
    let r := source.map (r.setObjVal! "source" ·) |>.getD r
    let search := Json.mkObj [("attempts",toJson c.limit.attempts),("wakeups",toJson c.limit.wakeups),
      ("blockWidth",toJson c.limit.blockWidth),("explore",toJson c.limit.explore),
      ("skip",toJson c.limit.skip),("prefer",toJson c.limit.prefer)]
    let data ← IO.mkRef (r.setObjVal! "search" search |>.setObjVal! "allowPartial" (toJson c.allowPartial)
      |>.setObjVal! "allowFfi" (toJson c.allowFfi) |>.setObjVal! "linkLibs" (toJson c.libs))
    data.modify (·.setObjVal! "nativeHost" (toJson c.backend.isSome))
    let save := fun (choice : Option Image) (brief : Bool) => do
      let result := (← data.get).setObjVal! "stagesMs" (← stages.get)
        |>.setObjVal! "compiledEntry" (toJson (choice.map (·.entry)))
        |>.setObjVal! "totalMs" (← ms started)
      let mut result := result
      if c.compareNative then
        let rows := array result "nativeBuilds"
        if let (some original,some image) := (rows[0]?,choice) then
          if let some actual := rows.find? (fun r => string r "entry" == image.entry) then
            result := result.setObjVal! "comparison" (Json.mkObj
              [("originalBytes",get original "textBytes"),("selectedBytes",get actual "textBytes"),
               ("sameText",get actual "sameText")])
      publish result report brief
    let selected ← try emit c dir prepared data stages catch ex =>
      data.modify (·.setObjVal! "error" (toJson ex.toString))
      if report.isSome then save none false
      throw ex
    if let some image := selected then IO.FS.rename image.path target
    save selected c.brief
  finally
    unless c.planOnly do IO.FS.removeDirAll dir

def run (c : Config) : IO Unit := do
  execute c (← IO.monoNanosNow) none fun file n =>
    ObservationBuild.prepare c.app c.entry c.laws file c.limit n (writeOnMiss := false)

def runLoaded : Host := fun env c started =>
  execute c started none fun file n =>
    ObservationBuild.prepareIn env c.app c.entry file c.limit n (writeOnMiss := false)

def runSource : SourceHost := fun env c started trace =>
  execute c started (some trace) fun file n =>
    ObservationBuild.prepareIn env c.app c.entry file c.limit n (writeOnMiss := false)

end Sinter.Elab.ObservationDriver
