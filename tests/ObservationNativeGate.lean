/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Data.Json

/-! Native observation gate oracles. Keep the report checks independent of
    the optimizer's own decoder, ranking function and source rewrites. -/
set_option autoImplicit false
open Lean System

private def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def report (dir : FilePath) (name : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile (dir / (name ++ ".json"))))

private def field (obj : Json) (key : String) : IO Json :=
  IO.ofExcept (obj.getObjVal? key)

private def array (obj : Json) (key : String) : IO (Array Json) := do
  IO.ofExcept (← field obj key).getArr?

private def string (obj : Json) (key : String) : IO String := do
  IO.ofExcept (← field obj key).getStr?

private def populated (obj : Json) (key : String) :=
  match obj.getObjValD key with
  | .str s => !s.isEmpty
  | .arr a => !a.isEmpty
  | _ => false

private def run (dir : FilePath) (name : String) (n : Nat) (seconds := 15)
    (memory := false) : IO ByteArray := do
  let mut args := #["--signal=KILL",toString seconds]
  if memory then
    args := args ++ #["/usr/bin/time","-f","%M","-o",(dir / "rss").toString]
  let result ← IO.Process.binOutput {
    cmd := "timeout"
    args := args ++ #[(dir / name).toString,toString n] }
  if !result.stderr.isEmpty then (← IO.getStderr).write result.stderr
  check (result.exitCode == 0) s!"{name} at {n} exited with status {result.exitCode}"
  return result.stdout

private def expect (got : ByteArray) (name : String) (n want : Nat) : IO Unit :=
  check (got == s!"{want}\n".toUTF8)
    s!"{name} at {n} expected {want}, received {String.fromUTF8Lossy got}"

private def autoGate (dir : FilePath) : IO Unit := do
  let r ← report dir "auto"
  let plan ← field r "plan"
  let cuts ← array plan "cuts"
  let query ← report dir "query"
  check ((← field query "compiledEntry") == .null &&
    (← array (← field query "plan") "cuts") == cuts) "plan-only cuts or entry changed"
  check ((← string plan "entry") == "nested" && populated plan "link" && !cuts.isEmpty)
    "nested entry lacks checked cuts and link"
  let chosen ← string plan "selected"
  check ((← string r "compiledEntry") == chosen && chosen != "nested") "wrong compiled entry"
  check ((← array plan "trials").any fun t =>
    populated t "candidate" && t.getObjValD "score" != .null) "no scored candidate"
  let control ← report dir "control"
  let original ← field control "plan"
  check ((← string control "compiledEntry") == "nested" &&
    (← field original "truncated") == .bool true && (← array original "cuts").isEmpty)
    "zero budget should truncate with no cuts"
  check ((← IO.FS.readBinFile (dir / "auto")) != (← IO.FS.readBinFile (dir / "control")))
    "identical control and optimized images"
  for n in [0,1,17,1204,19561] do
    let want := n / 5 * 10 + n % 5 * (n % 5 - 1) / 2
    for name in ["control","auto"] do
      expect (← run dir name n) name n want
  IO.println "PASS automatic discovery, relink, native selection, miss and preserved output on refusal"

private def wakeGate (dir : FilePath) : IO Unit := do
  let once ← report dir "once"
  let retry ← report dir "retry"
  let before ← field once "plan"
  check ((← string once "compiledEntry") == "seeded" && (← array before "cuts").isEmpty)
    "first pass should preserve seeded"
  check ((← string retry "compiledEntry") == "sinterOptimized") "missing optimized retry"
  check ((← array before "trials").any fun t =>
    populated t "needs" && t.getObjValD "source" == .str "twoPushes") "missing pending law"
  check ((← array (← field retry "plan") "trials").any fun t =>
    populated t "candidate" && t.getObjValD "suppliedBy" == .str "twoPushes") "missing supplied law"
  for n in [0,1,2,19,113,10000,100000] do
    for name in ["once","retry"] do
      expect (← run dir name n 12) name n (16 + (n+7)*(n+6)*(n+5)/6)
  for name in ["once","retry"] do
    discard <| IO.Process.run {
      cmd := "objcopy"
      args := #["-O","binary","-j",".text",(dir / name).toString,(dir / (name ++ ".text")).toString] }
  check ((← IO.FS.readBinFile (dir / "once.text")) != (← IO.FS.readBinFile (dir / "retry.text")))
    "retry did not change .text"
  IO.println "PASS discharged conditional law in caller and changed native code"

private def sameSet (a b : Array String) : Bool :=
  a.all b.contains && b.all a.contains

-- Keep decimal JSON exact, including half-microsecond medians. Recompute
-- the midpoint from raw samples independently of the compiler's ranking.
private def ticks (j : Json) (scale : Nat) : IO Nat := do
  let n ← IO.ofExcept j.getNum?
  let units := scale * n.mantissa.natAbs
  let divisor := 10 ^ n.exponent
  check (n.mantissa >= 0 && units % divisor == 0) s!"invalid CPU sample {n}"
  return units / divisor

private def twiceMedian (row : Json) (entry : String) : IO Nat := do
  let samples ← (← array row "cpuMs").mapM fun j => ticks j 1000
  check (samples.size == 6) s!"expected six CPU samples for {entry}"
  let sorted := samples.qsort (· < ·)
  let pair := sorted[2]! + sorted[3]!
  check ((← ticks (← field row "medianMs") 2000) == pair) s!"inconsistent median for {entry}"
  return pair

private def steerGate (dir : FilePath) : IO Unit := do
  let r ← report dir "record"
  let plan ← field r "plan"
  let tuning ← field r "tuning"
  check (populated plan "loop" && !(← array plan "beforeLoop").isEmpty) "missing loop or prior cuts"
  check ((← field (← field r "search") "explore") == .bool true &&
    (← array tuning "inputs") == #[toJson (180000 : Nat)]) "wrong exploration or tuning request"
  let alts ← array r "alternatives"
  let strategies ← alts.mapM fun a => string a "strategy"
  check (sameSet strategies #["factor","_recurrence","_guard","_flat"])
    s!"unexpected strategies {strategies}"
  let mut entries := #[← string plan "entry",← string plan "selected"]
  for a in alts do
    let entry ← string a "entry"
    check ((← string a "link") == entry ++ "_link") s!"missing link for {entry}"
    entries := entries.push entry
  let results ← array tuning "results"
  let actual ← results.mapM fun row => string row "entry"
  check (actual.size == entries.size && sameSet actual entries) s!"unexpected measured entries {actual}"
  let mut distinct := 0
  let mut best : Option (Nat × String) := none
  for row in results do
    let entry ← string row "entry"
    let size ← IO.ofExcept (← field row "textBytes").getNat?
    let score ← twiceMedian row entry
    check (size > 0) s!"missing code for {entry}"
    if (← field row "sameTextAs") == .null then
      distinct := distinct + 1
      if best.all (fun first => decide (score < first.1)) then best := some (score,entry)
  check (distinct >= 4) s!"only {distinct} distinct native images"
  let chosen ← string r "compiledEntry"
  check (best.map Prod.snd == some chosen) s!"{chosen} should be the first distinct image with minimum median"
  let brief ← report dir "brief"
  check ((← string brief "compiled") == chosen && (← array brief "images").size == results.size &&
    (← IO.FS.readBinFile (dir / "brief.json")).size < 1500) "incorrect or oversized brief"
  let forced ← field (← report dir "forced") "plan"
  check ((← field forced "loop") == .null && populated forced "link") "unexpected forced loop or link"
  let cut ← IO.ofExcept (do
    let first ← (← forced.getObjVal? "cuts").getArrVal? 0
    (← first.getArrVal? 1).getArrVal? 0)
  check ((← array forced "trials").any fun t =>
    t.getObjValD "strategy" == .str "_recurrence" && t.getObjValD "candidate" == cut)
    "forced selection did not use recurrence"
  for n in [0,1,2,3,5,17,31,64,101,4097,180000,180031] do
    let stock ← run dir "stock" n
    for name in ["best","forced"] do
      check ((← run dir name n) == stock) s!"{name} differs from stock at {n}"
  IO.println "PASS native choice, checked alternatives across a loop rewrite, preference, refusal and stock comparison"

private def namedGate (dir : FilePath) : IO Unit := do
  -- GNU time reports child peak RSS in KiB. Preserve the running maximum
  -- across both modes and both workloads, including the history controls.
  let mut peak := 0
  let mut small := 0
  for kind in ["history","fast"] do
    let ns := if kind == "history" then [0,1,2,3,4,13,113,1000] else [0,1,2,31,1000,1000000]
    for n in ns do
      let mut a := if kind == "history" then 2 else 17
      let mut b := 7
      for j in [:n] do
        if kind == "history" then
          let next := (a + 3*b) % 1000003
          a := b
          b := next
        else
          a := (37*a + (n-1-j)) % 1000003
      for mode in ["strict","ordinary"] do
        let name := mode ++ "-" ++ kind
        expect (← run dir name n 20 true) name n a
        let some rss := (← IO.FS.readFile (dir / "rss")).trimAscii.toString.toNat?
          | throw (IO.userError s!"missing RSS for {name}")
        peak := max peak rss
      if kind == "fast" && n == 1000 then small := peak
  check (peak <= small + 8192) s!"immediate predecessor retained history ({small} → {peak} KiB)"
  IO.println s!"PASS relinked Nat recursion, older history and bounded resident memory ({small} → {peak} KiB)"

def main (args : List String) : IO Unit := do
  match args with
  | ["auto",dir] => autoGate dir
  | ["wake",dir] => wakeGate dir
  | ["steer",dir] => steerGate dir
  | ["named",dir] => namedGate dir
  | _ => throw (IO.userError "expected auto, wake, steer or named and an output directory")
