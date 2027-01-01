-- SPDX-License-Identifier: AGPL-3.0-only
import Init.System.IO

/-! Independent arithmetic oracles for the native observation gates.
    The shell builds images in a fresh directory, then passes its path
    and a suite name here. Each process has its own deadline. -/
set_option autoImplicit false
open System

private structure Gate where
  root : FilePath
  seconds : Nat := 20
  exactOutput : Bool := false

private def Gate.check (g : Gate) (name : String) (n expected : Nat)
    (args : Array String := #[]) : IO Unit := do
  let argv := #[s!"{g.seconds}s", (g.root / name).toString] ++ args ++ #[toString n]
  -- Keep the image in the calling process group for resource monitors.
  let out ← IO.Process.binOutput {cmd := "timeout", args := #["--foreground","--signal=KILL"] ++ argv}
  if !out.stderr.isEmpty then (← IO.getStderr).write out.stderr
  unless out.exitCode == 0 do
    throw <| IO.userError s!"{argv} exited {out.exitCode}"
  if g.exactOutput then
    unless out.stdout == s!"{expected}\n".toUTF8 do
      throw <| IO.userError s!"{argv} produced bytes {out.stdout.data}, expected {expected} with newline"
  else
    let result := (String.fromUTF8? out.stdout).bind (·.trimAscii.toString.toNat?)
    unless result == some expected do
      throw <| IO.userError s!"{argv} produced bytes {out.stdout.data}, expected {expected}"

private def Gate.different (g : Gate) (a b : String) : IO Unit := do
  if (← IO.FS.readBinFile (g.root / a)) == (← IO.FS.readBinFile (g.root / b)) then
    throw <| IO.userError s!"{a} and {b} produced identical executables"

private def blocks (g : Gate) : IO Unit := do
  for n in [0,1,2,3,12,31,63,64,65,126,127,128,129,1999,2003,5000,31991,100000] do
    let mut a := (n*71+1999)%2003
    let mut b := 2^80+19
    for j in [:n] do
      let i := n-1-j
      a := (a + (if (a+i*2)%3 == 0 then 4 else 1) + 2) % 2003
      b := (b + (if b%3 == 0 then 4 else 1)) % 2003
    for name in ["launch","quick","bySeven"] do g.check name n a
    for name in ["high","wide"] do g.check name n b
  IO.println "PASS block decisions, strict images, wraparound and large seeds"

private def iterators (g : Gate) : IO Unit := do
  for n in [0,1,2,3,17,101,5000,1000000,18000000] do
    for name in ["bench","IteratorSigma.standardBench","IteratorSigma.accelerated","IterTest.projected"] do
      -- Only the direct standard fold exhausts the baseline stack at 18M.
      if n > 1000000 && name == "IteratorSigma.standardBench" then continue
      g.check name n (n*(n-1)/2)
  for n in [0,1,2,3,17,101,5000,100003] do
    let mut a := 29
    for i in [1:n:3] do a := (7*a+i)%100003
    g.check "IterTest.filtered" n a
  for n in [0,1,17,1024,300000] do g.check "IterTest.generated" n n
  for n in [0,13,14,15,20,30] do
    let mut a := 13
    for i in [14:n] do a := 7*a+2*i
    g.check "IterTest.ranged" n a
  IO.println "PASS checked finite folds, conditional Sigma proof and native iteration"

private def spines (g : Gate) : IO Unit := do
  for n in [0,1,2,3,4,9,10,12,23,32,64,113,176,177,178,179,1001,2749,17455,500000] do
    let cases := [("codes", n), ("first", if n > 177 then 177 else 5),
      ("nested", (n/5)*10+(n%5)*(n%5-1)/2), ("tally", (n+2)/3)]
    for (name, expected) in cases do
      g.check "stock" n expected #[name]
      g.check name n expected
      g.check (name ++ "Fast") n expected
  IO.println "PASS list spine discovery, strict images and stock Lean on four clients"

private def Gate.pair (g : Gate) (name : String) (n expected : Nat) : IO Unit := do
  g.check name n expected
  g.check (name ++ ".orig") n expected

private def observations (g : Gate) : IO Unit := do
  for n in [0,1,2,13,113,278,1024,2039,10000] do
    let mut expected := 0
    for i in [:n] do expected := expected + (256+i%17)*(i%11+i%13+19+7)
    g.check "benchmark" n expected
    g.check "control" n expected
    g.check "firstEntry" n (n+13)
    g.check "countEntry" n n
  g.different "finite" "original"
  for n in List.range 70 ++ [999999999,1000000000,1000000001] do
    let expected := (if [2,3,4,6,10,1000000000].contains n then 0 else 1) +
      (if n == 1 then 2 else 0)
    g.check "finite" n expected
    g.check "original" n expected
  for name in ["recurrenceEntry","pairedEntry","guardedEntry","branchEntry","arrayEntry","affineEntry"] do
    g.different name (name ++ ".orig")
  for n in [0,1,2,3,5,12,100,1000] do
    g.pair "recurrenceEntry" n (11+n*(n-1)*(n-2)/6)
    let k := n/2
    let m := n-k-1
    g.pair "branchEntry" n ((k*(k-1)+m*(m-1))/2)
    g.pair "arrayEntry" n (9+(n-1)^2)
    g.pair "affineEntry" n ((n%11)*(n+10)+19)
  g.pair "guardedEntry" 500000 12
  let mut x := 7
  for _ in [:500001] do x := (3*x+1)%17
  g.check "guardedEntry" 500001 x
  for n in [:13] do
    let mut a := 0
    let mut b := 1
    for i in [1:n+1] do
      a := 10*a+i
      b := 3*b+i
    g.pair "pairedEntry" n (a+b)
  for n in [0,1,2,3,4,1023,2^40+2] do
    for name in ["chooseIndex","chooseCases"] do
      g.check name n (n%4*13+19)
  IO.println "PASS observation laws, frame, footprint selection, recurrences and native clients"

def main : List String → IO Unit
  | ["blocks", root] => blocks {root, seconds := 15}
  | ["iterators", root] => iterators {root, exactOutput := true}
  | ["spines", root] => spines {root, exactOutput := true}
  | ["observations", root] => observations {root}
  | _ => throw <| IO.userError "expected a suite (blocks, iterators, spines, observations) and image directory"
