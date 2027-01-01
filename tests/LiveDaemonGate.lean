-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.OleanGraph
import Sinter.Frontend.KernelBinary

/-! Exercise the public daemon protocol with one outstanding request. Timed
requests include both pipes and exclude reply decoding and validation. -/

open Sinter.Frontend Sinter.Frontend.OleanPlugin

private structure Client where
  input : IO.FS.Handle
  output : IO.FS.Handle

private def summary (s : String) : String :=
  if s.length ≤ 160 then s else s!"{s.take 72}…{s.takeEnd 72} ({s.length} chars)"

private def expect (line wanted : String) : IO Unit := do
  unless (if wanted.endsWith " " then line.startsWith wanted else line == wanted) do
    throw (IO.userError s!"expected '{summary wanted}', received '{summary line}'")

private def field (line key : String) : IO Nat := do
  for item in line.splitOn " " do
    if let [k,v] := item.splitOn "=" then
      if k == key then
        if let some n := v.toNat? then return n
  throw (IO.userError s!"missing numeric {key} in '{line}'")

private def withDaemon (args : Array String) (action : Client → String → IO Unit) : IO Unit := do
  let cmd := (← IO.getEnv "SINTERC").getD ".lake/build/bin/sinterc"
  let (input,child) ← (← IO.Process.spawn {
    cmd, args := #["daemon"] ++ args, stdin := .piped, stdout := .piped }).takeStdin
  try
    let ready := (← child.stdout.getLine).trimAscii.toString
    expect ready "READY "
    IO.println ready
    action ⟨input,child.stdout⟩ ready
  finally
    -- Dropping the detached stdin sends EOF, including on a failed assertion.
    for _ in [:1000] do
      if (← child.tryWait).isSome then break
      IO.sleep 10
    unless (← child.tryWait).isSome do
      child.kill
      discard child.wait
      throw (IO.userError "daemon exit timed out")
    let code ← child.wait
    unless code == 0 do throw (IO.userError s!"daemon exited with status {code}")

private def Client.query (c : Client) (text : String) (wanted := "OK ")
    (frame := ByteArray.empty) : IO (String × Nat) := do
  let data := (text ++ "\n").toUTF8 ++ frame
  let start ← IO.monoNanosNow
  c.input.write data
  c.input.flush
  let reply ← c.output.getLine
  let elapsed := (← IO.monoNanosNow) - start
  let line := reply.trimAscii.toString
  try expect line wanted
  catch err => throw (IO.userError s!"{summary text} → {err}")
  return (line,elapsed)

private def Client.check (c : Client) (text wanted : String) (frame := ByteArray.empty) : IO Unit :=
  discard (c.query text wanted frame)

private def Client.inspect (c : Client) (name key : String) : IO Nat := do
  field (← c.query s!"INSPECT {name}").1 key

private def report (label : String) (samples : Array Nat) : IO Unit := do
  let sorted := samples.qsort (· < ·)
  let percentile := fun (p : Nat) =>
    let ns := sorted[(samples.size*p+99)/100-1]!
    s!"{ns/1000}.{(toString (1000+ns%1000)).drop 1}"
  IO.println s!"{label} n={samples.size} p50={percentile 50} p99={percentile 99} max={percentile 100} us"

private def largeNats (c : Client) : IO Unit := do
  -- The wire format switches to hex at 200 little-endian UInt64 limbs.
  let decimal := 2^(64*199)-1
  c.check s!"PATCH_DECL wide nat={decimal} RUN wide 7" s!"OK dirty=1 result={decimal}"
  let big := 0xab * 2^(64*199) + 0xcdef
  let hex := "0xab" ++ String.ofList (List.replicate (16*199-4) '0') ++ "cdef"
  c.check s!"PATCH_DECL wide nat={big} RUN wide 7" s!"OK dirty=1 result={hex}"
  let extent ← c.inspect "wide" "bytes"
  let offset ← c.inspect "wide" "offset"
  c.check "CHECK" "OK equivalent"
  c.check "PATCH_DECL wide nat=9 RUN wide 7" "OK dirty=1 result=9"
  unless (← c.inspect "wide" "bytes") < extent && (← c.inspect "wide" "offset") == offset do
    throw (IO.userError "slot did not shrink in place")
  c.check "RUN wide 9223372036854775807" "OK result=9"
  c.check "RUN viaFlag 0" "OK result=9"
  c.check "CHECK" "OK equivalent"

private def stress (c : Client) : IO Unit := do
  let mut ping := #[]
  let mut inspect := #[]
  for _ in [:1000] do
    ping := ping.push (← c.query "PING" "OK PONG").2
    inspect := inspect.push (← c.query "INSPECT root").2
  let mut masks := #[]
  for i in [1:501] do masks := masks.push (← c.inspect s!"leaf{i}" "mask")
  let root := (← c.query "INSPECT root").1
  let mut patch := #[]
  let mut rule := #[]
  for i in [1:501] do
    let mask := masks[i-1]!
    patch := patch.push (← c.query s!"PATCH_DECL leaf0 add={i} RUN root 7"
      s!"OK dirty=1 result={2*(i+7)}").2
    rule := rule.push (← c.query s!"ADD_RULE {mask} RUN leaf{i} 7" s!"OK dirty=1 result={21+i}").2
  c.check "INSPECT root" root
  c.check "RUN root 7" "OK result=1014"
  c.check "CHECK" "OK equivalent"
  c.check "ADD_RULE 0 RUN root 7" "OK dirty=513 result=1014"
  c.check "CHECK" "OK equivalent"
  report "PING" ping
  report "INSPECT" inspect
  report "PATCH_DECL" patch
  report "ADD_RULE" rule
  report "combined" (patch ++ rule)

def main (args : List String) : IO Unit := do
  let [dir,preludeFile] := args | throw (IO.userError "expected fixture directory and Prelude.olean")
  let .ok data := decodeOleanModuleData (← IO.FS.readBinFile s!"{dir}/Edit.olean")
    | throw (IO.userError "bad edit")
  let frame := encodeKEnvBin data.kenv
  IO.FS.writeBinFile s!"{dir}/Edit.kv" frame
  withDaemon #[preludeFile,s!"{dir}/Flag.olean","--entry","flag","--entry","viaFlag",
      "--entry","wide","--entry","zeroArgs","--entry","fiveArgs"] fun c _ => do
    c.check "RUN viaFlag 0" "OK result=7"
    c.check s!"PATCH_DECL flag {dir}/Change.olean RUN viaFlag 0" "OK dirty=1 result=9"
    c.check "RUN flag 1" "ERR "
    c.check "RUN zeroArgs" "OK result=123"
    c.check "RUN fiveArgs 1 2 3 4 5" "OK result=55"
    c.check "RUN fiveArgs 1 2 3 4" "ERR "
    c.check "PATCH_DECL fiveArgs mul=7 RUN fiveArgs 1 2 3 4 5" "OK dirty=1 result=35"
    c.check "RUN fiveArgs 1 2 3 4 6" "OK result=42"
    c.check "CHECK" "OK equivalent"
    largeNats c
    c.input.putStrLn "QUIT"
    c.input.flush
  withDaemon #[preludeFile,s!"{dir}/Base.olean"] fun c ready => do
    unless (← field ready "exports") ≥ 513 do throw (IO.userError "missing exports")
    c.check "RUN root 7" "OK result=42"
    c.check s!"PATCH_DECL leaf0 {dir}/Edit.olean RUN root 7" "OK dirty=1 result=70"
    c.check s!"PATCH_DECL leaf0 nat={2^123} RUN leaf0 7" s!"OK dirty=1 result={2^123}"
    c.check "PATCH_DECL leaf0 nat=9 RUN root 7" "OK dirty=1 result=18"
    c.check s!"PATCH_DECL leaf0 @{frame.size} RUN root 7" "OK dirty=1 result=70" frame
    c.check "PATCH_DECL leaf0 @3" "ERR " "bad".toUTF8
    c.check "PATCH_DECL leaf0 @67108865" "ERR "
    c.check "PATCH_DECL leaf0 @x" "ERR "
    c.check "PATCH_DECL leaf0 nat=-1" "ERR "
    c.check "INSPECT bogus" "ERR "
    c.check s!"PATCH_DECL leaf0 {dir}/Bad.olean" "ERR "
    c.check "PATCH_DECL leaf0 nat=13 RUN root -1" "ERR "
    c.check "PATCH_DECL bogus nat=0" "ERR "
    c.check "RUN root 9223372036854775808" "ERR "
    c.check "ADD_RULE 18446744073709551616" "ERR "
    c.check "RUN root 7" "OK result=70"
    c.check "ADD_RULE 18446744073709551615" "OK dirty=0 "
    c.check "CHECK" "OK equivalent"
    stress c
    -- Resolve the current leaf, ignoring the homonymous sibling in Caller.
    c.check s!"PATCH_DECL root {dir}/Caller.olean RUN root 7" "OK dirty=1 result=510"
    c.check "PATCH_DECL leaf0 add=9 RUN root 7" "OK dirty=1 result=19"
    c.check "CHECK" "OK equivalent"
  IO.println "PASS live edits, mapped bytes, clean caller, ABI rejection and cold replay"
