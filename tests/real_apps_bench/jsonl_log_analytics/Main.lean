-- SPDX-License-Identifier: AGPL-3.0-only
import Std.Data.HashMap

-- Flat telemetry schema. Service identifiers and UTC timestamps do
-- not contain JSON escapes. Reject malformed and incomplete records.
structure Event where
  service : String
  minute : Nat
  latency : Nat
  status : Nat
  deriving Inhabited

def unquote (s : String) : Option String := do
  guard (s.length >= 2 && s.startsWith "\"" && s.endsWith "\"")
  let value := ((s.drop 1).dropEnd 1).toString
  guard (!value.contains '"' && !value.contains '\\')
  return value

-- Timestamps use a fixed January epoch. Minute offsets span day
-- boundaries, including services that have no sample at midnight.
def parseTime (s : String) : Option Nat := do
  let [date,clock] := s.splitOn "T" | none
  let [year,month,day] := date.splitOn "-" | none
  guard (year == "2025" && month == "01" && clock.endsWith "Z")
  let [hour,minute,second] := clock.splitOn ":" | none
  let d ← day.toNat?
  let h ← hour.toNat?
  let m ← minute.toNat?
  let sec ← (second.dropEnd 1).toString.toNat?
  guard (d >= 1 && d <= 31 && h < 24 && m < 60 && sec < 60)
  return ((d-1)*24+h)*60+m

def parseEvent (line : String) : Option Event := do
  guard (line.startsWith "{" && line.endsWith "}")
  let body := ((line.drop 1).dropEnd 1).toString
  let mut fields : Std.HashMap String String := {}
  for field in body.splitOn "," do
    let key::rest := field.splitOn ":" | none
    let name ← unquote key.trimAscii.toString
    guard (!fields.contains name)
    fields := fields.insert name (String.intercalate ":" rest).trimAscii.toString
  let service ← unquote (← fields["service"]?)
  let minute ← parseTime (← unquote (← fields["ts"]?))
  let latency ← (← fields["ms"]?).toNat?
  let status ← (← fields["status"]?).toNat?
  guard (latency < 4096 && status >= 100 && status < 600)
  return ⟨service,minute,latency,status⟩

structure Histogram where
  bins : Array Nat := Array.replicate 4096 0
  total : Nat := 0
  errors : Nat := 0
  first : Nat := 100000
  last : Nat := 0
  sum : Nat := 0
  deriving Inhabited

def Histogram.record (h : Histogram) (e : Event) : Histogram :=
  let i := e.latency
  { bins := h.bins.set! i (h.bins[i]! + 1)
    total := h.total+1
    errors := h.errors + (if e.status >= 500 then 1 else 0)
    first := min h.first e.minute
    last := max h.last e.minute
    sum := h.sum+i }

def Histogram.percentile (h : Histogram) (p : Nat) : Nat := Id.run do
  let threshold := (h.total*p + 99)/100
  let mut seen := 0
  for i in [:h.bins.size] do
    seen := seen+h.bins[i]!
    if seen >= threshold then return i
  return h.bins.size

def Histogram.row (h : Histogram) (name : String) : String :=
  let stats := [
    h.total,
    h.last - h.first + 1,
    h.errors * 10000 / h.total,
    h.sum / h.total,
    h.percentile 50,
    h.percentile 95,
    h.percentile 99 ]
  String.intercalate "," (name :: stats.map toString)

abbrev Services := Std.HashMap String Histogram

def aggregate (input : String) : IO Services := do
  let mut services : Services := {}
  let mut count := 0
  for line in input.splitOn "\n" do
    if line.isEmpty then continue
    count := count+1
    let some e := parseEvent line
      | throw (IO.userError ("invalid telemetry at record " ++ toString count))
    let h := services.getD e.service {}
    services := services.erase e.service
    services := services.insert e.service (h.record e)
  if count = 0 then throw (IO.userError "empty telemetry")
  return services

def report (services : Services) : String := Id.run do
  let mut rows := "service,requests,minutes,error_bp,mean_ms,p50,p95,p99\n"
  for name in services.keys.mergeSort do
    rows := rows ++ (services.getD name {}).row name ++ "\n"
  return rows

def checksum (s : String) : UInt64 :=
  s.toUTF8.data.foldl (fun h c => (h ^^^ c.toUInt64) * 1099511628211)
    14695981039346656037

def main (args : List String) : IO UInt32 := do
  let [src,dst] := args
    | IO.eprintln "usage: analytics input.jsonl summary.csv"
      return 2
  let services ← aggregate (← IO.FS.readFile src)
  let summary := report services
  IO.FS.writeFile dst summary
  IO.println (checksum summary)
  return 0
