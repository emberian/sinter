/- SPDX-License-Identifier: AGPL-3.0-only -/
import Std.Data.HashMap.Basic

/-! A persistent routing table for immutable Lean library inputs. The bucket
directory and its ten-byte records stay packed even on a cache hit. Only the
ordinary decoder can turn a routed name into a declaration. -/
set_option autoImplicit false
namespace Sinter.Frontend.OleanPlugin

structure CatalogOptions where
  path : Option String := none
  enabled : Option Bool := none
  libList : Option String := none
  profile : Bool := false
  fastPanic : Bool := false
  compileRules : Bool := true
  workers : Nat := 1

namespace OleanCatalog

abbrev Routes := Std.HashMap UInt64 (List Nat)

structure Index where
  paths : Array String
  indexed : Nat
  flags : ByteArray
  table : ByteArray
  buckets : Nat

private def put16 (b : ByteArray) (x : UInt16) :=
  (b.push x.toUInt8).push (x >>> 8).toUInt8

private def put32 (b : ByteArray) (x : UInt32) :=
  put16 (put16 b x.toUInt16) (x >>> 16).toUInt16

private def put64 (b : ByteArray) (x : UInt64) :=
  put32 (put32 b x.toUInt32) (x >>> 32).toUInt32

@[inline] private def get32 (b : ByteArray) (i : Nat) : UInt32 :=
  b[i]!.toUInt32 ||| (b[i+1]!.toUInt32 <<< 8) |||
    (b[i+2]!.toUInt32 <<< 16) ||| (b[i+3]!.toUInt32 <<< 24)

@[inline] private def get64 (b : ByteArray) (i : Nat) : UInt64 :=
  (get32 b i).toUInt64 ||| ((get32 b (i+4)).toUInt64 <<< 32)

def Index.lookup (idx : Index) (key : UInt64) : List Nat := Id.run do
  let pos := 4 * (key % idx.buckets.toUInt64).toNat
  let b := idx.table
  let first := (get32 b pos).toNat
  let last := (get32 b (pos+4)).toNat
  let mut hits := []
  for i in [first:last:10] do
    if get64 b i == key then
      hits := (b[i+8]!.toNat + 256 * b[i+9]!.toNat) :: hits
  return hits

def pack (paths : Array String) (indexed : Nat) (flags : ByteArray) (routes : Routes) : Index := Id.run do
  let n := routes.size / 3 + 1
  let mut buckets := Array.replicate n []
  for (key, ids) in routes do
    let k := (key % n.toUInt64).toNat
    buckets := buckets.modify k fun xs => (key,ids) :: xs
  let base := 4 * (n+1)
  let mut dir := ByteArray.emptyWithCapacity base
  let mut rows := ByteArray.emptyWithCapacity (10 * routes.size)
  for bucket in buckets do
    dir := put32 dir (base + rows.size).toUInt32
    for (key,ids) in bucket do
      for id in ids.reverse do
        rows := put16 (put64 rows key) id.toUInt16
  return ⟨paths, indexed, flags, put32 dir (base + rows.size).toUInt32 ++ rows, n⟩

def stamp (path : String) : IO String := do
  let m ← System.FilePath.metadata path
  return s!"{m.byteSize}:{m.modified.sec}:{m.modified.nsec}"

def manifest (paths : Array String) : IO ByteArray := do
  let mut b := "SINTCAT1".toUTF8
  for path in paths do
    b := b ++ path.toUTF8 ++ (s!"\x00{← stamp path}\n").toUTF8
  return b

def encode (header : ByteArray) (idx : Index) : ByteArray :=
  let b := put64 (put64 header idx.indexed.toUInt64) idx.buckets.toUInt64 ++ idx.flags ++ idx.table
  put64 b (hash b)

def decode (paths : Array String) (header b : ByteArray) : Option Index := do
  let start := header.size + 16 + paths.size
  guard (b.size ≥ start + 16 && b.extract 0 header.size == header)
  guard (hash (b.extract 0 (b.size-8)) == get64 b (b.size-8))
  let indexed := (get64 b header.size).toNat
  let n := (get64 b (header.size+8)).toNat
  let table := b.extract start (b.size-8)
  guard (n > 0 && 4 * (n+1) ≤ table.size)
  let mut prev := 4 * (n+1)
  for i in [:n+1] do
    let next := (get32 table (4*i)).toNat
    guard (prev ≤ next && next ≤ table.size && (next-prev) % 10 == 0)
    prev := next
  guard (prev == table.size)
  return ⟨paths, indexed, b.extract (header.size+16) start, table, n⟩

def cachePath (opts : CatalogOptions) (header : ByteArray) : IO String := do
  if let some path := opts.path then return path
  let dir := if ← System.FilePath.pathExists ".lake" then ".lake" else "/tmp"
  return s!"{dir}/sinter-catalog-{hash header}.bin"

def publish (path : String) (b : ByteArray) : IO Unit := do
  let tmp := s!"{path}.{← IO.Process.getPID}.{← IO.monoNanosNow}.tmp"
  try
    IO.FS.writeBinFile tmp b
    IO.FS.rename tmp path
  catch err =>
    try IO.FS.removeFile tmp catch _ => pure ()
    throw err

end OleanCatalog
end Sinter.Frontend.OleanPlugin
