-- SPDX-License-Identifier: AGPL-3.0-only
import Sha256
import Std.Data.HashMap

def hexString (b : ByteArray) : String := Id.run do
  let hex := "0123456789abcdef".toList.toArray
  let mut out := ""
  for c in b.data do
    out := (out.push hex[c.toNat/16]!).push hex[c.toNat%16]!
  return out

structure Entry where
  id : ByteArray
  offset : Nat
  deriving Inhabited

structure Store where
  pack : ByteArray := "CAS1".toUTF8
  objects : Std.HashMap String Entry := {}
  deriving Inhabited

def intern (s : Store) (kind : String) (body : ByteArray) : ByteArray × Store :=
  let header := (kind ++ " " ++ toString body.size).toUTF8.push 0
  let obj := header ++ body
  let id := sha256 obj
  let key := hexString id
  if s.objects.contains key then (id,s)
  else
    let table := s.objects.insert key ⟨id,s.pack.size⟩
    (id,⟨put32 s.pack obj.size.toUInt32 ++ obj,table⟩)

-- Tree records are sorted by filename and carry raw child digests.
-- Traverse real directories only, without following symbolic links.
partial def packPath (path : System.FilePath) (s : Store) : IO (ByteArray × Store) := do
  let kind := (← path.symlinkMetadata).type
  if kind == .file then return intern s "blob" (← IO.FS.readBinFile path)
  if kind != .dir then throw (IO.userError "unsupported file type")
  let entries := (← path.readDir).toList.mergeSort (fun a b => a.fileName <= b.fileName)
  let mut tree := ByteArray.empty
  let mut store := s
  for entry in entries do
    let (id,next) ← packPath entry.path store
    tree := tree ++ entry.fileName.toUTF8.push 0 ++ id
    store := next
  return intern store "tree" tree

-- Cumulative fanout[byte] followed by sorted (digest,offset) pairs.
def makeIndex (s : Store) : ByteArray := Id.run do
  let mut counts := Array.replicate 256 0
  let mut records := ByteArray.empty
  for key in s.objects.keys.mergeSort do
    let entry := s.objects[key]!
    let b := entry.id[0]!.toNat
    counts := counts.set! b (counts[b]!+1)
    records := put32 (records ++ entry.id) entry.offset.toUInt32
  let mut total := 0
  let mut index := ByteArray.empty
  for count in counts do
    total := total+count
    index := put32 index total.toUInt32
  return index ++ records

def lookupOffset (idx id : ByteArray) : Option Nat := do
  let bucket := id[0]!.toNat
  guard (idx.size >= 1024)
  let mut lo := if bucket = 0 then 0 else (get32 idx (4*(bucket-1))).toNat
  let mut hi := (get32 idx (4*bucket)).toNat
  guard (1024+36*hi <= idx.size)
  while lo < hi do
    let mid := (lo+hi)/2
    let pos := 1024+36*mid
    let key := idx.extract pos (pos+32)
    if key == id then return (get32 idx (pos+32)).toNat
    if hexString key < hexString id then lo := mid+1 else hi := mid
  none

def checkObject (pack idx id : ByteArray) : Bool := Id.run do
  let some offset := lookupOffset idx id | return false
  if offset+4 > pack.size then return false
  let n := (get32 pack offset).toNat
  if offset+4+n > pack.size then return false
  let body := pack.extract (offset+4) (offset+4+n)
  return sha256 body == id

def verify (s : Store) (root : ByteArray) (stem : String) : IO Unit := do
  let pack ← IO.FS.readBinFile (stem ++ ".pack")
  let idx ← IO.FS.readBinFile (stem ++ ".idx")
  if pack.extract 0 4 != "CAS1".toUTF8 || idx.size != 1024+36*s.objects.size then
    throw (IO.userError "invalid file layout")
  unless checkObject pack idx root do throw (IO.userError "missing root")
  let keys := s.objects.keys.mergeSort.toArray
  let mut seed := 42
  for _ in [:128] do
    seed := (seed*16807) % 2147483647
    let key := keys[seed % keys.size]!
    unless checkObject pack idx s.objects[key]!.id do
      throw (IO.userError ("invalid object " ++ key))

def main (args : List String) : IO UInt32 := do
  let [dir,stem] := args
    | IO.eprintln "usage: pack directory output-stem"
      return 2
  let (root,store) ← packPath dir {}
  IO.FS.writeBinFile (stem ++ ".pack") store.pack
  IO.FS.writeBinFile (stem ++ ".idx") (makeIndex store)
  verify store root stem
  IO.println s!"{hexString root} {store.objects.size} {store.pack.size}"
  return 0
