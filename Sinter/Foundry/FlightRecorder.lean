-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.FlightLayout
import Sinter.Ir.Slab
import Sinter.Foundry.GlassBox

/-! Read the fixed-size little-endian trailer published by a profiled
standalone executable. Output and input are inherited, including binary
data and interactive streams. Only the final frame is consumed. -/
set_option autoImplicit false
namespace Sinter.Foundry.FlightRecorder
open Runtime.Flight GlassBox.Json

structure Heap where
  liveBytes : Nat
  liveCells : Nat
  peakBytes : Nat
  peakCells : Nat
  allocatedBytes : Nat
  allocatedCells : Nat
  freedCells : Nat
  freedBytes : Nat
  deriving Repr, BEq, Inhabited

structure Summary where
  heap : Heap
  classes : List Heap
  event : Event → Nat
  cpuUs : Nat

private def word (b : ByteArray) (off : UInt32) : Nat :=
  (Ir.Slab.baReadU64LE b (off - base).toNat).toNat

private def readHeap (b : ByteArray) (i : Nat) : Heap :=
  let get := fun (field : Field) => word b (row i + field.offset)
  ⟨get .liveBytes, get .liveCells, get .peakBytes, get .peakCells,
   get .allocatedBytes, get .allocatedCells, get .freedCells, get .freedBytes⟩

private def Heap.valid (h : Heap) : Bool :=
  h.liveBytes + h.freedBytes == h.allocatedBytes &&
  h.liveCells + h.freedCells == h.allocatedCells &&
  h.liveBytes ≤ h.peakBytes && h.peakBytes ≤ h.allocatedBytes &&
  h.liveCells ≤ h.peakCells && h.peakCells ≤ h.allocatedCells

/-- Cross-check against the allocator's independent allocation count,
as well as the sum of the individual classes. Peak values are maxima
over time, so adding them would overstate simultaneous demand. -/
def decode (bytes : ByteArray) : Except String Summary := do
  unless bytes.size == frameSize && word bytes base == magic.toNat do
    throw "missing heap frame (target did not reach the final drain)"
  let h := readHeap bytes 10
  let cs := (List.range 10).map (readHeap bytes)
  let agrees := fun (f : Heap → Nat) => (cs.map f).sum == f h
  unless h.valid && cs.all Heap.valid && agrees Heap.allocatedBytes &&
      agrees Heap.allocatedCells && agrees Heap.liveBytes && agrees Heap.liveCells &&
      h.allocatedCells == word bytes Event.allocatorCount.offset do
    throw s!"inconsistent heap frame ({h.allocatedCells} allocations, {h.freedCells} frees, {word bytes Event.allocatorCount.offset} allocator calls)"
  return ⟨h, cs, fun e => word bytes e.offset,
    word bytes seconds * 1000000 + word bytes nanos / 1000⟩

private def heapFields (h : Heap) :=
  [("peakLiveBytes",toString h.peakBytes), ("peakLiveCells",toString h.peakCells),
   ("allocatedBytes",toString h.allocatedBytes), ("allocatedCells",toString h.allocatedCells),
   ("freedBytes",toString h.freedBytes), ("freedCells",toString h.freedCells),
   ("residualBytes",toString h.liveBytes), ("residualCells",toString h.liveCells)]

private def className (i : Nat) := if i == 9 then "buffers" else toString (2^(i+4) : Nat)

private def Summary.sharedMisses (s : Summary) :=
  s.event .reuseMisses - s.event .reuseMismatch - s.event .reuseImmutable

def json (s : Summary) (wallUs : Nat) (status : UInt32) : String :=
  let e := fun k => toString (s.event k)
  let classes := s.classes.zipIdx.map fun (h,i) =>
    obj (("class",quote (className i)) :: heapFields h)
  obj [("schema",quote "sinter.profile.v1"), ("exitCode",toString status),
       ("wallUs",toString wallUs), ("cpuUs",toString s.cpuUs),
       ("heap",obj (heapFields s.heap ++ [("lazyDropPeak",e .queuePeak), ("classes",arr classes)])),
       ("reuse",obj [("hits",e .reuseHits), ("misses",e .reuseMisses), ("sharedMisses",toString s.sharedMisses),
         ("immutableMisses",e .reuseImmutable), ("layoutMisses",e .reuseMismatch)]),
       ("arrayCow",obj [("inPlace",e .cowInPlace), ("clones",e .cowClones), ("wordsCopied",e .cowWords),
         ("growths",e .growths), ("growthWords",e .growthWords),
         ("immutableClones",e .immortalClones), ("immutableWords",e .immortalWords)]),
       ("papAllocations",e .pap), ("applyNCalls",e .applyN),
       ("bigNat",obj [("add",e .add), ("mul",e .mul), ("div",e .div), ("mod",e .mod)])]

private def heapLine (name : String) (h : Heap) :=
  s!"{name}  peak {h.peakBytes} B / {h.peakCells} cells, allocated {h.allocatedBytes} B / {h.allocatedCells} cells, freed {h.freedCells} cells, residual {h.liveBytes} B / {h.liveCells} cells"

def human (s : Summary) (wallUs : Nat) (status : UInt32) : String :=
  let e := s.event
  let classes := s.classes.zipIdx.filterMap fun (h,i) =>
    if h.allocatedCells == 0 then none else some (heapLine ("  " ++ className i) h)
  String.intercalate "\n" ([
    s!"Target exited {status} in {wallUs} µs wall, {s.cpuUs} µs CPU",
    heapLine "Heap" s.heap] ++ classes ++ [
    s!"Lazy drop queue peaked at {e .queuePeak} cells",
    s!"Constructor reuse  {e .reuseHits} hits, {e .reuseMisses} misses ({s.sharedMisses} shared, {e .reuseImmutable} immutable, {e .reuseMismatch} size mismatches)",
    s!"Array COW  {e .cowInPlace} in place, {e .cowClones} shared clones ({e .cowWords} words copied)",
    s!"  {e .growths} unique growths ({e .growthWords} words), {e .immortalClones} immutable copies ({e .immortalWords} words)",
    s!"Closures  {e .pap} PAP allocations, {e .applyN} applyN calls",
    s!"BigNat slow paths  add {e .add}, mul {e .mul}, div {e .div}, mod {e .mod}"])

/-- Consume stderr while the child runs. A program can write more
than a pipeful before exiting. Bound the pending suffix to one frame. -/
private def trailer (h : IO.FS.Handle) : IO ByteArray := do
  let err ← IO.getStderr
  let mut pending := ByteArray.empty
  repeat
    let chunk ← h.read 16384
    if chunk.isEmpty then break
    pending := pending ++ chunk
    if pending.size > frameSize then
      let cut := pending.size - frameSize
      err.write (pending.extract 0 cut)
      pending := pending.extract cut pending.size
  return pending

def run (exe : System.FilePath) (args : List String) (asJson : Bool) : IO UInt32 := do
  let start ← IO.monoNanosNow
  let child ← IO.Process.spawn {cmd := exe.toString, args := args.toArray, stderr := .piped}
  let bytes ← trailer child.stderr
  let status ← child.wait
  let wallUs := ((← IO.monoNanosNow) - start) / 1000
  match decode bytes with
  | .ok summary => IO.eprintln ((if asJson then json else human) summary wallUs status)
  | .error why =>
    if bytes.size != frameSize || word bytes base != magic.toNat then
      (← IO.getStderr).write bytes
    IO.eprintln s!"sinterc profile-run: {why}"
  return status

end Sinter.Foundry.FlightRecorder
