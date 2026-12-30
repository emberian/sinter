/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.IncineratorOps
import Sinter.Runtime.BigNat
import Sinter.Runtime.DomainEffects
import Trjitt.ByteBounds

/-! The shared zero-C heap, bounded lazy-drop worklist and scheduler ABI.
    A positive count denotes local ownership. With count zero the side
    ownership bitmap distinguishes detached, queued or in-transit cells
    from published tracing roots. Only the scheduler may sweep. -/

set_option autoImplicit false

namespace Sinter.Runtime

open Trjitt.FastByteSlab
open Sinter.Ir

/-! ## 1. Arena IDs, Control-Block Layout & 64-Bit Header Convention -/

/-- Arena 0 contains the control page followed by aligned segments. -/
def heapViewId : UInt16 := 0

/-- `Arena 1`: Bounded Drop Worklist LIFO stack of `UInt64` object offsets at `idx * 8`. -/
def worklistViewId : UInt16 := 1

/-- Control-block offset `0`: initial sentinel 128 or end of the last committed extent. -/
def offBumpPtr : UInt32 := 0

/-- Control-block offset `8`: byte capacity limit of `Arena 0` (`heapLimit`). -/
def offHeapLimit : UInt32 := 8

/-- Control-block offset `16`: current number of queued pointers on `Arena 1` worklist. -/
def offWorkHead : UInt32 := 16

/-- Control-block offset `24`: monotonic counter of `mach_alloc_obj` allocations. -/
def offAllocCount : UInt32 := 24

/-- Control-block offset `32`: monotonic counter of `mach_reset_obj` in-place shell detachments. -/
def offReuseCount : UInt32 := 32

/-- Control-block offset `40`: cumulative worklist nodes drained by `mach_drain_drops`. -/
def offDropSteps : UInt32 := 40

/-- Initial bump sentinel and lower bound for the legacy boxed-word test.
    The collector also reserves bytes 128..255 before the first allocation. -/
def heapDataStart : UInt64 := 128

/-- Test whether a 64-bit runtime word is an aligned boxed heap pointer (`(ptr &&& 1) == 0` and `ptr ≥ 128`). -/
@[inline] def isBoxedPtr (w : UInt64) : Bool :=
  (w &&& 1) == 0 && heapDataStart ≤ w

/-- A layout is a pair of bytes, scan count first. -/
abbrev packHdr := Perceus.packObjHdr
abbrev packSplitHdr := Perceus.packSplitObjHdr
abbrev unpackHdrRc := Perceus.unpackObjRc
abbrev unpackHdrTag := Perceus.unpackObjTag
abbrev unpackHdrNumScanFields := Perceus.unpackObjNumScanFields
abbrev unpackHdrNumRawWords := Perceus.unpackObjNumRawWords
abbrev unpackHdrNFields := Perceus.unpackObjTotalFields

theorem packHdr_sample_witness :
    let h := packSplitHdr 2 77 2 3
    unpackHdrRc h == 2 && unpackHdrTag h == 77 && unpackHdrNFields h == 5 := rfl

#trjitt_verify_axioms packHdr_sample_witness

theorem unpack_packHdr (rc : UInt32) (tag : UInt16) (scan raw : UInt8) :
    let h := packSplitHdr rc tag scan raw
    unpackHdrRc h = rc ∧ unpackHdrTag h = tag ∧
    unpackHdrNumScanFields h = scan ∧ unpackHdrNumRawWords h = raw ∧
    unpackHdrNFields h = scan.toUInt16 + raw.toUInt16 :=
  Perceus.unpack_packSplitObjHdr rc tag scan raw

#trjitt_verify_axioms unpack_packHdr

/-! ## 2. Local `StateM` SSA & `WireQty.one` Linear-Token Procedure Builder -/

/-- Procedure indices inside `runtimeFuncs`. -/
abbrev procAllocIdx := Perceus.runtimeAllocIdx
abbrev procDupIdx := Perceus.runtimeDupIdx
abbrev procDropLazyIdx := Perceus.runtimeDropIdx
abbrev procResetIdx := Perceus.runtimeResetIdx
abbrev procReuseAllocIdx := Perceus.runtimeReuseAllocIdx
abbrev procFreeShellIdx := Perceus.runtimeFreeShellIdx
abbrev procDrainDropsIdx := Perceus.runtimeDrainDropsIdx
abbrev procPromoteSharedIdx := Perceus.runtimePromoteIdx
abbrev procSweepSegmentIdx := Perceus.runtimeSweepIdx
abbrev procPerformIdx := Perceus.runtimePerformIdx
abbrev procTransferIdx := Perceus.runtimeTransferIdx

/-! ## 3. Leased segment allocator

Offsets are relative to view 0. The nine class heads at 48..112 point to
non-full segments of stride 16 through 4096. Only the first segment of a
class may hold a lease. A claim reserves every available bit in one word.
A pop only changes its local remainder. The last pop unlinks a full head.

The first 1024 bytes of a segment use the Incinerator layout. The cursor
names the first slot of the leased word. Reserved tail bits stay allocated
and owned, including across sweeps. A sub-64-KiB heap has a single truncated
segment following the control block and pools small requests at stride 64.
-/

-- The legacy class table ends at byte 120. Bytes 120..255 are global,
-- even on a compact heap. Normal segments begin at 32768.
def offFreeSegPool : UInt32 := Perceus.ArrayLayout.freeHead
def offGcPhase : UInt32 := 128
def offEpoch : UInt32 := 136
def offParticipants : UInt32 := 144
def offAck : UInt32 := 152
def offGray : UInt32 := 160
def offScan : UInt32 := 168
def offScanEnd : UInt32 := 176
def offSweep : UInt32 := 184
def offFirst : UInt32 := 192
def offGcSeq : UInt32 := 200
def offSweepEnd : UInt32 := 232

def offOwned : UInt32 := 256
def offMarks : UInt32 := 512
def offSummary : UInt32 := 768
def offCursor : UInt32 := 776
def offShift : UInt32 := 784
def offPhase : UInt32 := 792
def offCapacity : UInt32 := 800
def offPayload : UInt32 := 808
def offLease : UInt32 := 816
def offNext : UInt32 := 824
def offSpan : UInt32 := 832
def offOwnerDomain : UInt32 := 840
def offXthreadFree : UInt32 := 848
def offNotifyNext : UInt32 := 856
def offNonFullSummary : UInt32 := 864
def offRemote : UInt32 := 208
def offSeenEpoch : UInt32 := 216
def offDetached : UInt32 := 224
def procLocalFreeIdx : UInt16 := 28
def procDrainRemoteIdx : UInt16 := 29
def procReturnPoolIdx : UInt16 := 30

def fullSummary : UInt64 := 0xffffffff
def procTakeSpanIdx : UInt16 := 18
def procPoolIdx : UInt16 := 19
def procSatbLogIdx : UInt16 := 20
def procBarrierIdx : UInt16 := 21
def procShadeIdx : UInt16 := 22
def procMarkIdx : UInt16 := 23
def procRootsIdx : UInt16 := 24
def procTickIdx : UInt16 := 25
def procFieldsIdx : UInt16 := 26
def procLogsIdx : UInt16 := 27

namespace AllocBuildM

-- View 1 is private. Its first word carries the domain number, then
-- the drop stack. The first segment reserves 64 cache-separated rows
-- for class heads and counters. Compact heaps use row zero only.
private def domain (z : VReg) : AllocBuildM VReg := do
  aluI .and64 (← load64 worklistViewId z) 63

private def row (id : VReg) : AllocBuildM VReg := aluI .shl64 id 8

private def localRow (z : VReg) : AllocBuildM VReg := do row (← domain z)

private def classHead (shift base : VReg) : AllocBuildM VReg := do
  alu .add64 base (← aluI .add64 (← aluI .shl64 shift 3) 16)

private def segmentOf (ptr : VReg) : AllocBuildM VReg := do
  let base ← alu .and64 ptr (← constI64 IncineratorGc.segBaseMask)
  sel base base (← constI64 256)

private def wordAddr (seg slot : VReg) : AllocBuildM VReg := do
  alu .add64 seg (← aluI .shl64 (← aluI .lshr64 slot 6) 3)

private def slotOf (seg ptr : VReg) : AllocBuildM VReg := do
  let off ← alu .add64 seg (← load64 heapViewId seg offPayload)
  alu .lshr64 (← alu .sub64 ptr off) (← load64 heapViewId seg offShift)

private def clearBits (addr mask : VReg) (disp : UInt32) : AllocBuildM Unit := do
  store64 heapViewId addr (← alu .and64 (← load64 heapViewId addr disp) mask) disp

-- The original summary remains observable at offset 768. Its low
-- 32-bit inverse lets refill select a candidate with a single CTZ.
private def setSummary (seg full : VReg) : AllocBuildM Unit := do
  store64 0 seg full offSummary
  store64 0 seg (← alu .xor64 full (← constI64 fullSummary)) offNonFullSummary

private def reopenWord (seg mask : VReg) : AllocBuildM Unit := do
  setSummary seg (← alu .and64 (← load64 0 seg offSummary) mask)

private def viewSize (id : UInt16) : AllocBuildM VReg := do
  let r ← freshReg .i64
  emit (.viewLen r id (← peekLiveTok))
  return r

private def negateBits (bits : VReg) : AllocBuildM VReg := do
  alu .xor64 bits (← constI64 IncineratorGc.allOnes)

/-- Relink a retired segment immediately behind the active lease. -/
private def relink (seg : VReg) : AllocBuildM Unit := do
  let head ← classHead (← load64 heapViewId seg offShift) (← row (← load64 0 seg offOwnerDomain))
  let first ← load64 heapViewId head
  let link ← sel first (← aluI .add64 first offNext) head
  store64 heapViewId seg (← load64 heapViewId link) offNext
  store64 heapViewId link seg

private def retired (summary remaining : VReg) : AllocBuildM VReg := do
  alu .and64 (← cmp .eq summary (← constI64 fullSummary)) (← cmp .eq remaining (← constI64 0))

end AllocBuildM

open AllocBuildM in
/-- First-fit over address-ordered free extents. Split from the low
    end so freeing an array makes every constituent segment available.
    The bump pointer only advances after a checked miss. Zero means OOM. -/
def takeSpanFunc : SinterFunc :=
  buildProc "mach_incin_take_span" 1 do
    let entry ← reserveBlock [.i64]
    let detach ← reserveBlock
    let tryLock ← reserveBlock
    let acquireLock ← reserveBlock
    let search ← reserveBlock [.i64]
    let check ← reserveBlock
    let take ← reserveBlock
    let exactFit ← reserveBlock
    let splitRun ← reserveBlock
    let miss ← reserveBlock
    let bump ← reserveBlock
    let grow ← reserveBlock
    let acquired ← reserveBlock
    let fail ← reserveBlock
    enterBlock entry
    let bytes := entry.params[0]!
    let z ← constI64 0
    let busy ← constI64 1
    let limit ← load64 0 z offHeapLimit
    let valid ← alu .and64 (← cmp .ule limit (← viewSize 0)) (← cmp .ule bytes limit)
    let invalid ← alu .or64 (← aluI .and64 bytes 32767) (← cmp .eq bytes z)
    let tmp ← aluI .add64 (← localRow z) offDetached
    endBrCond (← alu .and64 valid (← cmp .eq invalid z)) detach [] fail []
    enterBlock detach
    obs 157
    let head ← acquire 0 z offFreeSegPool
    -- Wait for concurrent pool holders (`head == 1`); skip straight to bump only when truly empty (`0`).
    endBrCond (← cmp .eq head z) bump [] tryLock []
    enterBlock tryLock
    endBrCond (← cmp .eq head busy) detach [] acquireLock []
    enterBlock acquireLock
    let won ← cas 0 z head busy offFreeSegPool
    store64 0 tmp head
    endBrCond (← cmp .eq head won) search [tmp] detach []
    enterBlock search
    obs 130
    let link := search.params[0]!
    let s ← load64 0 link
    endBrCond s check [] miss []
    enterBlock check
    let span ← load64 0 s offSpan
    endBrCond (← cmp .uge span bytes) take [] search [← aluI .add64 s offNext]
    enterBlock take
    let next ← load64 0 s offNext
    endBrCond (← cmp .eq span bytes) exactFit [] splitRun []
    enterBlock exactFit
    store64 0 link next
    let _ ← callI64 procReturnPoolIdx [tmp]
    endRet s
    enterBlock splitRun
    let rest ← alu .add64 s bytes
    store64 0 rest (← alu .sub64 span bytes) offSpan
    store64 0 rest z offShift
    store64 0 rest next offNext
    store64 0 link rest
    let _ ← callI64 procReturnPoolIdx [tmp]
    endRet s
    enterBlock miss
    let _ ← callI64 procReturnPoolIdx [tmp]
    endBr bump []
    enterBlock bump
    obs 158
    let old ← acquire 0 z offBumpPtr
    let base ← alu .and64 (← aluI .add64 old 32767) (← constI64 IncineratorGc.segBaseMask)
    let stop ← alu .add64 base bytes
    let room ← alu .and64 (← cmp .ult old stop) (← cmp .ule stop limit)
    let sane ← alu .and64 (← cmp .uge old (← constI64 heapDataStart)) (← cmp .uge base old)
    endBrCond (← alu .and64 sane room) grow [] fail []
    enterBlock grow
    let observed ← cas 0 z old stop offBumpPtr
    endBrCond (← cmp .eq observed old) acquired [] bump []
    enterBlock acquired
    let _ ← cas 0 z z (← constI64 32768) offFirst
    endRet base
    enterBlock fail
    endRet z

open AllocBuildM in
/-- Coalesce both neighbours. Free extents have shift zero. A physical
    heap walk skips the span, including obsolete interior descriptors. -/
def poolSpanFunc : SinterFunc :=
  buildProc "mach_incin_pool_span" 1 do
    let entry ← reserveBlock [.i64]
    let lockPool ← reserveBlock
    let tryLock ← reserveBlock
    let search ← reserveBlock [.i64,.i64]
    let insert ← reserveBlock
    let left ← reserveBlock
    let right ← reserveBlock [.i64]
    let merge ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    let s := entry.params[0]!
    let z ← constI64 0
    let busy ← constI64 1
    store64 0 s z offShift
    store64 0 s z offSummary
    let tmp ← aluI .add64 (← localRow z) offDetached
    endBr lockPool []
    enterBlock lockPool
    obs 159
    let head ← acquire 0 z offFreeSegPool
    endBrCond (← cmp .eq head busy) lockPool [] tryLock []
    enterBlock tryLock
    let won ← cas 0 z head busy offFreeSegPool
    store64 0 tmp head
    endBrCond (← cmp .eq head won) search [tmp,z] lockPool []
    enterBlock search
    obs 131
    let link := search.params[0]!
    let prev := search.params[1]!
    let next ← load64 0 link
    let before ← alu .and64 (← cmp .ne next z) (← cmp .ult next s)
    endBrCond before search [← aluI .add64 next offNext,next] insert []
    enterBlock insert
    store64 0 s next offNext
    store64 0 link s
    -- Select s as a safe dummy when inserting at the head.
    let prevLen ← load64 0 (← sel prev prev s) offSpan
    let adjacent ← cmp .eq (← alu .add64 prev prevLen) s
    endBrCond (← alu .and64 adjacent (← cmp .ne prev z)) left [] right [s]
    enterBlock left
    store64 0 prev (← alu .add64 prevLen (← load64 0 s offSpan)) offSpan
    store64 0 prev next offNext
    endBr right [prev]
    enterBlock right
    let base := right.params[0]!
    let len ← load64 0 base offSpan
    endBrCond (← cmp .eq (← alu .add64 base len) next) merge [] done []
    enterBlock merge
    store64 0 base (← alu .add64 len (← load64 0 next offSpan)) offSpan
    store64 0 base (← load64 0 next offNext) offNext
    endBr done []
    enterBlock done
    endRet (← callI64 procReturnPoolIdx [tmp])

open AllocBuildM in
/-- Release the exclusive extent-pool lock by publishing the address-sorted
    head back to `offFreeSegPool` in $O(1)$ with release semantics. -/
def returnPoolFunc : SinterFunc :=
  buildProc "mach_incin_return_pool" 1 do
    let entry ← reserveBlock [.i64]
    enterBlock entry
    let tmp := entry.params[0]!
    let z ← constI64 0
    let first ← load64 0 tmp
    store64 0 tmp z
    publishWord 0 z first offFreeSegPool
    endRet z

open AllocBuildM in
/-- Allocate one header plus both field prefixes. Invalid counts trap before any
    write. On exhaustion, take at most one 64-node slice of deferred
    work and retry the requested class before reporting OOM. The first six classes coincide
    with IncineratorRuntime, the final three cover all split layouts. -/
def allocObjFunc : SinterFunc :=
  buildProc "mach_alloc_obj" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let route ← reserveBlock
    let collect ← reserveBlock
    let grow ← reserveBlock
    let compact ← reserveBlock
    let normalHeap ← reserveBlock
    let format ← reserveBlock [.i64,.i64]
    let pressure ← reserveBlock
    let init ← reserveBlock [.i64]
    let publish ← reserveBlock
    let compactPublish ← reserveBlock
    let linkFresh ← reserveBlock
    let active ← reserveBlock [.i64]
    let refill ← reserveBlock
    let claim ← reserveBlock
    let pop ← reserveBlock [.i64,.i64]
    let unlink ← reserveBlock
    let install ← reserveBlock [.i64]
    let fail ← reserveBlock

    enterBlock entry
    let tag := entry.params[0]!
    let layout := entry.params[1]!
    let z ← constI64 0
    let one ← constI64 1
    let ones ← constI64 IncineratorGc.allOnes
    endBrCond (← cmp .ule layout (← constI64 65535)) route [] fail []

    enterBlock route
    let n ← totalFields layout
    let len ← load64 heapViewId z offHeapLimit
    let small ← cmp .ult len (← constI64 65536)
    let positive ← aluI .or64 n 1
    let normal ← alu .sub64 (← constI64 67) (← alu .clz64 positive positive)
    let six ← constI64 6
    let shift ← sel (← alu .and64 small (← cmp .ult normal six)) six normal
    let owner ← domain z
    let localBase ← row owner
    let head ← classHead shift localBase
    let first ← load64 heapViewId head
    endBrCond first active [first] collect []

    enterBlock collect
    let _ ← callI64 procDrainRemoteIdx [owner]
    let found ← load64 0 head
    endBrCond found active [found] grow []

    enterBlock grow
    endBrCond small compact [] normalHeap []

    enterBlock compact
    let bump ← acquire 0 z offBumpPtr
    let stopSmall ← sel (← cmp .ult len (← constI64 32768)) len (← constI64 32768)
    let smallBase ← constI64 256
    let recycledSmall ← load64 0 z offFreeSegPool
    let availableSmall ← alu .or64 (← cmp .eq bump (← constI64 heapDataStart))
      (← cmp .eq recycledSmall smallBase)
    let valid ← alu .and64 availableSmall (← cmp .ule len (← viewSize 0))
    endBrCond valid format [smallBase,stopSmall] pressure []

    enterBlock normalHeap
    let base ← callI64 procTakeSpanIdx [← constI64 32768]
    endBrCond base format [base,← aluI .add64 base 32768] pressure []

    enterBlock format
    let fresh := format.params[0]!
    let stop := format.params[1]!
    let stride ← alu .shl64 one shift
    let prefixBytes ← aluI .add64 fresh 1024
    let start ← alu .and64 (← alu .add64 prefixBytes (← aluI .sub64 stride 1))
      (← alu .sub64 z stride)
    let payload ← alu .sub64 start fresh
    let cap ← alu .lshr64 (← alu .sub64 stop start) shift
    endBrCond (← cmp .ule (← alu .add64 start stride) stop) init [z] pressure []

    enterBlock pressure
    let _ ← callI64 procDrainDropsIdx [← constI64 64]
    let recycled ← load64 heapViewId head
    endBrCond recycled active [recycled] fail []

    enterBlock init
    obs 10
    let w := init.params[0]!
    let addr ← alu .add64 fresh (← aluI .shl64 w 3)
    let lo ← aluI .shl64 w 6
    let full ← cmp .ule (← aluI .add64 lo 64) cap
    let tailMask ← sel (← cmp .uge lo cap) ones (← alu .shl64 ones cap)
    let reserved ← sel full z tailMask
    store64 heapViewId addr reserved
    store64 heapViewId addr reserved offOwned
    store64 heapViewId addr z offMarks
    let next ← aluI .add64 w 1
    endBrCond (← cmp .ult next (← constI64 32)) init [next] publish []

    enterBlock publish
    let words ← aluI .lshr64 (← aluI .add64 cap 63) 6
    setSummary fresh (← alu .and64 (← alu .shl64 ones words) (← constI64 fullSummary))
    store64 heapViewId fresh z offCursor
    store64 heapViewId fresh shift offShift
    store64 heapViewId fresh z offPhase
    store64 heapViewId fresh payload offPayload
    store64 heapViewId fresh z offLease
    store64 heapViewId fresh z offNext
    store64 0 fresh cap offCapacity
    store64 0 fresh (← alu .sub64 stop fresh) offSpan
    store64 0 fresh owner offOwnerDomain
    store64 0 fresh z offXthreadFree
    endBrCond small compactPublish [] linkFresh []
    enterBlock compactPublish
    store64 0 z stop offBumpPtr
    store64 0 z fresh offFirst
    store64 0 z z offFreeSegPool
    endBr linkFresh []
    enterBlock linkFresh
    store64 heapViewId head fresh
    endBr active [fresh]

    enterBlock active
    let seg := active.params[0]!
    let remaining ← load64 heapViewId seg offLease
    let cursor ← load64 heapViewId seg offCursor
    endBrCond remaining pop [remaining,cursor] refill []

    enterBlock refill
    let _ ← callI64 procDrainRemoteIdx [owner]
    let summary ← load64 heapViewId seg offSummary
    let available ← load64 heapViewId seg offNonFullSummary
    let word ← alu .ctz64 available available
    let wordPtr ← alu .add64 seg (← aluI .shl64 word 3)
    let free ← alu .xor64 (← load64 heapViewId wordPtr) ones
    let good ← alu .and64 (← cmp .ult summary (← constI64 fullSummary)) (← cmp .ne free z)
    endBrCond good claim [] fail []

    enterBlock claim
    store64 heapViewId wordPtr ones
    store64 heapViewId wordPtr (← alu .or64 (← load64 heapViewId wordPtr offOwned) free) offOwned
    -- Ownership pins new slots. Promotion must enqueue their edges even
    -- when the lease predates this cycle. Never blacken unscanned slots.
    let newSummary ← alu .or64 summary (← alu .shl64 one word)
    setSummary seg newSummary
    let baseSlot ← aluI .shl64 word 6
    store64 heapViewId seg baseSlot offCursor
    endBr pop [free,baseSlot]

    enterBlock pop
    let m := pop.params[0]!
    let bit ← alu .ctz64 m m
    let rest ← alu .and64 m (← aluI .sub64 m 1)
    store64 heapViewId seg rest offLease
    let slot ← alu .or64 pop.params[1]! bit
    let ptr ← alu .add64 (← alu .add64 seg (← load64 heapViewId seg offPayload))
      (← alu .shl64 slot shift)
    let done ← retired (← load64 heapViewId seg offSummary) rest
    endBrCond done unlink [] install [ptr]

    enterBlock unlink
    store64 heapViewId head (← load64 heapViewId seg offNext)
    endBr install [ptr]

    enterBlock install
    let out := install.params[0]!
    let oldCnt ← load64 heapViewId localBase offAllocCount
    store64 heapViewId localBase (← aluI .add64 oldCnt 1) offAllocCount
    let tagSh ← aluI .shl64 (← aluI .and64 tag 65535) 32
    store64 heapViewId out (← alu .or64 (← alu .or64 one tagSh) (← aluI .shl64 layout 48))
    endRet out

    enterBlock fail
    endTrap 10

namespace AllocBuildM

/-- Dup and lazy drop have the very same zero-write guard, down to
    register numbers. Only the return value differs. -/
private def countedBox (dup : Bool) : AllocBuildM (VReg × VReg × VReg) := do
  let entry ← reserveBlock [.i64]
  let inspect ← reserveBlock
  let done ← reserveBlock
  let counted ← reserveBlock
  enterBlock entry
  let val := entry.params[0]!
  let z ← constI64 0
  let odd ← aluI .and64 val 1
  let small ← cmp .ult val (← constI64 heapDataStart)
  endBrCond (← alu .or64 odd small) done [] inspect []
  enterBlock inspect
  let hdr ← load64 heapViewId val
  endBrCond (← cmp .eq hdr z true) done [] counted []
  enterBlock done
  endRet (if dup then val else z)
  enterBlock counted
  return (val,z,hdr)

private def scanBound (hdr : VReg) : AllocBuildM VReg := do
  aluI .and64 (← aluI .lshr64 hdr 48) 255

end AllocBuildM

open AllocBuildM in
/-- Overflow traps before incrementing the constructor tag. -/
def dupValFunc : SinterFunc :=
  buildProc "mach_dup_val" 1 do
    let (val,_,hdr) ← countedBox true
    let inc ← reserveBlock
    let fail ← reserveBlock
    endBrCond (← cmp .eq hdr (← constI64 0xffffffff) true) fail [] inc []
    enterBlock inc
    store64 heapViewId val (← aluI .add64 hdr 1)
    endRet val
    enterBlock fail
    endTrap 11

open AllocBuildM in
/-- Only the last local reference can enqueue. Check worklist capacity
    before touching the header, so a full view cannot wrap and lose work. -/
def dropLazyFunc : SinterFunc :=
  buildProc "mach_drop_lazy" 1 do
    let (val,z,hdr) ← countedBox false
    let dec ← reserveBlock
    let last ← reserveBlock
    let push ← reserveBlock
    let fail ← reserveBlock
    let one ← constI64 1
    endBrCond (← cmp .eq hdr one true) last [] dec []
    enterBlock dec
    store64 heapViewId val (← aluI .sub64 hdr 1)
    endRet z
    enterBlock last
    let base ← localRow z
    let head ← load64 heapViewId base offWorkHead
    let cap ← aluI .lshr64 (← viewSize worklistViewId) 3
    endBrCond (← cmp .ult (← aluI .add64 head 1) cap) push [] fail []
    enterBlock push
    store64 heapViewId val (← aluI .sub64 hdr 1)
    store64 worklistViewId (← aluI .shl64 head 3) val 8
    store64 heapViewId base (← aluI .add64 head 1) offWorkHead
    endRet one
    enterBlock fail
    endTrap 12

open AllocBuildM in
/-- The worklist is a stack with zero as its empty head. Only a shared
    candidate can benefit from paying down deferred releases. Read the
    header again after the call, including for the shared decrement. -/
private def refreshedHeader (ptr zero one : VReg) (drain ready : BlkHandle) : AllocBuildM VReg := do
  let shared ← cmp .ugt (← load64 heapViewId ptr) one true
  let work ← cmp .ne (← load64 heapViewId (← localRow zero) offWorkHead) zero
  endBrCond (← alu .and64 shared work) drain [] ready []
  enterBlock drain
  let _ ← callI64 procDrainDropsIdx [← constI64 64]
  endBr ready []
  enterBlock ready
  load64 heapViewId ptr

open AllocBuildM in
/-- `proc 3` — `mach_reset_obj(scrut) -> reuseTok`:
    $O(1)$-depth Perceus `reset`! If `(scrut &&& 1) != 0` or `scrut < 128`, returns `0`.
    Reads `hdr := Arena0[scrut]`, `rc := hdr &&& 0xFFFFFFFF`, `scan := (hdr >>> 48) &&& 255`:
    - If `rc > 1`: writes `hdr - 1` to `Arena0[scrut]` and returns `0`.
    - If `rc == 1`: clears `rc := 0` in `Arena0[scrut]`, loops `i = 0 .. scan - 1` (with
      `ObservePt`) calling `mach_drop_lazy` (`proc 2`) on each child `Arena0[scrut + 8*(i+1)]`,
      increments `reuseCount` (`Arena0[32]`), and returns `scrut` as the ready-to-reuse shell! -/
def resetObjFunc : SinterFunc :=
  buildProc "mach_reset_obj" 1 do
    let bEntry   ← reserveBlock [.i64]
    let bInspect ← reserveBlock []
    let drain ← reserveBlock []
    let ready ← reserveBlock []
    let bDecRc   ← reserveBlock [.i64]
    let bTestOne ← reserveBlock [.i64, .i64]
    let bDetach  ← reserveBlock [.i64]
    let bLoopHdr ← reserveBlock [.i64, .i64]
    let bLoopBdy ← reserveBlock []
    let bFinish  ← reserveBlock []
    let bRetZero ← reserveBlock []

    enterBlock bEntry
    let scrut  := bEntry.params[0]!
    let cZero  ← constI64 0
    let cOne   ← constI64 1
    let cStart ← constI64 heapDataStart
    let lowBit ← aluI .and64 scrut 1
    let isOdd  ← cmp .ne lowBit cZero
    let lt128  ← cmp .ult scrut cStart
    let skip   ← alu .or64 isOdd lt128
    endBrCond skip bRetZero [] bInspect []

    enterBlock bInspect
    let hdr      ← refreshedHeader scrut cZero cOne drain ready
    let maskLo32 ← constI64 0xFFFFFFFF
    let rc       ← alu .and64 hdr maskLo32
    let gt1      ← cmp .ugt rc cOne
    endBrCond gt1 bDecRc [hdr] bTestOne [hdr, rc]

    enterBlock bDecRc
    let hdrD   := bDecRc.params[0]!
    let hdrDec ← aluI .sub64 hdrD 1
    store64 heapViewId scrut hdrDec 0
    endRet cZero

    enterBlock bTestOne
    let hdrT := bTestOne.params[0]!
    let rcT  := bTestOne.params[1]!
    let eq1  ← cmp .eq rcT cOne
    endBrCond eq1 bDetach [hdrT] bRetZero []

    enterBlock bDetach
    let hdrU     := bDetach.params[0]!
    let scan     ← scanBound hdrU
    let maskHi32 ← constI64 0xFFFFFFFF00000000
    let hdrClr   ← alu .and64 hdrU maskHi32
    store64 heapViewId scrut hdrClr 0
    endBr bLoopHdr [cZero, scan]

    enterBlock bLoopHdr
    let idx := bLoopHdr.params[0]!
    let nf  := bLoopHdr.params[1]!
    obs 30
    let more ← cmp .ult idx nf
    endBrCond more bLoopBdy [] bFinish []

    enterBlock bLoopBdy
    let slotOff  ← alu .add64 scrut (← aluI .shl64 idx 3)
    let childVal ← load64 heapViewId slotOff 8
    let _        ← callI64 procSatbLogIdx [childVal]
    let _        ← callI64 procDropLazyIdx [childVal]
    let nextIdx  ← aluI .add64 idx 1
    endBr bLoopHdr [nextIdx, nf]

    enterBlock bFinish
    let base ← localRow cZero
    let oldReuse ← load64 heapViewId base offReuseCount
    let newReuse ← aluI .add64 oldReuse 1
    store64 heapViewId base newReuse offReuseCount
    endRet scrut

    enterBlock bRetZero
    endRet cZero

open AllocBuildM in
/-- `proc 4` — `mach_reuse_or_alloc(reuseTok, tag, layout) -> ptr`:
    If `reuseTok ≥ 128`, `(reuseTok &&& 1) == 0`, and `totalFields(Arena0[reuseTok] >>> 48) == totalFields(layout)`:
    writes new header `1 ||| (tag <<< 32) ||| (layout <<< 48)` in place at `Arena0[reuseTok]`
    (`0` increment to `allocCount`!) and returns `reuseTok`.
    Otherwise recycles `reuseTok` (if boxed) via `proc 5` (`mach_free_shell`) and tail-calls
    `proc 0` (`mach_alloc_obj(tag, layout)`). -/
def reuseOrAllocFunc : SinterFunc :=
  buildProc "mach_reuse_or_alloc" 3 do
    let bEntry     ← reserveBlock [.i64, .i64, .i64]
    let bCheckSize ← reserveBlock []
    let bReuseHit  ← reserveBlock []
    let bFreeMiss  ← reserveBlock []
    let bFallback  ← reserveBlock []

    enterBlock bEntry
    let reuseTok := bEntry.params[0]!
    let tag      := bEntry.params[1]!
    let layout   := bEntry.params[2]!
    let nfields  ← totalFields layout
    let cZero    ← constI64 0
    let cOne     ← constI64 1
    let cStart   ← constI64 heapDataStart
    let ge128    ← cmp .uge reuseTok cStart
    let lowBit   ← aluI .and64 reuseTok 1
    let isEven   ← cmp .eq lowBit cZero
    let isBox    ← alu .and64 ge128 isEven
    endBrCond isBox bCheckSize [] bFallback []

    enterBlock bCheckSize
    let shellHdr ← load64 heapViewId reuseTok 0
    let shellNf  ← totalFields (← aluI .lshr64 shellHdr 48)
    let matchNf  ← alu .and64 (← cmp .eq shellNf nfields) (← cmp .ule layout (← constI64 0xFFFF))
    endBrCond matchNf bReuseHit [] bFreeMiss []

    enterBlock bReuseHit
    let tag16 ← aluI .and64 tag 0xFFFF
    let tagSh ← aluI .shl64 tag16 32
    let nfSh  ← aluI .shl64 layout 48
    let hdr   ← alu .or64 (← alu .or64 cOne tagSh) nfSh
    store64 heapViewId reuseTok hdr 0
    endRet reuseTok

    enterBlock bFreeMiss
    let _ ← callI64 procFreeShellIdx [reuseTok]
    endBr bFallback []

    enterBlock bFallback
    endTailCall procAllocIdx [tag, layout]

open AllocBuildM in
/-- Release a detached shell or a uniquely consumed closure. Clearing an
    active word flushes its unused reservations in the same three stores.
    Traced cells have no ownership bit and cannot enter the free path. -/
def localFreeShellFunc : SinterFunc :=
  buildProc "mach_incin_local_free" 1 do
    let entry ← reserveBlock [.i64]
    let inspect ← reserveBlock
    let release ← reserveBlock
    let large ← reserveBlock
    let regular ← reserveBlock
    let link ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    let ptr := entry.params[0]!
    let z ← constI64 0
    let one ← constI64 1
    let skip ← alu .or64 (← cmp .ult ptr (← constI64 heapDataStart)) (← aluI .and64 ptr 1)
    endBrCond skip done [] inspect []

    enterBlock inspect
    let seg ← segmentOf ptr
    let slot ← slotOf seg ptr
    let addr ← wordAddr seg slot
    let bit ← alu .shl64 one slot
    let owned ← load64 heapViewId addr offOwned
    endBrCond (← alu .and64 owned bit) release [] done []

    enterBlock release
    endBrCond (← cmp .eq (← load64 0 seg offShift) (← constI64 13)) large [] regular []
    enterBlock large
    store64 0 seg z
    store64 0 seg z offOwned
    let _ ← callI64 procPoolIdx [seg]
    endRet z
    enterBlock regular
    let word ← aluI .lshr64 slot 6
    let cursor ← load64 heapViewId seg offCursor
    let same ← cmp .eq (← aluI .lshr64 cursor 6) word
    let remaining ← load64 heapViewId seg offLease
    let summary ← load64 heapViewId seg offSummary
    let remove ← alu .or64 bit (← sel same remaining z)
    let keep ← negateBits remove
    clearBits addr keep 0
    clearBits addr keep offOwned
    let _ ← fetch .and64 0 addr keep offMarks
    store64 heapViewId seg (← sel same z remaining) offLease
    reopenWord seg (← negateBits (← alu .shl64 one word))
    endBrCond (← retired summary remaining) link [] done []

    enterBlock link
    relink seg
    endBr done []
    enterBlock done
    endRet z

open AllocBuildM in
/-- Only the owner edits its allocation map. The last remote reference
    has already dropped the children, so its first payload word is free
    for the link. Only an empty-to-nonempty push schedules the segment. -/
def freeShellFunc : SinterFunc :=
  buildProc "mach_free_shell" 1 do
    let entry ← reserveBlock [.i64]
    let inspect ← reserveBlock
    let localFree ← reserveBlock
    let retry ← reserveBlock
    let next ← reserveBlock
    let notify ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    let ptr := entry.params[0]!
    let z ← constI64 0
    let skip ← alu .or64 (← cmp .ult ptr (← constI64 heapDataStart)) (← aluI .and64 ptr 1)
    endBrCond skip done [] inspect []
    enterBlock inspect
    let seg ← segmentOf ptr
    let owner ← load64 0 seg offOwnerDomain
    let target ← row owner
    endBrCond (← cmp .eq owner (← domain z)) localFree [] retry []
    enterBlock localFree
    endRet (← callI64 procLocalFreeIdx [ptr])
    enterBlock retry
    obs 153
    let head ← acquire 0 seg offXthreadFree
    store64 0 ptr head 8
    let old ← cas 0 seg head ptr offXthreadFree
    endBrCond (← cmp .eq old head) next [] retry []
    enterBlock next
    endBrCond head done [] notify []
    enterBlock notify
    obs 154
    let ready ← acquire 0 target offRemote
    store64 0 seg ready offNotifyNext
    let seen ← cas 0 target ready seg offRemote
    endBrCond (← cmp .eq ready seen) done [] notify []
    enterBlock done
    endRet z

open AllocBuildM in
/-- Batch detach avoids reading a potentially recycled next pointer in
    a Treiber pop. Read the notification link before opening a new batch. -/
def drainRemoteFunc : SinterFunc :=
  buildProc "mach_incin_drain_remote" 1 do
    let entry ← reserveBlock [.i64]
    let loop ← reserveBlock [.i64]
    let take ← reserveBlock
    let batch ← reserveBlock [.i64]
    let release ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    let z ← constI64 0
    let base ← row entry.params[0]!
    endBr loop [← fetch .xchg64 0 base z offRemote]
    enterBlock loop
    obs 155
    let seg := loop.params[0]!
    endBrCond seg take [] done []
    enterBlock take
    let next ← load64 0 seg offNotifyNext
    endBr batch [← fetch .xchg64 0 seg z offXthreadFree]
    enterBlock batch
    obs 156
    let ptr := batch.params[0]!
    endBrCond ptr release [] loop [next]
    enterBlock release
    let more ← load64 0 ptr 8
    let _ ← callI64 procLocalFreeIdx [ptr]
    endBr batch [more]
    enterBlock done
    endRet z

open AllocBuildM in
/-- `proc 6` — `mach_drain_drops(maxSteps) -> stepsDone`:
    Bounded-budget worklist drain loop! While `steps < maxSteps` and `workHead > 0`:
    pops `ptr := Arena1[(workHead - 1) * 8]` (`workHead := workHead - 1`), reads
    `scan := (Arena0[ptr] >>> 48) &&& 255`, loops `i = 0 .. scan - 1` (with `ObservePt`)
    calling `proc 2` (`mach_drop_lazy`) on each child `Arena0[ptr + 8*(i+1)]`, calls `proc 5`
    (`mach_free_shell(ptr)`) to clear the slot in all three bitmaps, increments `dropSteps`
    (`Arena0[40]`) and `steps`, and returns `steps` (`steps ≤ maxSteps`). -/
private def buildDrain (bound : VReg → AllocBuildM VReg) : SinterFunc :=
  buildProc "mach_drain_drops" 1 do
    let bEntry    ← reserveBlock [.i64]
    let bOuterHdr ← reserveBlock [.i64]
    let bPopNode  ← reserveBlock []
    let bArray    ← reserveBlock
    let bInnerHdr ← reserveBlock [.i64,.i64,.i64]
    let bInnerBdy ← reserveBlock []
    let bRecycle  ← reserveBlock []
    let bDone     ← reserveBlock []

    enterBlock bEntry
    let maxSteps := bEntry.params[0]!
    let cZero    ← constI64 0
    endBr bOuterHdr [cZero]

    enterBlock bOuterHdr
    let steps := bOuterHdr.params[0]!
    obs 60
    let underCap ← cmp .ult steps maxSteps
    let baseRow ← localRow cZero
    let workHead ← load64 heapViewId baseRow offWorkHead
    let hasWork  ← cmp .ugt workHead cZero
    let cont     ← alu .and64 underCap hasWork
    endBrCond cont bPopNode [] bDone []

    enterBlock bPopNode
    let newHead ← aluI .sub64 workHead 1
    store64 heapViewId baseRow newHead offWorkHead
    let wOff    ← aluI .shl64 newHead 3
    let ptr     ← load64 worklistViewId wOff 8
    let hdr     ← load64 heapViewId ptr 0
    let fixed ← bound hdr
    -- Only the reserved dynamic header can read a length from the payload.
    -- Even a matching tag with nonzero raw count takes the fixed path.
    let dynamic ← cmp .eq (← aluI .lshr64 hdr 32) (← constI64 Perceus.arrayObjTag.toUInt64)
    endBrCond dynamic bArray [] bInnerHdr [cZero,fixed,ptr]
    enterBlock bArray
    let size ← load64 heapViewId ptr Perceus.ArrayLayout.sizeOff
    let base ← aluI .add64 ptr (Perceus.ArrayLayout.dataOff - 8)
    endBr bInnerHdr [cZero,size,base]

    enterBlock bInnerHdr
    let childIdx := bInnerHdr.params[0]!
    let scan := bInnerHdr.params[1]!
    let payload := bInnerHdr.params[2]!
    obs 61
    let moreChild ← cmp .ult childIdx scan
    endBrCond moreChild bInnerBdy [] bRecycle []

    enterBlock bInnerBdy
    let slotOff  ← alu .add64 payload (← aluI .shl64 childIdx 3)
    let childVal ← load64 heapViewId slotOff 8
    let _        ← callI64 procSatbLogIdx [childVal]
    let _        ← callI64 procDropLazyIdx [childVal]
    let nextIdx  ← aluI .add64 childIdx 1
    endBr bInnerHdr [nextIdx,scan,payload]

    enterBlock bRecycle
    let _       ← callI64 procFreeShellIdx [ptr]
    let oldDrp  ← load64 heapViewId baseRow offDropSteps
    let newDrp  ← aluI .add64 oldDrp 1
    store64 heapViewId baseRow newDrp offDropSteps
    let steps1  ← aluI .add64 steps 1
    endBr bOuterHdr [steps1]

    enterBlock bDone
    endRet steps

def drainDropsFunc : SinterFunc := buildDrain AllocBuildM.scanBound

open AllocBuildM in
/-- Publish an allocated object, preserving its tag and both counts.
    Refuses promotion if any scanned child (or initialized array element)
    still carries a positive local reference count (`rc > 0`), preserving
    the shared-graph invariant that traced objects never retain local RC edges.
    While logging, promotion also protects the new traced root. -/
def promoteSharedRc0Func : SinterFunc :=
  buildProc "mach_promote_shared_rc0" 1 do
    let entry ← reserveBlock [.i64]
    let inspect ← reserveBlock
    let ownerCheck ← reserveBlock
    let owned ← reserveBlock
    let goScan ← reserveBlock
    let dynArr ← reserveBlock
    let scanHdr ← reserveBlock [.i64, .i64, .i64]
    let scanBdy ← reserveBlock
    let checkChild ← reserveBlock
    let scanNext ← reserveBlock
    let publish ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    let ptr := entry.params[0]!
    let z ← constI64 0
    let cStart ← constI64 heapDataStart
    let skip ← alu .or64 (← cmp .ult ptr cStart) (← aluI .and64 ptr 1)
    endBrCond skip done [] inspect []

    enterBlock inspect
    let hdr ← load64 heapViewId ptr
    endBrCond (← cmp .eq hdr z true) done [] ownerCheck []
    enterBlock ownerCheck
    let seg ← segmentOf ptr
    endBrCond (← cmp .eq (← load64 0 seg offOwnerDomain) (← domain z)) owned [] done []
    enterBlock owned
    let slot ← slotOf seg ptr
    let addr ← wordAddr seg slot
    let bit ← alu .shl64 (← constI64 1) slot
    let isOwned ← alu .and64 (← load64 heapViewId addr offOwned) bit
    let fixed ← scanBound hdr
    let dynamic ← cmp .eq (← aluI .lshr64 hdr 32) (← constI64 Perceus.arrayObjTag.toUInt64)
    endBrCond isOwned goScan [] done []

    enterBlock goScan
    endBrCond dynamic dynArr [] scanHdr [z, fixed, ptr]

    enterBlock dynArr
    let arrSz ← load64 heapViewId ptr Perceus.ArrayLayout.sizeOff
    let arrBase ← aluI .add64 ptr (Perceus.ArrayLayout.dataOff - 8)
    endBr scanHdr [z, arrSz, arrBase]

    enterBlock scanHdr
    let ci := scanHdr.params[0]!
    let cnt := scanHdr.params[1]!
    let base := scanHdr.params[2]!
    obs 140
    endBrCond (← cmp .ult ci cnt) scanBdy [] publish []

    enterBlock scanBdy
    let child ← load64 heapViewId (← alu .add64 base (← aluI .shl64 ci 3)) 8
    let childSkip ← alu .or64 (← alu .or64 (← cmp .ult child cStart) (← aluI .and64 child 1))
      (← cmp .eq child ptr)
    endBrCond childSkip scanNext [] checkChild []

    enterBlock checkChild
    let chHdr ← load64 heapViewId child
    endBrCond (← cmp .eq chHdr z true) scanNext [] done []

    enterBlock scanNext
    endBr scanHdr [← aluI .add64 ci 1, cnt, base]

    enterBlock publish
    clearBits addr (← negateBits bit) offOwned
    store64 heapViewId ptr (← alu .and64 hdr (← constI64 0xffffffff00000000))
    let _ ← callI64 procSatbLogIdx [ptr]
    endBr done []

    enterBlock done
    endRet ptr

namespace AllocBuildM

private def flushLease (seg z : VReg) : AllocBuildM Unit := do
  let remaining ← load64 0 seg offLease
  let slot ← load64 0 seg offCursor
  let addr ← wordAddr seg slot
  let keep ← negateBits remaining
  clearBits addr keep 0
  clearBits addr keep offOwned
  let _ ← fetch .and64 0 addr keep offMarks
  let changed ← cmp .ne remaining z
  reopenWord seg (← negateBits (← alu .shl64 changed (← aluI .lshr64 slot 6)))
  store64 0 seg z offLease

/-- Mask the last partial word as well as wholly reserved words. -/
private def validBits (w cap z : VReg) : AllocBuildM VReg := do
  let lo ← aluI .shl64 w 6
  let ones ← constI64 IncineratorGc.allOnes
  let part ← negateBits (← alu .shl64 ones cap)
  sel (← cmp .ule (← aluI .add64 lo 64) cap) ones (← sel (← cmp .ult lo cap) part z)

end AllocBuildM

open AllocBuildM Sinter.Isa.FloatSimd in
/-- Flush first. SIMD preserves sentinels, so separately reduce the real
    occupied bits. A partial segment may be anywhere in its class list.
    Unlink before reusing its link as a free extent. -/
def sweepSegmentFunc : SinterFunc :=
  buildProc "mach_sweep_segment2048" 1 do
    let entry ← reserveBlock [.i64]
    let sweep ← reserveBlock
    let fold ← reserveBlock [.i64,.i64,.i64]
    let finish ← reserveBlock
    let live ← reserveBlock
    let link ← reserveBlock
    let empty ← reserveBlock
    let search ← reserveBlock [.i64]
    let checkNext ← reserveBlock
    let unlink ← reserveBlock
    let pool ← reserveBlock
    let done ← reserveBlock
    let invalid ← reserveBlock
    enterBlock entry
    let seg ← segmentOf entry.params[0]!
    let z ← constI64 0
    let shift ← load64 0 seg offShift
    let phase ← acquire 0 z offGcPhase
    let allowed ← alu .or64 (← cmp .eq phase z) (← cmp .eq phase (← constI64 4))
    endBrCond (← alu .and64 allowed (← cmp .ne shift z)) sweep [] invalid []
    enterBlock sweep
    let ones ← constI64 IncineratorGc.allOnes
    let cap ← load64 0 seg offCapacity
    let old ← load64 0 seg offSummary
    let wasFull ← retired old (← load64 0 seg offLease)
    flushLease seg z
    let zero ← freshReg .v128
    emit (.fpSimd FpSimdOp.i64x2Splat.code zero z noReg noReg 0)
    (List.range 16).forM fun j => do
      let rs ← mapFreshRegs [.v128,.v128,.v128,.v128,.v128,.tok,.tok]
      (IncineratorFastInline.sweepPairAt seg zero (← peekLiveTok) rs[0]! (16*j).toUInt32).forM emit
      setLiveTok rs[6]!
    endBr fold [z,z,z]
    enterBlock fold
    obs 132
    let w := fold.params[0]!
    let a ← load64 0 (← alu .add64 seg (← aluI .shl64 w 3))
    let summary ← alu .or64 fold.params[1]! (← alu .shl64 (← cmp .eq a ones) w)
    let occupied ← alu .or64 fold.params[2]! (← alu .and64 a (← validBits w cap z))
    let next ← aluI .add64 w 1
    endBrCond (← cmp .ult next (← constI64 32)) fold [next,summary,occupied] finish []
    enterBlock finish
    setSummary seg summary
    store64 0 seg z offPhase
    endBrCond occupied live [] empty []
    enterBlock live
    let reopen ← alu .and64 wasFull (← cmp .ne summary (← constI64 fullSummary))
    endBrCond reopen link [] done []
    enterBlock link
    relink seg
    endBr done []
    enterBlock empty
    endBrCond wasFull pool [] search [← classHead shift (← row (← load64 0 seg offOwnerDomain))]
    enterBlock search
    obs 133
    let atLink := search.params[0]!
    let cur ← load64 0 atLink
    endBrCond (← cmp .eq cur seg) unlink [] checkNext []
    enterBlock checkNext
    endBrCond cur search [← aluI .add64 cur offNext] pool []
    enterBlock unlink
    store64 0 atLink (← load64 0 seg offNext)
    endBr pool []
    enterBlock pool
    let _ ← callI64 procPoolIdx [seg]
    endRet z
    enterBlock done
    endRet summary
    enterBlock invalid
    endRet (← constI64 IncineratorGc.allOnes)

/-! ## Incremental collection

Each participant calls tick at safepoints, then parks after acknowledging.
Domain zero starts cycles, drives the gray cursor and sweeps. The final
acknowledger owns snapshot and log merging until it releases the epoch.
View 1 is private, views 0, 2, 3 and 4 are shared. View 2 offset 48
remains zero with multiple domains. View 3 has one row per participant. The 64
equal rows hold log bytes, root bytes, precise root words, then log words.
Freeze a row's root prefix while its log is nonempty. View 4 is the
collector's own gray stack. All lengths and cursors here are in bytes.
A full buffer traps before the pointer store. No masked wrap is allowed.
-/

def logView : UInt16 := 3
def grayView : UInt16 := 4

namespace AllocBuildM

private def logging (z : VReg) : AllocBuildM VReg := do
  let phase ← acquire 0 z offGcPhase
  cmp .ult (← aluI .sub64 phase 1) (← constI64 3)

private def isCandidate (ptr z : VReg) : AllocBuildM VReg := do
  let aligned ← cmp .eq (← aluI .and64 ptr 7) z
  -- The aligned gap on a normal heap can contain untracked immortal
  -- constructors. Do not interpret those as compact-segment slots.
  let compact ← cmp .ult (← load64 0 z offHeapLimit) (← constI64 65536)
  let lo ← cmp .uge ptr (← sel compact (← constI64 1280) (← constI64 32768))
  let hi ← cmp .ult ptr (← acquire 0 z offBumpPtr)
  alu .and64 aligned (← alu .and64 lo hi)

-- Only live edges and roots reach the barrier. A zero RC in such a
-- field denotes a promoted object. Deferred shells and suspended inbox
-- packets are never valid edges. Do not sample a mutator's private maps.
private def markOnce (ptr z : VReg) : AllocBuildM VReg := do
  let seg ← segmentOf ptr
  let i ← slotOf seg ptr
  let addr ← wordAddr seg i
  let bit ← alu .shl64 (← constI64 1) i
  let mask ← sel (← cmp .eq (← acquire 0 ptr) z true) bit z
  let old ← fetch .or64 0 addr mask offMarks
  alu .and64 mask (← negateBits old)

private def currentDomain (z : VReg) : AllocBuildM VReg := do
  alu .or64 (← domain z) (← load64 schedulerViewId z 48)

private def rowFor (id : VReg) : AllocBuildM (VReg × VReg) := do
  let stride ← aluI .lshr64 (← viewSize logView) 6
  return (← alu .mul64 id stride,stride)

end AllocBuildM

open AllocBuildM in
def satbLogFunc : SinterFunc :=
  buildProc "mach_incin_log" 1 do
    let entry ← reserveBlock [.i64]
    let check ← reserveBlock
    let inspect ← reserveBlock
    let append ← reserveBlock
    let write ← reserveBlock
    let done ← reserveBlock
    let overflow ← reserveBlock
    enterBlock entry
    let p := entry.params[0]!
    let z ← constI64 0
    endBrCond (← logging z) check [] done []
    enterBlock check
    endBrCond (← isCandidate p z) inspect [] done []
    enterBlock inspect
    let white ← markOnce p z
    endBrCond white append [] done []
    enterBlock append
    let id ← currentDomain z
    let (row,stride) ← rowFor id
    let logBytes ← load64 logView row
    let rootBytes ← load64 logView row 8
    let space ← aluI .add64 (← alu .add64 rootBytes logBytes) 24
    let ok ← cmp .ult id (← acquire 0 z offParticipants)
    endBrCond (← alu .and64 ok (← cmp .ule space stride)) write [] overflow []
    enterBlock write
    let addr ← alu .add64 row (← alu .add64 rootBytes logBytes)
    store64 logView addr p 16
    store64 logView row (← aluI .add64 logBytes 8)
    endBr done []
    enterBlock done
    endRet z
    enterBlock overflow
    endTrap 12

open AllocBuildM in
/-- Yuasa deletion logging plus insertion shading. The latter protects
    a new white referent even if the source was already scanned. -/
def satbWriteBarrierFunc : SinterFunc :=
  buildProc "mach_satb_write_barrier" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let remember ← reserveBlock
    let write ← reserveBlock
    enterBlock entry
    let slot := entry.params[0]!
    let value := entry.params[1]!
    let z ← constI64 0
    endBrCond (← logging z) remember [] write []
    enterBlock remember
    let _ ← callI64 procSatbLogIdx [← acquire 0 slot]
    let _ ← callI64 procSatbLogIdx [value]
    endBr write []
    enterBlock write
    publishWord 0 slot value
    endRet value

open AllocBuildM in
def shadeFunc : SinterFunc :=
  buildProc "mach_incin_shade" 1 do
    let entry ← reserveBlock [.i64]
    let inspect ← reserveBlock
    let push ← reserveBlock
    let write ← reserveBlock
    let done ← reserveBlock
    let overflow ← reserveBlock
    enterBlock entry
    let p := entry.params[0]!
    let z ← constI64 0
    endBrCond (← isCandidate p z) inspect [] done []
    enterBlock inspect
    let white ← markOnce p z
    endBrCond white push [] done []
    enterBlock push
    let top ← load64 0 z offGray
    endBrCond (← cmp .ult top (← viewSize grayView)) write [] overflow []
    enterBlock write
    store64 grayView top p
    store64 0 z (← aluI .add64 top 8) offGray
    endBr done []
    enterBlock done
    endRet z
    enterBlock overflow
    endTrap 13

namespace AllocBuildM

/-- Only arrays have a load from the size word. Both routes produce a
    half-open byte interval, excluding scalar tails and spare capacity. -/
private def scanRange (p : VReg) (array rangeBlock : BlkHandle) : AllocBuildM Unit := do
  let hdr ← load64 0 p
  let dynamic ← cmp .eq (← aluI .lshr64 hdr 32) (← constI64 Perceus.arrayObjTag.toUInt64)
  endBrCond dynamic array [] rangeBlock [← aluI .add64 p 8,← scanBound hdr]
  enterBlock array
  endBr rangeBlock [← aluI .add64 p Perceus.ArrayLayout.dataOff,← load64 0 p Perceus.ArrayLayout.sizeOff]

end AllocBuildM

open AllocBuildM in
/-- One unit buys a pop (including stale duplicates) or one edge.
    Retain a continuation so a huge array cannot overrun the quantum. -/
def markStepFunc : SinterFunc :=
  buildProc "mach_incin_mark_step" 1 do
    let entry ← reserveBlock [.i64]
    let loop ← reserveBlock [.i64]
    let check ← reserveBlock
    let field ← reserveBlock
    let stack ← reserveBlock
    let pop ← reserveBlock
    let mark ← reserveBlock
    let array ← reserveBlock
    let rangeBlock ← reserveBlock [.i64,.i64]
    let done ← reserveBlock
    enterBlock entry
    let z ← constI64 0
    let budget := entry.params[0]!
    let active ← cmp .eq (← acquire 0 z offGcPhase) (← constI64 3)
    endBr loop [← sel active budget z]
    enterBlock loop
    obs 140
    let left := loop.params[0]!
    endBrCond left check [] done []
    enterBlock check
    let rest ← aluI .sub64 left 1
    let cursor ← load64 0 z offScan
    let stop ← load64 0 z offScanEnd
    endBrCond (← cmp .ult cursor stop) field [] stack []
    enterBlock field
    let _ ← callI64 procShadeIdx [← acquire 0 cursor]
    store64 0 z (← aluI .add64 cursor 8) offScan
    endBr loop [rest]
    enterBlock stack
    let top ← load64 0 z offGray
    endBrCond top pop [] done []
    enterBlock pop
    let dec ← aluI .sub64 top 8
    store64 0 z dec offGray
    let p ← load64 grayView dec
    endBr mark []
    enterBlock mark
    scanRange p array rangeBlock
    enterBlock rangeBlock
    let base := rangeBlock.params[0]!
    store64 0 z base offScan
    store64 0 z (← alu .add64 base (← aluI .shl64 rangeBlock.params[1]! 3)) offScanEnd
    endBr loop [rest]
    enterBlock done
    endRet (← sel active (← alu .sub64 budget left) z)

open AllocBuildM in
def scanOwnedFieldsFunc : SinterFunc :=
  buildProc "mach_incin_scan_fields" 1 do
    let entry ← reserveBlock [.i64]
    let array ← reserveBlock
    let loop ← reserveBlock [.i64,.i64]
    let field ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    scanRange entry.params[0]! array loop
    enterBlock loop
    obs 141
    let cursor := loop.params[0]!
    let left := loop.params[1]!
    endBrCond left field [] done []
    enterBlock field
    let _ ← callI64 procShadeIdx [← acquire 0 cursor]
    endBr loop [← aluI .add64 cursor 8,← aluI .sub64 left 1]
    enterBlock done
    endRet left

open AllocBuildM in
/-- Consume one domain's published log, optionally including its roots.
    Only the scheduler reads a row, after its producer hands it off. -/
def scanLogFunc : SinterFunc :=
  buildProc "mach_incin_scan_log" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let loop ← reserveBlock [.i64]
    let field ← reserveBlock
    let root ← reserveBlock
    let logged ← reserveBlock
    let advance ← reserveBlock
    let done ← reserveBlock
    let invalid ← reserveBlock
    enterBlock entry
    let z ← constI64 0
    let (row,stride) ← rowFor entry.params[0]!
    let roots ← load64 logView row 8
    let bytes ← load64 logView row
    let avail ← aluI .sub64 stride 16
    let bound ← alu .and64 (← cmp .ule roots avail) (← cmp .ule bytes (← alu .sub64 avail roots))
    let aligned ← cmp .eq (← aluI .and64 (← alu .or64 roots bytes) 7) z
    let stop ← alu .add64 roots bytes
    endBrCond (← alu .and64 bound aligned) loop [← sel entry.params[1]! z roots] invalid []
    enterBlock loop
    obs 142
    let i := loop.params[0]!
    endBrCond (← cmp .ult i stop) field [] done []
    enterBlock field
    let p ← load64 logView (← alu .add64 row i) 16
    endBrCond (← cmp .ult i roots) root [] logged []
    enterBlock root
    let _ ← callI64 procShadeIdx [p]
    endBr advance []
    enterBlock logged
    -- The SATB winner has already claimed the mark. Scan its children
    -- even if a root has subsequently observed the same mark.
    let _ ← callI64 procFieldsIdx [p]
    endBr advance []
    enterBlock advance
    endBr loop [← aluI .add64 i 8]
    enterBlock done
    store64 logView row z
    endRet z
    enterBlock invalid
    endTrap 14

open AllocBuildM in
/-- Walk physical extents, including retired full segments. Clear leases
    before treating the ownership map as an exact root set. Iterate only
    set bits, excluding reserved tails, then merge roots and SATB rows. -/
def scanRootsFunc : SinterFunc :=
  buildProc "mach_incin_scan_roots" 0 do
    let entry ← reserveBlock
    let loop ← reserveBlock [.i64]
    let inspect ← reserveBlock
    let visit ← reserveBlock
    let words ← reserveBlock [.i64]
    let bits ← reserveBlock [.i64]
    let fields ← reserveBlock
    let advance ← reserveBlock
    let next ← reserveBlock
    let rows ← reserveBlock [.i64]
    let read ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    let z ← constI64 0
    let stop ← acquire 0 z offBumpPtr
    let first ← load64 0 z offFirst
    endBrCond first loop [first] rows [z]
    enterBlock loop
    obs 143
    let seg := loop.params[0]!
    endBrCond (← cmp .ult seg stop) inspect [] rows [z]
    enterBlock inspect
    let shift ← load64 0 seg offShift
    endBrCond shift visit [] next []
    enterBlock visit
    flushLease seg z
    let cap ← load64 0 seg offCapacity
    let base ← alu .add64 seg (← load64 0 seg offPayload)
    endBr words [z]
    enterBlock words
    obs 144
    let w := words.params[0]!
    let addr ← alu .add64 seg (← aluI .shl64 w 3)
    let owned ← alu .and64 (← load64 0 addr offOwned) (← load64 0 addr)
    endBr bits [← alu .and64 owned (← validBits w cap z)]
    enterBlock bits
    obs 145
    let m := bits.params[0]!
    endBrCond m fields [] advance []
    enterBlock fields
    let slot ← alu .or64 (← aluI .shl64 w 6) (← alu .ctz64 m m)
    let p ← alu .add64 base (← alu .shl64 slot shift)
    let _ ← callI64 procFieldsIdx [p]
    endBr bits [← alu .and64 m (← aluI .sub64 m 1)]
    enterBlock advance
    let j ← aluI .add64 w 1
    endBrCond (← cmp .ult (← aluI .shl64 j 6) cap) words [j] next []
    enterBlock next
    endBr loop [← alu .add64 seg (← load64 0 seg offSpan)]
    enterBlock rows
    obs 146
    let t := rows.params[0]!
    endBrCond (← cmp .ult t (← acquire 0 z offParticipants)) read [] done []
    enterBlock read
    let _ ← callI64 procLogsIdx [t,← constI64 1]
    endBr rows [← aluI .add64 t 1]
    enterBlock done
    endRet (← load64 0 z offGray)

open AllocBuildM in
/-- Scheduler ABI (domain, participant count, expected epoch, quantum).
    Start a cycle from Async. Each phase change increments the epoch.
    Handed-off domains stay parked until the epoch changes. No tick
    spins waiting for a different domain. While marking, run a quantum
    before attempting the closing handshake. Logs that add work reopen
    Mark. Sweep takes one extent per call, under scheduler ownership. -/
def handshakeTickFunc : SinterFunc :=
  buildProc "mach_incin_handshake_tick" 4 do
    let entry ← reserveBlock [.i64,.i64,.i64,.i64]
    let dispatch ← reserveBlock
    let start ← reserveBlock
    let active ← reserveBlock
    let check ← reserveBlock
    let vote ← reserveBlock
    let mark ← reserveBlock
    let trace ← reserveBlock
    let prepare ← reserveBlock
    let flush ← reserveBlock [.i64]
    let release ← reserveBlock
    let advance ← reserveBlock
    let ack ← reserveBlock
    let barrier ← reserveBlock
    let settle ← reserveBlock [.i64]
    let snapshot ← reserveBlock
    let close ← reserveBlock
    let finalLogs ← reserveBlock [.i64]
    let cut ← reserveBlock
    let coordinator ← reserveBlock
    let sweep ← reserveBlock
    let segment ← reserveBlock
    let reclaim ← reserveBlock
    let finish ← reserveBlock
    let transition ← reserveBlock [.i64]
    let done ← reserveBlock
    enterBlock entry
    obs 150
    let id := entry.params[0]!
    let count := entry.params[1]!
    let z ← constI64 0
    let one ← constI64 1
    let two ← constI64 2
    let three ← constI64 3
    let four ← constI64 4
    let s1 ← acquire 0 z offGcSeq
    let epoch ← acquire 0 z offEpoch
    let phase ← acquire 0 z offGcPhase
    let s2 ← acquire 0 z offGcSeq
    let stable ← alu .and64 (← cmp .eq (← aluI .and64 s1 1) z) (← cmp .eq s1 s2)
    let base ← row id
    let leader ← cmp .eq id z
    let valid ← alu .and64 (← cmp .ult id count) (← cmp .ule count (← constI64 64))
    let current ← cmp .eq epoch entry.params[2]!
    endBrCond (← alu .and64 stable (← alu .and64 valid current)) dispatch [] done []
    enterBlock dispatch
    endBrCond phase active [] start []
    enterBlock start
    let fits ← cmp .uge (← viewSize logView) (← constI64 2048)
    endBrCond (← alu .and64 fits leader) transition [one] done []
    enterBlock active
    endBrCond (← cmp .eq count (← acquire 0 z offParticipants)) check [] done []
    enterBlock check
    let bit ← alu .shl64 one id
    endBrCond (← cmp .eq phase four) coordinator [] vote []
    enterBlock vote
    let seen ← load64 0 base offSeenEpoch
    let fresh ← cmp .ne seen epoch
    endBrCond fresh mark [] done []
    enterBlock mark
    endBrCond (← alu .and64 leader (← cmp .eq phase three)) trace [] prepare []
    enterBlock trace
    let _ ← callI64 procMarkIdx [entry.params[3]!]
    let pending ← alu .or64 (← load64 0 z offGray) (← cmp .ne (← load64 0 z offScan) (← load64 0 z offScanEnd))
    endBrCond pending done [] prepare []
    enterBlock prepare
    let _ ← callI64 procDrainRemoteIdx [id]
    endBr flush [← aluI .add64 base 48]
    enterBlock flush
    obs 151
    let head := flush.params[0]!
    let first ← load64 0 head
    endBrCond first release [] advance []
    enterBlock release
    flushLease first z
    endBr advance []
    enterBlock advance
    let h ← aluI .add64 head 8
    endBrCond (← cmp .ult h (← aluI .add64 base 120)) flush [h] ack []
    enterBlock ack
    store64 0 base epoch offSeenEpoch
    let acks ← fetch .or64 0 z bit offAck
    let new ← alu .or64 acks bit
    let all ← alu .lshr64 (← constI64 IncineratorGc.allOnes) (← alu .sub64 (← constI64 64) count)
    endBrCond (← cmp .eq new all) barrier [] done []
    enterBlock barrier
    endBrCond (← cmp .eq phase one) transition [two] settle [z]
    -- A remote drop may arrive after its owner parks. The closing voter
    -- has acquired every publication and can now drain every row.
    enterBlock settle
    obs 157
    let owner := settle.params[0]!
    let _ ← callI64 procDrainRemoteIdx [owner]
    let nextOwner ← aluI .add64 owner 1
    endBrCond (← cmp .ult nextOwner count) settle [nextOwner] snapshot []
    enterBlock snapshot
    endBrCond (← cmp .eq phase two) close [] finalLogs [z]
    enterBlock close
    let _ ← callI64 procRootsIdx []
    endBr transition [three]
    enterBlock finalLogs
    obs 152
    let t := finalLogs.params[0]!
    let _ ← callI64 procLogsIdx [t,z]
    let n ← aluI .add64 t 1
    endBrCond (← cmp .ult n count) finalLogs [n] cut []
    enterBlock cut
    store64 0 z (← load64 0 z offFirst) offSweep
    store64 0 z (← acquire 0 z offBumpPtr) offSweepEnd
    endBrCond (← load64 0 z offGray) transition [three] transition [four]
    enterBlock coordinator
    endBrCond leader sweep [] done []
    enterBlock sweep
    let s ← load64 0 z offSweep
    let savedEnd ← load64 0 z offSweepEnd
    let sweepEnd ← sel savedEnd savedEnd (← acquire 0 z offBumpPtr)
    let more ← alu .and64 (← cmp .ne s z) (← cmp .ult s sweepEnd)
    endBrCond more segment [] finish []
    enterBlock segment
    let span ← load64 0 s offSpan
    store64 0 z (← alu .add64 s span) offSweep
    endBrCond (← alu .and64 (← cmp .ne span z) (← cmp .ne (← load64 0 s offShift) z)) reclaim [] done []
    enterBlock reclaim
    let _ ← callI64 procSweepSegmentIdx [s]
    endBr done []
    enterBlock finish
    endBr transition [z]
    enterBlock transition
    let next := transition.params[0]!
    let seq ← acquire 0 z offGcSeq
    publishWord 0 z (← aluI .add64 seq 1) offGcSeq
    publishWord 0 z count offParticipants
    publishWord 0 z z offAck
    publishWord 0 z next offGcPhase
    publishWord 0 z (← aluI .add64 epoch 1) offEpoch
    publishWord 0 z (← aluI .add64 seq 2) offGcSeq
    endRet next
    enterBlock done
    endRet phase

open AllocBuildM in
/-- View 2 holds the shared scheduler mailboxes. Each 8-byte inbox at 64 + 8*dst has capacity one. Exactly one
    unique packet can move into it. Its ownership bit pins it in transit,
    with RC suspended until receipt. Empty is the nullary tagged value 1.
    On refusal a sender retains its packet. -/
def domainChannelTransferFunc : SinterFunc :=
  buildProc "mach_domain_channel_transfer" 4 do
    let entry ← reserveBlock [.i64,.i64,.i64,.i64]
    let inspect ← reserveBlock
    let send ← reserveBlock
    let checkUnique ← reserveBlock
    let commit ← reserveBlock
    let rollback ← reserveBlock
    let sent ← reserveBlock
    let recv ← reserveBlock
    let take ← reserveBlock
    let restore ← reserveBlock
    let fail ← reserveBlock
    enterBlock entry
    let op := entry.params[0]!
    let src := entry.params[1]!
    let dst := entry.params[2]!
    let packet := entry.params[3]!
    let z ← constI64 0
    let empty ← constI64 1
    let len ← viewSize schedulerViewId
    let n ← aluI .lshr64 (← aluI .sub64 len 64) 3
    let valid ← alu .and64 (← cmp .uge len (← constI64 72)) (← cmp .ult dst n)
    endBrCond valid inspect [] fail []

    enterBlock inspect
    let current ← currentDomain z
    let idx ← aluI .shl64 dst 3
    let pending ← acquire schedulerViewId idx 64
    endBrCond op recv [] send []

    enterBlock send
    let owner ← alu .and64 (← cmp .eq src current) (← cmp .ult src n)
    let route ← alu .and64 (← cmp .ne src dst) (← cmp .eq pending z)
    let boxed ← alu .and64 (← cmp .uge packet (← constI64 heapDataStart))
      (← cmp .eq (← aluI .and64 packet 7) z)
    let inHeap ← cmp .ult packet (← acquire heapViewId z offBumpPtr)
    let allowed ← alu .and64 (← alu .and64 owner route) (← alu .and64 boxed inHeap)
    endBrCond allowed checkUnique [] fail []

    enterBlock checkUnique
    let hdr ← load64 heapViewId packet
    endBrCond (← cmp .eq hdr empty true) commit [] fail []

    enterBlock commit
    store64 heapViewId packet (← aluI .sub64 hdr 1)
    let seen ← cas schedulerViewId idx z packet 64
    endBrCond seen rollback [] sent []
    enterBlock rollback
    store64 heapViewId packet hdr
    endBr fail []
    enterBlock sent
    obs (EffectOp.index .chanSend).toUInt32
    endRet empty

    enterBlock recv
    let validOp ← alu .and64 (← cmp .eq op empty) (← cmp .eq dst current)
    endBrCond (← alu .and64 validOp (← cmp .ne pending z)) take [] fail []

    enterBlock take
    let pending ← fetch .xchg64 schedulerViewId idx z 64
    endBrCond pending restore [] fail []
    enterBlock restore
    store64 heapViewId pending (← aluI .add64 (← load64 heapViewId pending) 1)
    obs (EffectOp.index .chanRecv).toUInt32
    endRet pending

    enterBlock fail
    endRet (← sel op empty packet)

open AllocBuildM Perceus in
/-- A dynamic array uses a reserved tag and two zero count bytes. Its
    size and capacity are scalars. Only its initialized elements are
    scanned. Small buffers share the constructor leases. Above 508
    elements a single slot spans an integral number of segments. The
    same three bitmaps protect slot zero. Shift 13 denotes a dedicated
    extent, returned to the global pool on either form of release. -/
def arrayAllocFunc : SinterFunc :=
  buildProc "mach_array_alloc" 1 do
    let entry ← reserveBlock [.i64]
    let small ← reserveBlock
    let check ← reserveBlock
    let large ← reserveBlock
    let loop ← reserveBlock [.i64]
    let publish ← reserveBlock
    let init ← reserveBlock [.i64]
    let oom ← reserveBlock
    enterBlock entry
    let cap := entry.params[0]!
    let z ← constI64 0
    endBrCond (← cmp .ule cap (← constI64 508)) small [] check []

    enterBlock small
    -- Encode a physical word count for the ordinary size router.
    let n ← aluI .add64 cap 2
    let lo ← sel (← cmp .ult n (← constI64 255)) n (← constI64 255)
    let layout ← alu .or64 lo (← aluI .shl64 (← alu .sub64 n lo) 8)
    let ptr ← callI64 procAllocIdx [← constI64 arrayObjTag.toUInt64, layout]
    endBr init [ptr]

    enterBlock check
    let limit ← load64 0 z offHeapLimit
    let minBytes ← aluI .add64 (← aluI .shl64 cap 3) (1024 + ArrayLayout.dataOff)
    let bytesChk ← alu .and64 (← aluI .add64 minBytes 32767) (← constI64 IncineratorGc.segBaseMask)
    let sizeOk ← alu .and64 (← cmp .ule cap (← aluI .lshr64 limit 3))
      (← alu .and64 (← cmp .ule minBytes bytesChk) (← cmp .ugt bytesChk z))
    endBrCond sizeOk large [] oom []
    enterBlock large
    let bytes ← alu .and64 (← aluI .add64 (← aluI .shl64 cap 3)
      (32767 + 1024 + ArrayLayout.dataOff)) (← constI64 IncineratorGc.segBaseMask)
    let s ← callI64 procTakeSpanIdx [bytes]
    let ones ← constI64 IncineratorGc.allOnes
    endBrCond s loop [z] oom []
    enterBlock loop
    obs 70
    let i := loop.params[0]!
    let addr ← alu .add64 s i
    store64 0 addr ones
    store64 0 addr ones offOwned
    store64 0 addr z offMarks
    let next ← aluI .add64 i 8
    endBrCond (← cmp .ult next (← constI64 256)) loop [next] publish []
    enterBlock publish
    setSummary s (← constI64 fullSummary)
    store64 0 s z offCursor
    store64 0 s (← constI64 13) offShift
    store64 0 s z offPhase
    store64 0 s (← constI64 1) offCapacity
    store64 0 s bytes offSpan
    store64 0 s (← constI64 1024) offPayload
    store64 0 s z offLease
    store64 0 s z offNext
    let owner ← domain z
    store64 0 s owner offOwnerDomain
    store64 0 s z offXthreadFree
    let localBase ← row owner
    store64 0 localBase (← aluI .add64 (← load64 0 localBase offAllocCount) 1) offAllocCount
    endBr init [← aluI .add64 s 1024]

    enterBlock init
    let out := init.params[0]!
    store64 0 out (← constI64 (packObjHdr 1 arrayObjTag 0))
    store64 0 out z ArrayLayout.sizeOff
    store64 0 out cap ArrayLayout.capOff
    endRet out
    enterBlock oom
    endTrap 10

open AllocBuildM Perceus in
/-- Consume one reference, yielding a unique buffer. A growing unique
    buffer transfers its references. Shared copies acquire each slot. -/
def arrayPrepareFunc : SinterFunc :=
  buildProc "mach_array_prepare" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let drain ← reserveBlock []
    let ready ← reserveBlock []
    let reuse ← reserveBlock []
    let clone ← reserveBlock []
    let loop ← reserveBlock [.i64]
    let copy ← reserveBlock []
    let retain ← reserveBlock []
    let write ← reserveBlock []
    let finish ← reserveBlock []
    let free ← reserveBlock []
    let dec ← reserveBlock []
    enterBlock entry
    let a := entry.params[0]!
    let push := entry.params[1]!
    let z ← constI64 0
    let one ← constI64 1
    let hdr ← refreshedHeader a z one drain ready
    let unique ← cmp .eq hdr one true
    let n ← load64 0 a ArrayLayout.sizeOff
    let cap ← load64 0 a ArrayLayout.capOff
    let grow ← alu .and64 push (← cmp .eq n cap)
    endBrCond (← alu .and64 unique (← cmp .eq grow z)) reuse [] clone []
    enterBlock reuse
    endRet a
    enterBlock clone
    let maxCap ← constI64 0x7fffffffffffffff
    let twice ← aluI .shl64 cap 1
    let four ← constI64 4
    let doubled ← sel (← cmp .ult twice four) four twice
    let bigger ← sel (← cmp .ule cap maxCap) doubled maxCap
    let dst ← callI64 ArrayLayout.alloc [← sel grow bigger cap]
    store64 0 dst n ArrayLayout.sizeOff
    endBr loop [z]
    enterBlock loop
    obs 80
    let i := loop.params[0]!
    endBrCond (← cmp .ult i n) copy [] finish []
    enterBlock copy
    let off ← aluI .shl64 i 3
    let v ← load64 0 (← alu .add64 a off) ArrayLayout.dataOff
    endBrCond unique write [] retain []
    enterBlock retain
    let _ ← callI64 procDupIdx [v]
    endBr write []
    enterBlock write
    store64 0 (← alu .add64 dst off) v ArrayLayout.dataOff
    endBr loop [← aluI .add64 i 1]
    enterBlock finish
    endBrCond unique free [] dec []
    enterBlock free
    let _ ← callI64 procFreeShellIdx [a]
    endRet dst
    enterBlock dec
    let _ ← callI64 procDropLazyIdx [a]
    endRet dst

open AllocBuildM Perceus in
def arrayPushFunc : SinterFunc :=
  buildProc "mach_array_push" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let log ← reserveBlock
    let write ← reserveBlock
    enterBlock entry
    let dst ← callI64 ArrayLayout.prepare [entry.params[0]!, ← constI64 1]
    let n ← load64 0 dst ArrayLayout.sizeOff
    endBrCond (← acquire 0 (← constI64 0) offGcPhase) log [] write []
    enterBlock log
    let _ ← callI64 procSatbLogIdx [entry.params[1]!]
    endBr write []
    enterBlock write
    store64 0 (← alu .add64 dst (← aluI .shl64 n 3)) entry.params[1]! ArrayLayout.dataOff
    store64 0 dst (← aluI .add64 n 1) ArrayLayout.sizeOff
    endRet dst

open AllocBuildM Perceus in
/-- Check indices before making a copy. An out-of-range set still consumes
    the supplied value. A swap transfers slots without changing their RCs. -/
def arrayUpdateFunc (swap : Bool) : SinterFunc :=
  buildProc (if swap then "mach_array_swap" else "mach_array_set") 3 do
    let entry ← reserveBlock [.i64,.i64,.i64]
    let update ← reserveBlock []
    let slow ← reserveBlock
    let fast ← reserveBlock
    let finish ← reserveBlock
    let skip ← reserveBlock []
    enterBlock entry
    let a := entry.params[0]!
    let i := entry.params[1]!
    let x := entry.params[2]!
    let n ← load64 0 a ArrayLayout.sizeOff
    let valid ← cmp .ult i n
    let ok ← if swap then do alu .and64 valid (← cmp .ult x n) else pure valid
    endBrCond ok update [] skip []
    enterBlock update
    let dst ← callI64 ArrayLayout.prepare [a, ← constI64 0]
    let pi ← alu .add64 dst (← aluI .shl64 i 3)
    let old ← load64 0 pi ArrayLayout.dataOff
    let pj ← if swap then do alu .add64 dst (← aluI .shl64 x 3) else pure pi
    let other ← if swap then load64 0 pj ArrayLayout.dataOff else pure x
    endBrCond (← acquire 0 (← constI64 0) offGcPhase) slow [] fast []
    enterBlock slow
    if swap then
      let _ ← callI64 procBarrierIdx [← aluI .add64 pj ArrayLayout.dataOff,old]
      pure ()
    let _ ← callI64 procBarrierIdx [← aluI .add64 pi ArrayLayout.dataOff,other]
    endBr finish []
    enterBlock fast
    if swap then store64 0 pj old ArrayLayout.dataOff
    store64 0 pi other ArrayLayout.dataOff
    endBr finish []
    enterBlock finish
    if !swap then
      let _ ← callI64 procDropLazyIdx [old]
      pure ()
    endRet dst
    enterBlock skip
    if !swap then
      let _ ← callI64 procDropLazyIdx [x]
      pure ()
    endRet a

open AllocBuildM Perceus in
def arrayReplicateFunc : SinterFunc :=
  buildProc "mach_array_replicate" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let loop ← reserveBlock [.i64]
    let fill ← reserveBlock []
    let done ← reserveBlock []
    enterBlock entry
    let n := entry.params[0]!
    let v := entry.params[1]!
    let a ← callI64 ArrayLayout.alloc [n]
    endBr loop [← constI64 0]
    enterBlock loop
    obs 120
    let i := loop.params[0]!
    endBrCond (← cmp .ult i n) fill [] done []
    enterBlock fill
    let _ ← callI64 procDupIdx [v]
    store64 0 (← alu .add64 a (← aluI .shl64 i 3)) v ArrayLayout.dataOff
    endBr loop [← aluI .add64 i 1]
    enterBlock done
    let _ ← callI64 procDropLazyIdx [v]
    store64 0 a n ArrayLayout.sizeOff
    endRet a

open AllocBuildM Perceus in
def arrayGetFunc : SinterFunc :=
  buildProc "mach_array_get" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let read ← reserveBlock []
    let invalid ← reserveBlock []
    enterBlock entry
    let a := entry.params[0]!
    let i := entry.params[1]!
    endBrCond (← cmp .ult i (← load64 0 a ArrayLayout.sizeOff)) read [] invalid []
    enterBlock read
    endRet (← load64 0 (← alu .add64 a (← aluI .shl64 i 3)) ArrayLayout.dataOff)
    enterBlock invalid
    endTrap 11

namespace Packed
open AllocBuildM Perceus

private def byteAt (p i : VReg) : AllocBuildM VReg := do
  let a ← alu .add64 p i
  let d ← freshReg .i64
  emit (.sliceLoad .w8 true d 0 a (← peekLiveTok) ArrayLayout.dataOff)
  return d

private def put (p i v : VReg) : AllocBuildM Unit := do
  let a ← alu .add64 p i
  let out ← freshReg .tok
  emit (.sliceStore .w8 out 0 a v (← peekLiveTok) ArrayLayout.dataOff)
  setLiveTok out

private def size (a : VReg) := load64 0 a ArrayLayout.sizeOff
private def resize (a n : VReg) := store64 0 a n ArrayLayout.sizeOff
private def smaller (x y : VReg) : AllocBuildM VReg := do sel (← cmp .ult x y) x y
private def larger (x y : VReg) : AllocBuildM VReg := do sel (← cmp .ugt x y) x y
private def invoke (op : ByteOp) := callI64 op.idx
private def tagged (v : VReg) : AllocBuildM VReg := do aluI .or64 (← aluI .shl64 v 1) 1

private def proc (name : String) (op : ByteOp) (body : List VReg → AllocBuildM Unit) : SinterFunc :=
  let arity := op.abi.2.length
  buildProc ("mach_" ++ name) arity.toUInt8 do
    let entry ← reserveBlock (List.replicate arity .i64)
    enterBlock entry
    body entry.params

/-- Physical storage is rounded once, in words. Segment metadata continues
    to use words for recycling. The object itself always counts bytes. -/
def allocFunc := proc "bytes_alloc" .reserve fun xs => do
  let cap := xs[0]!
  let fail ← reserveBlock
  let ok ← reserveBlock
  endBrCond (← cmp .ule cap (← constI64 0x7fffffffffffffff)) ok [] fail []
  enterBlock fail
  endTrap 10
  enterBlock ok
  let words ← aluI .lshr64 (← aluI .add64 cap 7) 3
  let out ← callI64 ArrayLayout.alloc [words]
  store64 0 out (← constI64 (packObjHdr 1 byteArrayTag 0))
  store64 0 out cap ArrayLayout.capOff
  endRet out

private def each (n : VReg) (body : VReg → AllocBuildM Unit) : AllocBuildM Unit := do
  let loop ← reserveBlock [.i64]
  let step ← reserveBlock
  let done ← reserveBlock
  endBr loop [← constI64 0]
  enterBlock loop
  obs 90
  let i := loop.params[0]!
  endBrCond (← cmp .ult i n) step [] done []
  enterBlock step
  body i
  endBr loop [← aluI .add64 i 1]
  enterBlock done

/-- Consume one reference. Zero-count tracing roots must also be cloned.
    Read only the initialized prefix. Its contents never own references. -/
def prepareFunc := buildProc "mach_bytes_prepare" 2 do
  let entry ← reserveBlock [.i64,.i64]
  let fast ← reserveBlock
  let clone ← reserveBlock
  enterBlock entry
  let a := entry.params[0]!
  let need := entry.params[1]!
  let cap ← load64 0 a ArrayLayout.capOff
  let unique ← cmp .eq (← load64 0 a) (← constI64 1) true
  let fits ← cmp .ule need cap
  endBrCond (← alu .and64 unique fits) fast [] clone []
  enterBlock fast
  endRet a
  enterBlock clone
  let n ← size a
  let grown ← larger need (← larger (← aluI .shl64 cap 1) (← constI64 8))
  let out ← invoke .reserve [← sel fits cap grown]
  resize out n
  each n fun i => do put out i (← byteAt a i)
  let free ← reserveBlock
  let drop ← reserveBlock
  endBrCond unique free [] drop []
  enterBlock free
  let _ ← callI64 procFreeShellIdx [a]
  endRet out
  enterBlock drop
  let _ ← callI64 procDropLazyIdx [a]
  endRet out

def pushFunc := proc "bytes_push" .push fun xs => do
  let n ← size xs[0]!
  let stop ← aluI .add64 n 1
  let out ← callI64 ByteOp.prepare [xs[0]!,stop]
  put out n xs[1]!
  resize out stop
  endRet out

def indexFunc (write : Bool) := proc (if write then "bytes_set" else "bytes_get")
    (if write then .set else .get) fun xs => do
  let a := xs[0]!
  let i := xs[1]!
  let n ← size a
  let fail ← reserveBlock
  let ok ← reserveBlock
  endBrCond (← cmp .ult i n) ok [] fail []
  enterBlock fail
  endTrap 11
  enterBlock ok
  if write then
    let out ← callI64 ByteOp.prepare [a,n]
    put out i xs[2]!
    endRet out
  else endRet (← byteAt a i)

def convertFunc (pack : Bool) := proc (if pack then "bytes_pack" else "bytes_unpack")
    (if pack then .pack else .unpack) fun xs => do
  let a := xs[0]!
  let n ← size a
  let out ← callI64 (if pack then ByteOp.reserve.idx else ArrayLayout.alloc) [n]
  each n fun i => do
    let off ← aluI .shl64 i 3
    if pack then
      let v ← load64 0 (← alu .add64 a off) ArrayLayout.dataOff
      put out i (← aluI .lshr64 v 1)
    else
      store64 0 (← alu .add64 out off) (← tagged (← byteAt a i)) ArrayLayout.dataOff
  resize out n
  endRet out

/-- Clamp each offset independently, as in Array.extract. For a self-copy
    the source borrow holds another reference throughout preparation. -/
def copyFunc := proc "bytes_copy" .copy fun xs => do
  let dst := xs[0]!
  let src := xs[1]!
  let ns ← size src
  let nd ← size dst
  let s ← smaller ns xs[2]!
  let d ← smaller nd xs[3]!
  let count ← smaller xs[4]! (← alu .sub64 ns s)
  let stop ← larger nd (← alu .add64 d count)
  let out ← callI64 ByteOp.prepare [dst,stop]
  each count fun i => do
    put out (← alu .add64 d i) (← byteAt src (← alu .add64 s i))
  resize out stop
  endRet out

def extractFunc := proc "bytes_extract" .extract fun xs => do
  let s ← smaller xs[1]! (← size xs[0]!)
  let stop ← smaller xs[2]! (← size xs[0]!)
  let n ← alu .sub64 (← larger s stop) s
  let out ← invoke .reserve [n]
  each n fun i => do put out i (← byteAt xs[0]! (← alu .add64 s i))
  resize out n
  endRet out

def appendFunc := proc "bytes_append" .append fun xs => do
  endRet (← invoke .copy [xs[0]!,xs[1]!,← constI64 0,← size xs[0]!,← size xs[1]!])

def equalFunc := proc "bytes_equal" .equal fun xs => do
  let n ← size xs[0]!
  let loop ← reserveBlock [.i64]
  let step ← reserveBlock
  let no ← reserveBlock
  let yes ← reserveBlock
  endBrCond (← cmp .eq n (← size xs[1]!)) loop [← constI64 0] no []
  enterBlock loop
  obs 95
  let i := loop.params[0]!
  endBrCond (← cmp .ult i n) step [] yes []
  enterBlock step
  let eq ← cmp .eq (← byteAt xs[0]! i) (← byteAt xs[1]! i)
  endBrCond eq loop [← aluI .add64 i 1] no []
  enterBlock no
  endRet (← constI64 0)
  enterBlock yes
  endRet (← constI64 1)

private def scalarValid (v : VReg) : AllocBuildM VReg := do
  let lo ← cmp .ult v (← constI64 0xd800)
  let hi ← cmp .uge v (← constI64 0xe000)
  alu .and64 (← alu .or64 lo hi) (← cmp .ule v (← constI64 0x10ffff))

def charFunc := proc "char_of_nat" .charOfNat fun xs => do
  endRet (← sel (← scalarValid xs[0]!) xs[0]! (← constI64 0))

def pushCharFunc := proc "string_push" .pushChar fun xs => do
  let c := xs[1]!
  let n ← size xs[0]!
  let a ← cmp .ult c (← constI64 128)
  let b ← cmp .ult c (← constI64 2048)
  let d ← cmp .ult c (← constI64 65536)
  let width ← sel a (← constI64 1) (← sel b (← constI64 2) (← sel d (← constI64 3) (← constI64 4)))
  let stop ← alu .add64 n width
  let out ← callI64 ByteOp.prepare [xs[0]!,stop]
  let lead ← sel b (← constI64 192) (← sel d (← constI64 224) (← constI64 240))
  let shift ← alu .mul64 (← aluI .sub64 width 1) (← constI64 6)
  put out n (← sel a c (← alu .or64 lead (← alu .lshr64 c shift)))
  each (← aluI .sub64 width 1) fun i => do
    let v ← alu .lshr64 c (← alu .mul64 i (← constI64 6))
    put out (← alu .sub64 (← aluI .sub64 stop 1) i) (← aluI .or64 (← aluI .and64 v 63) 128)
  resize out stop
  endRet out

/-- A cons cell stores two tagged generic fields. The head in an Array
    element slot remains live after the source list is released. -/
def fromListFunc (chars : Bool) := proc (if chars then "string_mk" else "list_array")
    (if chars then .ofList else .listArray) fun xs => do
  let loop ← reserveBlock [.i64,.i64]
  let step ← reserveBlock
  let done ← reserveBlock
  let start ← callI64 (if chars then ByteOp.reserve.idx else ArrayLayout.alloc) [← constI64 0]
  endBr loop [xs[0]!,start]
  enterBlock loop
  obs 91
  let node := loop.params[0]!
  let acc := loop.params[1]!
  endBrCond (← aluI .and64 node 1) done [] step []
  enterBlock step
  let hd ← load64 0 node 8
  let next ← if chars then do invoke .pushChar [acc,← aluI .lshr64 hd 1]
    else do callI64 ArrayLayout.push [acc,← callI64 procDupIdx [hd]]
  endBr loop [← load64 0 node 16,next]
  enterBlock done
  endRet acc

private def cons (hd tl : VReg) : AllocBuildM VReg := do
  let cell ← callI64 procAllocIdx [← constI64 1,← constI64 2]
  store64 0 cell hd 8
  store64 0 cell tl 16
  return cell

def arrayListFunc := proc "array_list" .arrayList fun xs => do
  let loop ← reserveBlock [.i64,.i64]
  let step ← reserveBlock
  let done ← reserveBlock
  endBr loop [← size xs[0]!,← constI64 1]
  enterBlock loop
  obs 92
  let i := loop.params[0]!
  let acc := loop.params[1]!
  endBrCond i step [] done []
  enterBlock step
  let prev ← aluI .sub64 i 1
  let hd ← callI64 ArrayLayout.get [xs[0]!,prev]
  endBr loop [prev,← cons (← callI64 procDupIdx [hd]) acc]
  enterBlock done
  endRet acc

/-- Walk UTF-8 backwards so that constructing a list needs no reversal.
    Reject lone or excess continuations, overlong encodings, surrogates
    and code points outside the Unicode range. -/
def decodeFunc (op : ByteOp) := proc (if op == .toList then "string_list"
    else if op == .length then "string_length" else "utf8_valid") op fun xs => do
  let loop ← reserveBlock [.i64,.i64,.i64,.i64]
  let read ← reserveBlock
  let cont ← reserveBlock
  let lead ← reserveBlock
  let accept ← reserveBlock
  let finish ← reserveBlock
  let fail ← reserveBlock
  let done ← reserveBlock
  let z ← constI64 0
  let one ← constI64 1
  endBr loop [← size xs[0]!,if op == .toList then one else z,z,z]
  enterBlock loop
  obs 93
  let i := loop.params[0]!
  let acc := loop.params[1]!
  let bits := loop.params[2]!
  let shift := loop.params[3]!
  endBrCond i read [] finish []
  enterBlock read
  let prev ← aluI .sub64 i 1
  let b ← byteAt xs[0]! prev
  endBrCond (← cmp .eq (← aluI .and64 b 192) (← constI64 128)) cont [] lead []
  enterBlock cont
  let more ← alu .or64 bits (← alu .shl64 (← aluI .and64 b 63) shift)
  endBrCond (← cmp .ult shift (← constI64 18)) loop [prev,acc,more,← aluI .add64 shift 6] fail []
  enterBlock lead
  let ascii ← cmp .ult b (← constI64 128)
  let two ← cmp .ult b (← constI64 224)
  let three ← cmp .ult b (← constI64 240)
  let expected ← sel ascii z (← sel two (← constI64 6) (← sel three (← constI64 12) (← constI64 18)))
  let minVal ← sel ascii z (← sel two (← constI64 128) (← sel three (← constI64 2048) (← constI64 65536)))
  let mask ← sel ascii (← constI64 127) (← sel two (← constI64 31) (← sel three (← constI64 15) (← constI64 7)))
  let c ← alu .or64 bits (← alu .shl64 (← alu .and64 b mask) shift)
  let ok ← alu .and64 (← cmp .eq expected shift) (← cmp .ule b (← constI64 244))
  let valid ← alu .and64 (← cmp .uge c minVal) (← scalarValid c)
  endBrCond (← alu .and64 ok valid) accept [] fail []
  enterBlock accept
  let next ← if op == .toList then do cons (← tagged c) acc else aluI .add64 acc 1
  endBr loop [prev,next,z,z]
  enterBlock finish
  endBrCond shift fail [] done []
  enterBlock fail
  if op == .valid then endRet z else endTrap 11
  enterBlock done
  endRet (if op == .valid then one else acc)

def reprFunc := proc "nat_repr" .reprNat fun xs => do
  let loop ← reserveBlock [.i64,.i64]
  let done ← reserveBlock
  let ten ← constI64 10
  let tmp ← invoke .reserve [← constI64 20]
  endBr loop [xs[0]!,← constI64 20]
  enterBlock loop
  obs 94
  let n := loop.params[0]!
  let pos ← aluI .sub64 loop.params[1]! 1
  let q ← alu .udiv64 n ten
  put tmp pos (← aluI .add64 (← alu .sub64 n (← alu .mul64 q ten)) 48)
  endBrCond q loop [q,pos] done []
  enterBlock done
  let len ← alu .sub64 (← constI64 20) pos
  each len fun i => do put tmp i (← byteAt tmp (← alu .add64 pos i))
  resize tmp len
  endRet tmp

def funcs : Array SinterFunc :=
  #[allocFunc, pushFunc, indexFunc false, indexFunc true, convertFunc true,
    convertFunc false, copyFunc, extractFunc, appendFunc, equalFunc, charFunc,
    pushCharFunc, fromListFunc true, decodeFunc .toList, decodeFunc .length,
    reprFunc, decodeFunc .valid, fromListFunc false, arrayListFunc, prepareFunc]

end Packed

/-- Preserve both the seven core indices and the array ABI. -/
def coreRuntimeFuncs : Array SinterFunc :=
  #[allocObjFunc, dupValFunc, dropLazyFunc, resetObjFunc, reuseOrAllocFunc,
    freeShellFunc, drainDropsFunc]

/-- Closed allocator and collector prefix for small kernel execution witnesses. -/
def allocatorRuntime : Array SinterFunc := coreRuntimeFuncs ++
  #[arrayAllocFunc, arrayPrepareFunc, arrayPushFunc, arrayUpdateFunc false,
    arrayUpdateFunc true, arrayReplicateFunc, arrayGetFunc, promoteSharedRc0Func,
    sweepSegmentFunc, effectPerform1ShotFunc, domainChannelTransferFunc,
    takeSpanFunc, poolSpanFunc, satbLogFunc, satbWriteBarrierFunc, shadeFunc, markStepFunc,
    scanRootsFunc, handshakeTickFunc, scanOwnedFieldsFunc, scanLogFunc, localFreeShellFunc, drainRemoteFunc, returnPoolFunc]

def runtimeFuncs : Array SinterFunc := allocatorRuntime ++ BigNat.SSA.funcs ++ Packed.funcs

open AllocBuildM in
/-- The process port is only linked in a Linux executable. Its unlinked
    semantics reject calls, including accidental use from an interpreter. -/
def processRuntime : Array SinterFunc := runtimeFuncs.push <|
  buildProc "mach_process" 3 do
    let entry ← reserveBlock [.i64,.i64,.i64]
    enterBlock entry
    endTrap 13

def runtimeExports : List (String × Nat) :=
  runtimeFuncs.toList.zipIdx.map fun (f,i) => (f.name,i)

/-- Standalone `SinterModule` for the Zero-C allocator runtime (`entryFunc = 6`: `mach_drain_drops`). -/
def allocatorModule : SinterModule :=
  { funcs := runtimeFuncs, entryFunc := procDrainDropsIdx }

/-- Construct fresh power-of-two `Arena 0` (heap + control block) and `Arena 1` (lazy drop worklist)
    with `Arena0[0] = 128` (`bumpPtr`), `Arena0[8] = heapBytesPow2` (`heapLimit`), and 16-byte SFI
    guard tails so `ArenaView.wf = true` holds on both arenas. -/
def mkFreshHeapArenas (heapBytesPow2 : Nat := 4096) (workBytesPow2 : Nat := 1024) : Array ArenaView :=
  let b0 := ByteArray.mk { toList := List.replicate (heapBytesPow2 + 16) 0 }
  let b0 := baWriteU64LE b0 offBumpPtr.toNat heapDataStart
  let b0 := baWriteU64LE b0 offHeapLimit.toNat heapBytesPow2.toUInt64
  let b1 := ByteArray.mk { toList := List.replicate (workBytesPow2 + 16) 0 }
  #[{ basePtr        := 0x100000
      maskPow2Minus1 := (heapBytesPow2 - 1).toUInt64
      byteLen        := heapBytesPow2.toUInt64
      bytes          := b0 },
    { basePtr        := 0x200000
      maskPow2Minus1 := (workBytesPow2 - 1).toUInt64
      byteLen        := workBytesPow2.toUInt64
      bytes          := b1 }]

set_option maxRecDepth 65536 in
/-- Both default allocator arenas (`4096 B` heap + `1024 B` worklist) satisfy `ArenaView.wf = true`. -/
theorem mkFreshHeapArenas_wf :
    (mkFreshHeapArenas)[0]!.wf = true ∧ (mkFreshHeapArenas)[1]!.wf = true :=
  ⟨rfl, rfl⟩

#trjitt_verify_axioms mkFreshHeapArenas_wf

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 131072 in
/-- Full SSA dominance, `WireQty.one` linear arena-token discipline, and coarse `ObservePt`
    loop-back-edge slack verification for all runtime procedures in `allocatorModule`. -/
theorem allocatorModule_wf :
    checkModuleWf allocatorModule = true := by decide +kernel

#trjitt_verify_axioms allocatorModule_wf

/-! ## Packed RC and scanning contracts -/

/-- Interpret the two ALU instructions emitted by scanBound. -/
def scanLimit (hdr : UInt64) : UInt64 :=
  ((evalAlu .lshr64 hdr 48).bind fun pair => evalAlu .and64 pair 255).getD 0

theorem scanLimit_exact (hdr : UInt64) :
    (scanLimit hdr).toNat = (unpackHdrNumScanFields hdr).toNat := by
  have low (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
  have pair (x : Nat) : x &&& 65535 = x % 65536 := Nat.and_two_pow_sub_one_eq_mod x 16
  change ((hdr >>> 48) &&& 255).toNat = ((((hdr >>> 48) &&& 65535).toUInt16).toUInt8).toNat
  rw [UInt64.toNat_and, UInt16.toNat_toUInt8, UInt64.toNat_toUInt16, UInt64.toNat_and,
      show (255 : UInt64).toNat = 255 from rfl, show (65535 : UInt64).toNat = 65535 from rfl,
      low, pair]
  omega

/-- The load and recursive drop are dominated by this unsigned comparison.
    Any index in the scalar suffix fails, independent of contents. -/
theorem scan_guard_excludes_raw (rc : UInt32) (tag : UInt16) (scan raw : UInt8) (i : UInt64) :
    evalCmp .ult false i (scanLimit (packSplitHdr rc tag scan raw)) = 1 ↔ i.toNat < scan.toNat := by
  have bound := scanLimit_exact (packSplitHdr rc tag scan raw)
  rw [(unpack_packHdr rc tag scan raw).2.2.1] at bound
  simp [evalCmp, UInt64.lt_iff_toNat_lt, bound]

/-- A consumer can record addresses, enqueue or decrement. Neither reads
    nor state transitions depend on even one word of the raw suffix. -/
theorem scan_prefix_only {α : Type} (consume : α → UInt64 → α) (init : α)
    (rc : UInt32) (tag : UInt16) (fields tail : List UInt64)
    (scan raw : UInt8) (len : fields.length = scan.toNat) :
    ((fields ++ tail).take (scanLimit (packSplitHdr rc tag scan raw)).toNat).foldl consume init =
      fields.foldl consume init := by
  rw [scanLimit_exact, (unpack_packHdr rc tag scan raw).2.2.1, ← len, List.take_left]

#trjitt_verify_axioms scanLimit_exact
#trjitt_verify_axioms scan_guard_excludes_raw
#trjitt_verify_axioms scan_prefix_only

/-! ## 4. Reference slab model

This model tracks logical blocks, ownership and the drain budget. Its
bump and free-entry placement is independent of physical segment addresses.
The executable segment witnesses below check the packed procedures. -/

/-- Lifecycle state of an allocated slab block inside `[128, bumpPtr)`. -/
inductive BlockKind where
  | live       (rc : Nat) (tag : UInt16) (children : List Nat)
  | queuedDrop (tag : UInt16) (children : List Nat)
  | reuseSlot
  | freeEntry
  deriving DecidableEq, Repr, Inhabited

/-- Physical byte footprint of an `nfields` block (`(max 1 nfields + 1) * 8 ≥ 16` bytes, 8-B aligned). -/
def slabBlockBytes (nfields : Nat) : Nat :=
  ((if nfields == 0 then 1 else nfields) + 1) * 8

theorem slabBlockBytes_ge_16 (nfields : Nat) : 16 ≤ slabBlockBytes nfields := by
  unfold slabBlockBytes
  by_cases h : nfields == 0
  · simp [h]
  · have hne : nfields ≠ 0 := fun h0 => h (beq_iff_eq.mpr h0)
    simp [h]
    omega

theorem slabBlockBytes_mod_8 (nfields : Nat) : slabBlockBytes nfields % 8 = 0 := by
  unfold slabBlockBytes
  omega

/-- Logical size classes in the reference slab. -/
def sizeClassOf (nfields : Nat) : Nat :=
  if 1 ≤ nfields ∧ nfields ≤ 8 then nfields - 1 else 8

/-- One physical block carved from `Arena 0` `[128, bumpPtr)`. -/
structure SlabBlock where
  addr    : Nat
  nfields : Nat
  kind    : BlockKind
  deriving DecidableEq, Repr, Inhabited

namespace SlabBlock

def byteSize (b : SlabBlock) : Nat :=
  slabBlockBytes b.nfields

def endAddr (b : SlabBlock) : Nat :=
  b.addr + b.byteSize

def isLive (b : SlabBlock) : Bool :=
  match b.kind with
  | .live rc _ _ => decide (1 ≤ rc)
  | _ => false

def childrenOf (b : SlabBlock) : List Nat :=
  match b.kind with
  | .live _ _ chs     => chs
  | .queuedDrop _ chs => chs
  | .reuseSlot        => []
  | .freeEntry        => []

theorem byteSize_ge_16 (b : SlabBlock) : 16 ≤ b.byteSize :=
  slabBlockBytes_ge_16 b.nfields

theorem byteSize_mod_8 (b : SlabBlock) : b.byteSize % 8 = 0 :=
  slabBlockBytes_mod_8 b.nfields

theorem addr_lt_endAddr (b : SlabBlock) : b.addr < b.endAddr := by
  have h16 := b.byteSize_ge_16
  unfold endAddr
  omega

end SlabBlock

/-- Half-open byte-interval non-overlap predicate `[a1, a1 + s1) ∩ [a2, a2 + s2) = ∅`. -/
def DisjointRange (a1 s1 a2 s2 : Nat) : Prop :=
  a1 + s1 ≤ a2 ∨ a2 + s2 ≤ a1

def disjointRangeBool (b1 b2 : SlabBlock) : Bool :=
  decide (b1.endAddr ≤ b2.addr ∨ b2.endAddr ≤ b1.addr)

def blockInBoundsBool (bumpPtr : Nat) (b : SlabBlock) : Bool :=
  decide (128 ≤ b.addr) && decide (b.addr % 8 = 0) && decide (b.endAddr ≤ bumpPtr)

def allDisjointFrom (b : SlabBlock) : List SlabBlock → Bool
  | [] => true
  | x :: xs => disjointRangeBool b x && allDisjointFrom b xs

def pairwiseDisjointBlocks : List SlabBlock → Bool
  | [] => true
  | b :: bs => allDisjointFrom b bs && pairwiseDisjointBlocks bs

def allBlocksInBounds (bumpPtr : Nat) : List SlabBlock → Bool
  | [] => true
  | b :: bs => blockInBoundsBool bumpPtr b && allBlocksInBounds bumpPtr bs

def findBlock? (addr : Nat) : List SlabBlock → Option SlabBlock
  | [] => none
  | b :: bs => if b.addr == addr then some b else findBlock? addr bs

def setBlockKind (addr : Nat) (k : BlockKind) : List SlabBlock → List SlabBlock
  | [] => []
  | b :: bs =>
    if b.addr == addr then { b with kind := k } :: bs
    else b :: setBlockKind addr k bs

def nodupAddrs : List Nat → Bool
  | [] => true
  | a :: as => !as.contains a && nodupAddrs as

def freeEntryValid (blocks : List SlabBlock) (cls addr : Nat) : Bool :=
  match findBlock? addr blocks with
  | some b =>
    (b.kind == .freeEntry) &&
    (cls == sizeClassOf b.nfields) &&
    (if cls < 8 then b.nfields == cls + 1 else true)
  | none => false

def allFreeEntriesValid (blocks : List SlabBlock) : List (Nat × Nat) → Bool
  | [] => true
  | (cls, addr) :: rest =>
    freeEntryValid blocks cls addr && allFreeEntriesValid blocks rest

def popFreeClass (cls : Nat) : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => none
  | (c, a) :: rest =>
    if c == cls then some (a, rest)
    else
      match popFreeClass cls rest with
      | some (found, rest') => some (found, (c, a) :: rest')
      | none => none

/-- Pure specification state of the Zero-C Size-Class Slab & Bounded-Budget Lazy-Drop Allocator. -/
structure SlabModel where
  bumpPtr     : Nat := 128
  heapLimit   : Nat := 4096
  blocks      : List SlabBlock := []
  freeEntries : List (Nat × Nat) := []
  worklist    : List Nat := []
  allocCount  : Nat := 0
  reuseCount  : Nat := 0
  dropSteps   : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Per-size-class LIFO free list view of the reference model. -/
def SlabModel.freeListFor (s : SlabModel) (nfields : Nat) : List Nat :=
  let cls := sizeClassOf nfields
  (s.freeEntries.filter (fun p => p.1 == cls)).map Prod.snd

/-- Executable slab spatial-confinement, pairwise `DisjointRange`, and live/free partition checker. -/
def checkSlabDisjoint (s : SlabModel) : Bool :=
  decide (128 ≤ s.bumpPtr) &&
  decide (s.bumpPtr % 8 = 0) &&
  decide (s.bumpPtr ≤ s.heapLimit) &&
  allBlocksInBounds s.bumpPtr s.blocks &&
  pairwiseDisjointBlocks s.blocks &&
  nodupAddrs (s.freeEntries.map Prod.snd) &&
  allFreeEntriesValid s.blocks s.freeEntries

/-- Count distinct live heap nodes (`rc ≥ 1`) by structural recursion. -/
def countLiveBlocks : List SlabBlock → Nat
  | [] => 0
  | b :: bs => (if b.isLive then 1 else 0) + countLiveBlocks bs

/-- Number of distinct live heap blocks (`rc ≥ 1`) in `s`. -/
def SlabModel.liveUniqueNodes (s : SlabModel) : Nat :=
  countLiveBlocks s.blocks

/-- Global termination potential `2 * liveUniqueNodes + worklist.length`. -/
def drainMeasure (s : SlabModel) : Nat :=
  2 * s.liveUniqueNodes + s.worklist.length

/-- Reference slab transition corresponding to `proc 5` (`mach_free_shell`): transitions an active non-free block at
    `addr` into `.freeEntry` and pushes `(sizeClassOf b.nfields, addr)` onto `freeEntries`. -/
def freeShellSpec (s : SlabModel) (addr : Nat) : SlabModel :=
  if addr < 128 || addr % 2 != 0 then s else
  match findBlock? addr s.blocks with
  | some b =>
    if b.kind == .freeEntry then s
    else
      let cls := sizeClassOf b.nfields
      { s with
        blocks      := setBlockKind addr .freeEntry s.blocks
        freeEntries := (cls, addr) :: s.freeEntries }
  | none => s

/-- Reference slab transition corresponding to `proc 2` (`mach_drop_lazy`):
    - unboxed / non-live: no-op,
    - `rc > 1`: decrements `rc` in place (`rc - 1`),
    - `rc == 1`: marks `.queuedDrop` (`rc = 0`) and pushes `addr` onto LIFO `worklist`. -/
def dropLazySpec (s : SlabModel) (val : Nat) : SlabModel :=
  if val < 128 || val % 2 != 0 then s else
  match findBlock? val s.blocks with
  | some b =>
    match b.kind with
    | .live rc tag chs =>
      if 1 < rc then
        { s with blocks := setBlockKind val (.live (rc - 1) tag chs) s.blocks }
      else if rc == 1 then
        { s with
          blocks   := setBlockKind val (.queuedDrop tag chs) s.blocks
          worklist := val :: s.worklist }
      else s
    | _ => s
  | none => s

/-- Reference slab transition corresponding to `proc 3` (`mach_reset_obj`):
    - `rc > 1`: decrements `rc` and returns `(s', none)`,
    - `rc == 1`: lazily drops all `children` via `dropLazySpec`, detaches `addr` into `.reuseSlot`,
      increments `reuseCount`, and returns `(s', some addr)`. -/
def resetSpec (s : SlabModel) (addr : Nat) : SlabModel × Option Nat :=
  if addr < 128 || addr % 2 != 0 then (s, none) else
  match findBlock? addr s.blocks with
  | some b =>
    match b.kind with
    | .live rc tag chs =>
      if 1 < rc then
        ({ s with blocks := setBlockKind addr (.live (rc - 1) tag chs) s.blocks }, none)
      else if rc == 1 then
        let sDetached := { s with
          blocks     := setBlockKind addr .reuseSlot s.blocks
          reuseCount := s.reuseCount + 1 }
        let sQueued := chs.foldl dropLazySpec sDetached
        (sQueued, some addr)
      else (s, none)
    | _ => (s, none)
  | none => (s, none)

/-- Reference slab transition corresponding to `proc 0` (`mach_alloc_obj`):
    Pops from uniform size-class free list `0..7` when `1 ≤ nfields ≤ 8` and non-empty; otherwise
    bump-allocates `(max 1 nfields + 1) * 8` bytes at `s.bumpPtr` within `s.heapLimit`. -/
def allocSpec (s : SlabModel) (tag : UInt16) (nfields : Nat) : Option (Nat × SlabModel) :=
  if _hSmall : 1 ≤ nfields ∧ nfields ≤ 8 then
    match popFreeClass (nfields - 1) s.freeEntries with
    | some (addr, free') =>
      some (addr, { s with
        blocks      := setBlockKind addr (.live 1 tag []) s.blocks
        freeEntries := free'
        allocCount  := s.allocCount + 1 })
    | none =>
      let bytes := slabBlockBytes nfields
      if nfields ≤ 0xFFFF ∧ s.bumpPtr + bytes ≤ s.heapLimit then
        let addr := s.bumpPtr
        let blk : SlabBlock := { addr, nfields, kind := .live 1 tag [] }
        some (addr, { s with
          bumpPtr    := s.bumpPtr + bytes
          blocks     := blk :: s.blocks
          allocCount := s.allocCount + 1 })
      else none
  else
    let bytes := slabBlockBytes nfields
    if nfields ≤ 0xFFFF ∧ s.bumpPtr + bytes ≤ s.heapLimit then
      let addr := s.bumpPtr
      let blk : SlabBlock := { addr, nfields, kind := .live 1 tag [] }
      some (addr, { s with
        bumpPtr    := s.bumpPtr + bytes
        blocks     := blk :: s.blocks
        allocCount := s.allocCount + 1 })
    else none

/-- Reference slab transition corresponding to `proc 4` (`mach_reuse_or_alloc`):
    Reuses `.reuseSlot` at `tok` in place (`0` increment to `allocCount`!) when `b.nfields == nfields`,
    or frees a mismatched `.reuseSlot` via `freeShellSpec` and delegates to `allocSpec`. -/
def reuseOrAllocSpec (s : SlabModel) (reuseTok? : Option Nat) (tag : UInt16) (nfields : Nat) :
    Option (Nat × SlabModel) :=
  match reuseTok? with
  | none => allocSpec s tag nfields
  | some addr =>
    if addr < 128 || addr % 2 != 0 then
      allocSpec s tag nfields
    else
      match findBlock? addr s.blocks with
      | some b =>
        if b.kind == .reuseSlot && b.nfields == nfields then
          some (addr, { s with blocks := setBlockKind addr (.live 1 tag []) s.blocks })
        else if b.kind == .reuseSlot then
          allocSpec (freeShellSpec s addr) tag nfields
        else
          allocSpec s tag nfields
      | none => allocSpec s tag nfields

/-- Single step of `proc 6` (`mach_drain_drops`): pops one node from `s.worklist`, lazily drops its
    children via `dropLazySpec`, recycles its shell via `freeShellSpec`, and increments `dropSteps`. -/
def drainDropsStepSpec (s : SlabModel) : Option SlabModel :=
  match s.worklist with
  | [] => none
  | ptr :: rest =>
    let children :=
      match findBlock? ptr s.blocks with
      | some b => b.childrenOf
      | none   => []
    let sPopped  := { s with worklist := rest }
    let sDropped := children.foldl dropLazySpec sPopped
    let sFreed   := freeShellSpec sDropped ptr
    some { sFreed with dropSteps := sFreed.dropSteps + 1 }

/-- Bounded-budget lazy drop drain specification (`proc 6`), returning `(stepsDone, finalSlab)`. -/
def drainDropsSpec : Nat → SlabModel → Nat × SlabModel
  | 0, s => (0, s)
  | budget + 1, s =>
    match drainDropsStepSpec s with
    | none => (0, s)
    | some s' =>
      let (remSteps, sFinal) := drainDropsSpec budget s'
      (remSteps + 1, sFinal)

/-! ## 5. Bounded-Budget Cap & Strict Potential Decrease Proofs -/

/-- Inhabited 3-node chain slab state used to witness `drainDropsSpec` budget preemption & measure drop. -/
def sampleChainSlab : SlabModel :=
  { bumpPtr   := 200
    heapLimit := 4096
    blocks    := [
      { addr := 176, nfields := 2, kind := .queuedDrop 3 [152] },
      { addr := 152, nfields := 2, kind := .live 1 2 [128] },
      { addr := 128, nfields := 2, kind := .live 1 1 [] }
    ]
    worklist  := [176] }

/-- Concrete inhabited witness before `drainDropsSpec_steps_le_maxSteps` & `drainDropsSpec_measure_decreases`:
    Draining `sampleChainSlab` (`drainMeasure = 2*2 + 1 = 5`) with `maxSteps = 2` executes exactly
    `2` steps (`2 ≤ 2`), leaving `[128]` on `worklist` and strictly dropping `drainMeasure`
    `5 → 4 → 3 → 1`! -/
theorem sampleChainSlab_drain_witness :
    let (steps2, sAfter2) := drainDropsSpec 2 sampleChainSlab
    checkSlabDisjoint sampleChainSlab == true &&
    drainMeasure sampleChainSlab == 5 &&
    steps2 == 2 &&
    sAfter2.worklist == [128] &&
    drainMeasure sAfter2 == 1 &&
    checkSlabDisjoint sAfter2 == true := rfl

#trjitt_verify_axioms sampleChainSlab_drain_witness

/-- **Strict Frame-Budget Enforcement Theorem (`stepsDone ≤ maxSteps`):**
    For ALL budgets `maxSteps` and ALL initial heap/worklist states `s`, `drainDropsSpec` performs
    at most `maxSteps` worklist node reclamations. -/
theorem drainDropsSpec_steps_le_maxSteps (maxSteps : Nat) (s : SlabModel) :
    (drainDropsSpec maxSteps s).1 ≤ maxSteps := by
  induction maxSteps generalizing s with
  | zero =>
    simp [drainDropsSpec]
  | succ budget ih =>
    unfold drainDropsSpec
    cases drainDropsStepSpec s with
    | none =>
      dsimp only
      omega
    | some s' =>
      have h := ih s'
      dsimp only
      omega

#trjitt_verify_axioms drainDropsSpec_steps_le_maxSteps

private theorem countLiveBlocks_setBlockKind_nonLive (addr : Nat) (k : BlockKind)
    (hk : (SlabBlock.mk 0 0 k).isLive = false) (bs : List SlabBlock) :
    countLiveBlocks (setBlockKind addr k bs) ≤ countLiveBlocks bs := by
  induction bs with
  | nil => simp [setBlockKind, countLiveBlocks]
  | cons b rest ih =>
    unfold setBlockKind
    by_cases h : b.addr == addr
    · simp only [h, ↓reduceIte, countLiveBlocks]
      have hkl : ({ b with kind := k } : SlabBlock).isLive = false := hk
      simp only [hkl, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, countLiveBlocks]
      omega

private theorem countLiveBlocks_setBlockKind_of_find {addr : Nat} {bs : List SlabBlock} {b : SlabBlock}
    (k : BlockKind) (hfind : findBlock? addr bs = some b) :
    countLiveBlocks (setBlockKind addr k bs) + (if b.isLive then 1 else 0) =
      countLiveBlocks bs + (if ({ b with kind := k } : SlabBlock).isLive then 1 else 0) := by
  induction bs with
  | nil => nomatch hfind
  | cons x xs ih =>
    unfold findBlock? at hfind
    unfold setBlockKind
    by_cases hx : x.addr == addr
    · simp only [hx, ↓reduceIte] at hfind ⊢
      injection hfind with hxb
      subst hxb
      simp only [countLiveBlocks]
      omega
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hfind ⊢
      have hrec := ih hfind
      simp only [countLiveBlocks]
      omega

/-- `dropLazySpec` never increases `2 * liveUniqueNodes + worklist.length` (decreasing it by `1`
    whenever a unique `rc == 1` child is enqueued, and preserving it on scalars and `rc > 1` DAG nodes). -/
theorem dropLazySpec_measure_le (s : SlabModel) (val : Nat) :
    drainMeasure (dropLazySpec s val) ≤ drainMeasure s := by
  unfold dropLazySpec
  by_cases hskip : (val < 128 || val % 2 != 0) = true
  · rw [ite_eq_left hskip]
    exact Nat.le_refl _
  · rw [ite_eq_right hskip]
    cases hfind : findBlock? val s.blocks with
    | none => exact Nat.le_refl _
    | some b =>
      dsimp only
      cases hkind : b.kind with
      | queuedDrop _ _ | reuseSlot | freeEntry => exact Nat.le_refl _
      | live rc tag chs =>
        dsimp only
        by_cases hgt : 1 < rc
        · rw [ite_eq_left hgt]
          have hcnt := countLiveBlocks_setBlockKind_of_find (.live (rc - 1) tag chs) hfind
          have hbLive : b.isLive = true := by
            unfold SlabBlock.isLive; rw [hkind]; simp; omega
          have hkLive : ({ b with kind := .live (rc - 1) tag chs } : SlabBlock).isLive = true := by
            unfold SlabBlock.isLive; dsimp only; simp; omega
          rw [hbLive, hkLive] at hcnt
          simp only [↓reduceIte] at hcnt
          unfold drainMeasure SlabModel.liveUniqueNodes
          dsimp only
          omega
        · rw [ite_eq_right hgt]
          by_cases heq1 : (rc == 1) = true
          · rw [ite_eq_left heq1]
            have hrc1 : rc = 1 := beq_iff_eq.mp heq1
            have hcnt := countLiveBlocks_setBlockKind_of_find (.queuedDrop tag chs) hfind
            have hbLive : b.isLive = true := by
              unfold SlabBlock.isLive; rw [hkind, hrc1]; rfl
            have hkLive : ({ b with kind := .queuedDrop tag chs } : SlabBlock).isLive = false := rfl
            rw [hbLive, hkLive] at hcnt
            simp only [Bool.false_eq_true, ↓reduceIte] at hcnt
            unfold drainMeasure SlabModel.liveUniqueNodes
            dsimp only [List.length_cons]
            omega
          · rw [ite_eq_right heq1]
            exact Nat.le_refl _

private theorem foldl_dropLazySpec_measure_le (chs : List Nat) (s : SlabModel) :
    drainMeasure (chs.foldl dropLazySpec s) ≤ drainMeasure s := by
  induction chs generalizing s with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih (dropLazySpec s c)) (dropLazySpec_measure_le s c)

private theorem freeShellSpec_measure_le (s : SlabModel) (addr : Nat) :
    drainMeasure (freeShellSpec s addr) ≤ drainMeasure s := by
  unfold freeShellSpec
  by_cases hskip : (addr < 128 || addr % 2 != 0) = true
  · rw [ite_eq_left hskip]
    exact Nat.le_refl _
  · rw [ite_eq_right hskip]
    cases hfind : findBlock? addr s.blocks with
    | none => exact Nat.le_refl _
    | some b =>
      dsimp only
      by_cases hfree : (b.kind == .freeEntry) = true
      · rw [ite_eq_left hfree]
        exact Nat.le_refl _
      · rw [ite_eq_right hfree]
        have hcnt := countLiveBlocks_setBlockKind_nonLive addr .freeEntry rfl s.blocks
        unfold drainMeasure SlabModel.liveUniqueNodes
        dsimp only
        omega

/-- **Lazy-Drop Termination Potential Theorem (`2 * liveUniqueNodes + worklist.length`):**
    Every executed step of `drainDropsStepSpec` strictly decreases `2 * liveUniqueNodes + worklist.length`
    across ALL heap states (including arbitrary `nfields` fanout and shared `rc > 1` DAG nodes). -/
theorem drainDropsSpec_measure_decreases (s s' : SlabModel)
    (hstep : drainDropsStepSpec s = some s') :
    2 * s'.liveUniqueNodes + s'.worklist.length <
      2 * s.liveUniqueNodes + s.worklist.length := by
  change drainMeasure s' < drainMeasure s
  unfold drainDropsStepSpec at hstep
  cases hw : s.worklist with
  | nil => rw [hw] at hstep; nomatch hstep
  | cons ptr rest =>
    rw [hw] at hstep
    dsimp only at hstep
    injection hstep with hs'
    rw [← hs']
    let children := match findBlock? ptr s.blocks with | some b => b.childrenOf | none => []
    let sPopped : SlabModel := { s with worklist := rest }
    let sDropped := children.foldl dropLazySpec sPopped
    let sFreed := freeShellSpec sDropped ptr
    have hpop : drainMeasure sPopped + 1 = drainMeasure s := by
      unfold drainMeasure SlabModel.liveUniqueNodes
      simp [sPopped, hw]
      omega
    have hdrop : drainMeasure sDropped ≤ drainMeasure sPopped :=
      foldl_dropLazySpec_measure_le children sPopped
    have hfree : drainMeasure sFreed ≤ drainMeasure sDropped :=
      freeShellSpec_measure_le sDropped ptr
    have hfin : drainMeasure { sFreed with dropSteps := sFreed.dropSteps + 1 } = drainMeasure sFreed := rfl
    rw [hfin]
    omega

#trjitt_verify_axioms drainDropsSpec_measure_decreases

/-- Corollary: when `maxSteps ≥ drainMeasure s`, `drainDropsSpec` completely drains `worklist` to `[]`. -/
theorem drainDropsSpec_complete_of_measure_le (maxSteps : Nat) (s : SlabModel)
    (hcap : drainMeasure s ≤ maxSteps) :
    (drainDropsSpec maxSteps s).2.worklist = [] := by
  induction maxSteps generalizing s with
  | zero =>
    have hm0 : drainMeasure s = 0 := by omega
    unfold drainMeasure at hm0
    have hw0 : s.worklist.length = 0 := by omega
    cases hw : s.worklist with
    | nil => simp [drainDropsSpec, hw]
    | cons _ _ => rw [hw] at hw0; simp at hw0
  | succ budget ih =>
    unfold drainDropsSpec
    cases hstep : drainDropsStepSpec s with
    | none =>
      dsimp only
      unfold drainDropsStepSpec at hstep
      cases hw : s.worklist with
      | nil => rfl
      | cons _ _ => rw [hw] at hstep; nomatch hstep
    | some s' =>
      dsimp only
      have hlt : drainMeasure s' < drainMeasure s :=
        drainDropsSpec_measure_decreases s s' hstep
      exact ih s' (by omega)

#trjitt_verify_axioms drainDropsSpec_complete_of_measure_le

/-! ## 6. Slab Spatial Confinement, Pairwise `DisjointRange` & Free-List Conservation Proofs -/

private theorem findBlock?_setBlockKind_self (addr : Nat) (k : BlockKind) (bs : List SlabBlock) :
    findBlock? addr (setBlockKind addr k bs) =
      (findBlock? addr bs).map (fun b => { b with kind := k }) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold setBlockKind findBlock?
    by_cases h : b.addr == addr
    · simp [h]
    · simp [h, ih]

private theorem findBlock?_setBlockKind_ne {a addr : Nat} (hne : a ≠ addr)
    (k : BlockKind) (bs : List SlabBlock) :
    findBlock? a (setBlockKind addr k bs) = findBlock? a bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold setBlockKind findBlock?
    by_cases h : b.addr == addr
    · have hba : b.addr = addr := beq_iff_eq.mp h
      have hne' : (b.addr == a) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [h, hne']
    · by_cases ha : b.addr == a
      · simp [h, ha]
      · simp [h, ha, ih]

private theorem disjointRangeBool_setKind_right (x b : SlabBlock) (k : BlockKind) :
    disjointRangeBool x { b with kind := k } = disjointRangeBool x b := rfl

private theorem allDisjointFrom_setKind_left (b : SlabBlock) (k : BlockKind) (xs : List SlabBlock) :
    allDisjointFrom { b with kind := k } xs = allDisjointFrom b xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold allDisjointFrom
    rw [ih]
    rfl

private theorem allDisjointFrom_setBlockKind (x : SlabBlock) (addr : Nat) (k : BlockKind)
    (bs : List SlabBlock) :
    allDisjointFrom x (setBlockKind addr k bs) = allDisjointFrom x bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold setBlockKind
    by_cases h : b.addr == addr
    · simp [h, allDisjointFrom, disjointRangeBool_setKind_right]
    · simp [h, allDisjointFrom, ih]

private theorem pairwiseDisjointBlocks_setBlockKind (addr : Nat) (k : BlockKind)
    (bs : List SlabBlock) :
    pairwiseDisjointBlocks (setBlockKind addr k bs) = pairwiseDisjointBlocks bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold setBlockKind
    by_cases h : b.addr == addr
    · simp [h, pairwiseDisjointBlocks, allDisjointFrom_setKind_left]
    · simp [h, pairwiseDisjointBlocks, allDisjointFrom_setBlockKind, ih]

private theorem allBlocksInBounds_setBlockKind (bump addr : Nat) (k : BlockKind)
    (bs : List SlabBlock) :
    allBlocksInBounds bump (setBlockKind addr k bs) = allBlocksInBounds bump bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold setBlockKind
    by_cases h : b.addr == addr
    · simp only [h, ↓reduceIte, allBlocksInBounds, blockInBoundsBool, SlabBlock.endAddr, SlabBlock.byteSize]
      rfl
    · simp [h, allBlocksInBounds, ih]

private theorem allBlocksInBounds_mono {b1 b2 : Nat} (hle : b1 ≤ b2) (bs : List SlabBlock)
    (h : allBlocksInBounds b1 bs = true) :
    allBlocksInBounds b2 bs = true := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [allBlocksInBounds, blockInBoundsBool, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1, by omega⟩, ih h.2⟩

private theorem allDisjointFrom_of_inBounds (newBlk : SlabBlock) (bs : List SlabBlock)
    (hIn : allBlocksInBounds newBlk.addr bs = true) :
    allDisjointFrom newBlk bs = true := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [allBlocksInBounds, blockInBoundsBool, Bool.and_eq_true, decide_eq_true_eq] at hIn
    simp only [allDisjointFrom, disjointRangeBool, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Or.inr hIn.1.2, ih hIn.2⟩

private theorem findBlock?_addr_and_end_le {bump a : Nat} {bs : List SlabBlock} {b : SlabBlock}
    (hIn : allBlocksInBounds bump bs = true) (hfind : findBlock? a bs = some b) :
    b.addr = a ∧ b.endAddr ≤ bump := by
  induction bs with
  | nil => nomatch hfind
  | cons x xs ih =>
    simp only [allBlocksInBounds, blockInBoundsBool, Bool.and_eq_true, decide_eq_true_eq] at hIn
    unfold findBlock? at hfind
    by_cases hx : x.addr == a
    · simp only [hx, ↓reduceIte] at hfind
      injection hfind with hxb
      subst hxb
      exact ⟨beq_iff_eq.mp hx, hIn.1.2⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hfind
      exact ih hIn.2 hfind

private theorem allFreeEntriesValid_cons_newBlk (newBlk : SlabBlock) (bs : List SlabBlock)
    (entries : List (Nat × Nat))
    (hIn : allBlocksInBounds newBlk.addr bs = true)
    (hValid : allFreeEntriesValid bs entries = true) :
    allFreeEntriesValid (newBlk :: bs) entries = true := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨cls, a⟩
    simp only [allFreeEntriesValid, Bool.and_eq_true] at hValid ⊢
    refine ⟨?_, ih hValid.2⟩
    have hv := hValid.1
    unfold freeEntryValid at hv ⊢
    cases hf : findBlock? a bs with
    | none => rw [hf] at hv; nomatch hv
    | some b =>
      rw [hf] at hv
      obtain ⟨hba, hend⟩ := findBlock?_addr_and_end_le hIn hf
      have hlt : b.addr < b.endAddr := b.addr_lt_endAddr
      have hne : (newBlk.addr == a) = false := beq_eq_false_iff_ne.mpr (by omega)
      unfold findBlock?
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hf]
      exact hv

private theorem contains_false_of_nonFree {addr : Nat} {bs : List SlabBlock} {b : SlabBlock}
    (entries : List (Nat × Nat))
    (hValid : allFreeEntriesValid bs entries = true)
    (hfind : findBlock? addr bs = some b)
    (hnotFree : (b.kind == .freeEntry) = false) :
    (entries.map Prod.snd).contains addr = false := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨cls, a⟩
    simp only [allFreeEntriesValid, Bool.and_eq_true] at hValid
    have hv := hValid.1
    have hne : (addr == a) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      subst heq
      unfold freeEntryValid at hv
      rw [hfind] at hv
      dsimp only at hv
      rw [hnotFree] at hv
      nomatch hv
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff]
    exact ⟨hne, ih hValid.2⟩

private theorem allFreeEntriesValid_setBlockKind_not_contains
    (addr : Nat) (k : BlockKind) (bs : List SlabBlock) (entries : List (Nat × Nat))
    (hnc : (entries.map Prod.snd).contains addr = false) :
    allFreeEntriesValid (setBlockKind addr k bs) entries = allFreeEntriesValid bs entries := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨cls, a⟩
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at hnc
    have hne : a ≠ addr := fun h => by
      subst h
      simp at hnc
    unfold allFreeEntriesValid freeEntryValid
    rw [findBlock?_setBlockKind_ne hne, ih hnc.2]

private theorem popFreeClass_valid {cls addr : Nat} {entries free' : List (Nat × Nat)}
    {bs : List SlabBlock}
    (hValid : allFreeEntriesValid bs entries = true)
    (hpop : popFreeClass cls entries = some (addr, free')) :
    freeEntryValid bs cls addr = true ∧ allFreeEntriesValid bs free' = true := by
  induction entries generalizing free' with
  | nil => nomatch hpop
  | cons p rest ih =>
    rcases p with ⟨c, a⟩
    simp only [allFreeEntriesValid, Bool.and_eq_true] at hValid
    unfold popFreeClass at hpop
    by_cases hc : c == cls
    · simp only [hc, ↓reduceIte] at hpop
      injection hpop with hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      have hce : c = cls := beq_iff_eq.mp hc
      subst hce
      exact ⟨hValid.1, hValid.2⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpop
      cases hsub : popFreeClass cls rest with
      | none => rw [hsub] at hpop; nomatch hpop
      | some res =>
        rcases res with ⟨fnd, rst'⟩
        rw [hsub] at hpop
        injection hpop with hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        obtain ⟨hv1, hv2⟩ := ih hValid.2 hsub
        exact ⟨hv1, by simp [allFreeEntriesValid, hValid.1, hv2]⟩

private theorem popFreeClass_mem_sub {cls addr : Nat} {entries free' : List (Nat × Nat)}
    (hpop : popFreeClass cls entries = some (addr, free')) :
    (entries.map Prod.snd).contains addr = true ∧
      ∀ x, (free'.map Prod.snd).contains x = true → (entries.map Prod.snd).contains x = true := by
  induction entries generalizing free' with
  | nil => nomatch hpop
  | cons p rest ih =>
    rcases p with ⟨c, a⟩
    unfold popFreeClass at hpop
    by_cases hc : c == cls
    · simp only [hc, ↓reduceIte] at hpop
      injection hpop with hp
      obtain ⟨h1, h2⟩ := Prod.mk.inj hp
      subst h1; subst h2
      refine ⟨by simp only [List.map_cons, List.contains_cons, beq_self_eq_true, Bool.true_or], ?_⟩
      intro x hx
      simp only [List.map_cons, List.contains_cons, hx, Bool.or_true]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpop
      cases hsub : popFreeClass cls rest with
      | none => rw [hsub] at hpop; nomatch hpop
      | some res =>
        rcases res with ⟨fnd, rst'⟩
        rw [hsub] at hpop
        injection hpop with hp
        obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        subst h1; subst h2
        obtain ⟨hm, hsubM⟩ := ih hsub
        refine ⟨by simp only [List.map_cons, List.contains_cons, hm, Bool.or_true], ?_⟩
        intro x hx
        simp only [List.map_cons, List.contains_cons, Bool.or_eq_true] at hx ⊢
        rcases hx with hxa | hxr
        · exact Or.inl hxa
        · exact Or.inr (hsubM x hxr)

private theorem popFreeClass_nodup {cls addr : Nat} {entries free' : List (Nat × Nat)}
    (hnd : nodupAddrs (entries.map Prod.snd) = true)
    (hpop : popFreeClass cls entries = some (addr, free')) :
    (free'.map Prod.snd).contains addr = false ∧ nodupAddrs (free'.map Prod.snd) = true := by
  induction entries generalizing free' with
  | nil => nomatch hpop
  | cons p rest ih =>
    rcases p with ⟨c, a⟩
    simp only [List.map_cons, nodupAddrs, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    unfold popFreeClass at hpop
    by_cases hc : c == cls
    · simp only [hc, ↓reduceIte] at hpop
      injection hpop with hp
      obtain ⟨h1, h2⟩ := Prod.mk.inj hp
      subst h1; subst h2
      exact ⟨hnd.1, hnd.2⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpop
      cases hsub : popFreeClass cls rest with
      | none => rw [hsub] at hpop; nomatch hpop
      | some res =>
        rcases res with ⟨fnd, rst'⟩
        rw [hsub] at hpop
        injection hpop with hp
        obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        subst h1; subst h2
        obtain ⟨hncR, hndR⟩ := ih hnd.2 hsub
        obtain ⟨hmAddr, hsubM⟩ := popFreeClass_mem_sub hsub
        have hne : (fnd == a) = false := by
          apply beq_eq_false_iff_ne.mpr
          intro heq
          subst heq
          rw [hnd.1] at hmAddr
          nomatch hmAddr
        have haNotIn : (rst'.map Prod.snd).contains a = false := by
          cases hca : (rst'.map Prod.snd).contains a with
          | false => rfl
          | true =>
            have hin := hsubM a hca
            rw [hnd.1] at hin
            nomatch hin
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.contains_cons, hne, hncR, Bool.or_self]
        · simp only [List.map_cons, nodupAddrs, haNotIn, hndR, Bool.not_false, Bool.and_self]

/-- `dropLazySpec` preserves `checkSlabDisjoint = true`. -/
theorem dropLazySpec_preserves_disjoint (s : SlabModel) (val : Nat)
    (hwf : checkSlabDisjoint s = true) :
    checkSlabDisjoint (dropLazySpec s val) = true := by
  unfold dropLazySpec
  by_cases hskip : (val < 128 || val % 2 != 0) = true
  · rw [ite_eq_left hskip]; exact hwf
  · rw [ite_eq_right hskip]
    cases hfind : findBlock? val s.blocks with
    | none => exact hwf
    | some b =>
      dsimp only
      cases hkind : b.kind with
      | queuedDrop _ _ | reuseSlot | freeEntry => exact hwf
      | live rc tag chs =>
        dsimp only
        have hnotFree : (b.kind == .freeEntry) = false := by rw [hkind]; rfl
        have hwfCopy := hwf
        simp only [checkSlabDisjoint, Bool.and_eq_true] at hwf
        rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
        have hnc := contains_false_of_nonFree s.freeEntries hFree hfind hnotFree
        by_cases hgt : 1 < rc
        · rw [ite_eq_left hgt]
          simp only [checkSlabDisjoint, Bool.and_eq_true,
                     allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind,
                     allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hnc]
          exact ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
        · rw [ite_eq_right hgt]
          by_cases heq1 : (rc == 1) = true
          · rw [ite_eq_left heq1]
            simp only [checkSlabDisjoint, Bool.and_eq_true,
                       allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind,
                       allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hnc]
            exact ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
          · rw [ite_eq_right heq1]; exact hwfCopy

private theorem foldl_dropLazySpec_preserves_disjoint (chs : List Nat) (s : SlabModel)
    (hwf : checkSlabDisjoint s = true) :
    checkSlabDisjoint (chs.foldl dropLazySpec s) = true := by
  induction chs generalizing s with
  | nil => exact hwf
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact ih (dropLazySpec s c) (dropLazySpec_preserves_disjoint s c hwf)

/-- `freeShellSpec` preserves `checkSlabDisjoint = true`. -/
theorem freeShellSpec_preserves_disjoint (s : SlabModel) (addr : Nat)
    (hwf : checkSlabDisjoint s = true) :
    checkSlabDisjoint (freeShellSpec s addr) = true := by
  unfold freeShellSpec
  by_cases hskip : (addr < 128 || addr % 2 != 0) = true
  · rw [ite_eq_left hskip]; exact hwf
  · rw [ite_eq_right hskip]
    cases hfind : findBlock? addr s.blocks with
    | none => exact hwf
    | some b =>
      dsimp only
      cases hfree : b.kind == .freeEntry with
      | true => simp [hwf]
      | false =>
        have hnotF : ¬(false = true) := Bool.noConfusion
        rw [ite_eq_right hnotF]
        simp only [checkSlabDisjoint, Bool.and_eq_true] at hwf
        rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
        have hnc := contains_false_of_nonFree s.freeEntries hFree hfind hfree
        have hHeadValid : freeEntryValid (setBlockKind addr .freeEntry s.blocks)
            (sizeClassOf b.nfields) addr = true := by
          unfold freeEntryValid
          rw [findBlock?_setBlockKind_self, hfind]
          dsimp only [Option.map]
          have hcls : (if sizeClassOf b.nfields < 8 then b.nfields == sizeClassOf b.nfields + 1 else true) = true := by
            unfold sizeClassOf
            by_cases hsm : 1 ≤ b.nfields ∧ b.nfields ≤ 8
            · rw [ite_eq_left hsm]
              have hlt8 : b.nfields - 1 < 8 := by omega
              rw [ite_eq_left hlt8, beq_iff_eq]
              omega
            · rw [ite_eq_right hsm]
              have hnlt : ¬(8 < 8) := by decide
              rw [ite_eq_right hnlt]
          simpa using hcls
        have hTailValid : allFreeEntriesValid (setBlockKind addr .freeEntry s.blocks) s.freeEntries = true := by
          rw [allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hnc]
          exact hFree
        simp only [checkSlabDisjoint, Bool.and_eq_true,
                   allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind]
        refine ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, ?_⟩, ?_⟩
        · simp only [List.map_cons, nodupAddrs, hnc, hNd, Bool.not_false, Bool.and_self]
        · simp only [allFreeEntriesValid, hHeadValid, hTailValid, Bool.and_self]

/-- `resetSpec` preserves `checkSlabDisjoint = true`. -/
theorem resetSpec_preserves_disjoint (s : SlabModel) (addr : Nat)
    (hwf : checkSlabDisjoint s = true) :
    checkSlabDisjoint (resetSpec s addr).1 = true := by
  unfold resetSpec
  by_cases hskip : (addr < 128 || addr % 2 != 0) = true
  · rw [ite_eq_left hskip]; exact hwf
  · rw [ite_eq_right hskip]
    cases hfind : findBlock? addr s.blocks with
    | none => exact hwf
    | some b =>
      dsimp only
      cases hkind : b.kind with
      | queuedDrop _ _ | reuseSlot | freeEntry => exact hwf
      | live rc tag chs =>
        dsimp only
        have hnotFree : (b.kind == .freeEntry) = false := by rw [hkind]; rfl
        have hwfCopy := hwf
        simp only [checkSlabDisjoint, Bool.and_eq_true] at hwf
        rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
        have hnc := contains_false_of_nonFree s.freeEntries hFree hfind hnotFree
        by_cases hgt : 1 < rc
        · rw [ite_eq_left hgt]
          simp only [checkSlabDisjoint, Bool.and_eq_true,
                     allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind,
                     allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hnc]
          exact ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
        · rw [ite_eq_right hgt]
          by_cases heq1 : (rc == 1) = true
          · rw [ite_eq_left heq1]
            have hDetached : checkSlabDisjoint { s with
                blocks := setBlockKind addr .reuseSlot s.blocks
                reuseCount := s.reuseCount + 1 } = true := by
              simp only [checkSlabDisjoint, Bool.and_eq_true,
                         allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind,
                         allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hnc]
              exact ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
            exact foldl_dropLazySpec_preserves_disjoint chs _ hDetached
          · rw [ite_eq_right heq1]; exact hwfCopy

private theorem bumpAlloc_preserves_disjoint (s : SlabModel) (tag : UInt16) (nfields : Nat)
    (hwf : checkSlabDisjoint s = true)
    (hlim : s.bumpPtr + slabBlockBytes nfields ≤ s.heapLimit) :
    let blk : SlabBlock := { addr := s.bumpPtr, nfields, kind := .live 1 tag [] }
    checkSlabDisjoint { s with
      bumpPtr    := s.bumpPtr + slabBlockBytes nfields
      blocks     := blk :: s.blocks
      allocCount := s.allocCount + 1 } = true := by
  dsimp only
  simp only [checkSlabDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
  rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, _hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
  let bytes := slabBlockBytes nfields
  let blk : SlabBlock := { addr := s.bumpPtr, nfields, kind := .live 1 tag [] }
  have hbytes8 : bytes % 8 = 0 := by unfold bytes slabBlockBytes; omega
  have hNewIn : allBlocksInBounds (s.bumpPtr + bytes) (blk :: s.blocks) = true := by
    simp only [allBlocksInBounds, blockInBoundsBool, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hb1, hb2⟩, ?_⟩, allBlocksInBounds_mono (by omega) s.blocks hIn⟩
    unfold SlabBlock.endAddr SlabBlock.byteSize
    exact Nat.le_refl _
  have hNewDisj : pairwiseDisjointBlocks (blk :: s.blocks) = true := by
    simp only [pairwiseDisjointBlocks, Bool.and_eq_true]
    exact ⟨allDisjointFrom_of_inBounds blk s.blocks hIn, hDisj⟩
  have hNewFree : allFreeEntriesValid (blk :: s.blocks) s.freeEntries = true :=
    allFreeEntriesValid_cons_newBlk blk s.blocks s.freeEntries hIn hFree
  exact ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, hlim⟩, hNewIn⟩, hNewDisj⟩, hNd⟩, hNewFree⟩

/-- `allocSpec` preserves `checkSlabDisjoint = true` on BOTH free-list pop and bump-pointer paths. -/
theorem allocSpec_preserves_disjoint (s s' : SlabModel) (tag : UInt16) (nfields addr : Nat)
    (hwf : checkSlabDisjoint s = true)
    (halloc : allocSpec s tag nfields = some (addr, s')) :
    checkSlabDisjoint s' = true := by
  unfold allocSpec at halloc
  by_cases hSmall : 1 ≤ nfields ∧ nfields ≤ 8
  · rw [dite_eq_left hSmall] at halloc
    cases hpop : popFreeClass (nfields - 1) s.freeEntries with
    | some pair =>
      rcases pair with ⟨fAddr, free'⟩
      rw [hpop] at halloc
      injection halloc with hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      simp only [checkSlabDisjoint, Bool.and_eq_true] at hwf ⊢
      rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
      obtain ⟨_hv1, hvRest⟩ := popFreeClass_valid hFree hpop
      obtain ⟨hncF, hndF⟩ := popFreeClass_nodup hNd hpop
      simp only [allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind,
                 allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hncF]
      exact ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hndF⟩, hvRest⟩
    | none =>
      rw [hpop] at halloc
      dsimp only at halloc
      by_cases hfits : nfields ≤ 0xFFFF ∧ s.bumpPtr + slabBlockBytes nfields ≤ s.heapLimit
      · rw [ite_eq_left hfits] at halloc
        injection halloc with hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact bumpAlloc_preserves_disjoint s tag nfields hwf hfits.2
      · rw [ite_eq_right hfits] at halloc
        nomatch halloc
  · rw [dite_eq_right hSmall] at halloc
    by_cases hfits : nfields ≤ 0xFFFF ∧ s.bumpPtr + slabBlockBytes nfields ≤ s.heapLimit
    · rw [ite_eq_left hfits] at halloc
      injection halloc with hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact bumpAlloc_preserves_disjoint s tag nfields hwf hfits.2
    · rw [ite_eq_right hfits] at halloc
      nomatch halloc

/-- `reuseOrAllocSpec` preserves `checkSlabDisjoint = true`. -/
theorem reuseOrAllocSpec_preserves_disjoint (s s' : SlabModel)
    (tok? : Option Nat) (tag : UInt16) (nfields addr : Nat)
    (hwf : checkSlabDisjoint s = true)
    (hreuse : reuseOrAllocSpec s tok? tag nfields = some (addr, s')) :
    checkSlabDisjoint s' = true := by
  unfold reuseOrAllocSpec at hreuse
  cases tok? with
  | none => exact allocSpec_preserves_disjoint s s' tag nfields addr hwf hreuse
  | some tAddr =>
    dsimp only at hreuse
    by_cases hskip : (tAddr < 128 || tAddr % 2 != 0) = true
    · rw [ite_eq_left hskip] at hreuse
      exact allocSpec_preserves_disjoint s s' tag nfields addr hwf hreuse
    · rw [ite_eq_right hskip] at hreuse
      cases hfind : findBlock? tAddr s.blocks with
      | none =>
        rw [hfind] at hreuse
        exact allocSpec_preserves_disjoint s s' tag nfields addr hwf hreuse
      | some b =>
        rw [hfind] at hreuse
        dsimp only at hreuse
        by_cases hhit : (b.kind == .reuseSlot && b.nfields == nfields) = true
        · rw [ite_eq_left hhit] at hreuse
          injection hreuse with hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          simp only [Bool.and_eq_true, beq_iff_eq] at hhit
          have hnotFree : (b.kind == .freeEntry) = false := by rw [hhit.1]; rfl
          simp only [checkSlabDisjoint, Bool.and_eq_true] at hwf ⊢
          rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
          have hnc := contains_false_of_nonFree s.freeEntries hFree hfind hnotFree
          simp only [allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind,
                     allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hnc]
          exact ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
        · rw [ite_eq_right hhit] at hreuse
          by_cases hmiss : (b.kind == .reuseSlot) = true
          · rw [ite_eq_left hmiss] at hreuse
            exact allocSpec_preserves_disjoint (freeShellSpec s tAddr) s' tag nfields addr
              (freeShellSpec_preserves_disjoint s tAddr hwf) hreuse
          · rw [ite_eq_right hmiss] at hreuse
            exact allocSpec_preserves_disjoint s s' tag nfields addr hwf hreuse

/-- `drainDropsSpec` preserves `checkSlabDisjoint = true` across all budgets `maxSteps`. -/
theorem drainDropsSpec_preserves_disjoint (maxSteps : Nat) (s : SlabModel)
    (hwf : checkSlabDisjoint s = true) :
    checkSlabDisjoint (drainDropsSpec maxSteps s).2 = true := by
  induction maxSteps generalizing s with
  | zero => exact hwf
  | succ budget ih =>
    unfold drainDropsSpec
    cases hstep : drainDropsStepSpec s with
    | none => exact hwf
    | some s' =>
      dsimp only
      have hwf' : checkSlabDisjoint s' = true := by
        unfold drainDropsStepSpec at hstep
        cases hw : s.worklist with
        | nil => rw [hw] at hstep; nomatch hstep
        | cons ptr rest =>
          rw [hw] at hstep
          dsimp only at hstep
          injection hstep with hs'
          rw [← hs']
          have hpop : checkSlabDisjoint { s with worklist := rest } = true := hwf
          have hdrop := foldl_dropLazySpec_preserves_disjoint
            (match findBlock? ptr s.blocks with | some b => b.childrenOf | none => [])
            { s with worklist := rest } hpop
          have hfree := freeShellSpec_preserves_disjoint _ ptr hdrop
          exact hfree
      exact ih s' hwf'

private theorem allBlocksInBounds_getElem {bump : Nat} {bs : List SlabBlock}
    (hIn : allBlocksInBounds bump bs = true) (i : Nat) (hi : i < bs.length) :
    128 ≤ bs[i].addr ∧ bs[i].addr % 8 = 0 ∧ bs[i].endAddr ≤ bump := by
  induction bs generalizing i with
  | nil => nomatch hi
  | cons b rest ih =>
    simp only [allBlocksInBounds, blockInBoundsBool, Bool.and_eq_true, decide_eq_true_eq] at hIn
    cases i with
    | zero => exact ⟨hIn.1.1.1, hIn.1.1.2, hIn.1.2⟩
    | succ k =>
      simp only [List.length_cons] at hi
      exact ih hIn.2 k (by omega)

private theorem allDisjointFrom_getElem {b : SlabBlock} {bs : List SlabBlock}
    (h : allDisjointFrom b bs = true) (k : Nat) (hk : k < bs.length) :
    DisjointRange b.addr b.byteSize bs[k].addr bs[k].byteSize := by
  induction bs generalizing k with
  | nil => nomatch hk
  | cons x xs ih =>
    simp only [allDisjointFrom, disjointRangeBool, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero =>
      unfold DisjointRange SlabBlock.endAddr at *
      exact h.1
    | succ m =>
      simp only [List.length_cons] at hk
      exact ih h.2 m (by omega)

private theorem pairwiseDisjointBlocks_getElem {bs : List SlabBlock}
    (h : pairwiseDisjointBlocks bs = true) (i j : Nat) (hij : i < j) (hj : j < bs.length) :
    DisjointRange bs[i].addr bs[i].byteSize bs[j].addr bs[j].byteSize := by
  induction bs generalizing i j with
  | nil => nomatch hj
  | cons b rest ih =>
    simp only [pairwiseDisjointBlocks, Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ m =>
        simp only [List.length_cons] at hj
        exact allDisjointFrom_getElem h.1 m (by omega)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.length_cons] at hj
        exact ih h.2 i' j' (by omega) (by omega)

private theorem findBlock?_getElem_idx {a : Nat} {bs : List SlabBlock} {b : SlabBlock}
    (hfind : findBlock? a bs = some b) :
    ∃ (k : Nat) (hk : k < bs.length), bs[k] = b := by
  induction bs with
  | nil => nomatch hfind
  | cons x xs ih =>
    unfold findBlock? at hfind
    by_cases hx : x.addr == a
    · simp only [hx, ↓reduceIte] at hfind
      injection hfind with hxb
      exact ⟨0, by simp, hxb⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hfind
      obtain ⟨k, hk, hkb⟩ := ih hfind
      exact ⟨k + 1, by simp; omega, hkb⟩

private theorem allFreeEntriesValid_mem {bs : List SlabBlock} {entries : List (Nat × Nat)}
    (hValid : allFreeEntriesValid bs entries = true) {cls fAddr : Nat}
    (hmem : (cls, fAddr) ∈ entries) :
    freeEntryValid bs cls fAddr = true := by
  induction entries with
  | nil => nomatch hmem
  | cons p rest ih =>
    rcases p with ⟨c, a⟩
    simp only [allFreeEntriesValid, Bool.and_eq_true] at hValid
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with h1 h2
      subst h1; subst h2
      exact hValid.1
    · exact ih hValid.2 htail

/-- Concrete inhabited multi-operation slab conservation witness before `slab_alloc_free_non_overlap`
    and `slab_conservation`: allocates two blocks, frees the first, resets/reuses the second, and
    re-allocates the freed slot in $O(1)$ without advancing `bumpPtr`! -/
theorem sampleSlabConservation_witness :
    (match allocSpec {} 10 2 with
     | some (a1, s1) =>
       match allocSpec s1 20 2 with
       | some (a2, s2) =>
         let s3 := freeShellSpec s2 a1
         let (s4, tok?) := resetSpec s3 a2
         match reuseOrAllocSpec s4 tok? 99 2 with
         | some (a2', s5) =>
           match allocSpec s5 30 2 with
           | some (a1', s6) =>
             a1 == 128 && a2 == 152 && a2' == 152 && a1' == 128 &&
             s6.bumpPtr == 176 && s6.reuseCount == 1 && checkSlabDisjoint s6
           | none => false
         | none => false
       | none => false
     | none => false) = true := rfl

#trjitt_verify_axioms sampleSlabConservation_witness

/-- **Slab Spatial Confinement & Live/Free Non-Overlap Theorem (`checkSlabDisjoint` Soundness):**
    Whenever `checkSlabDisjoint s = true`:
    1. Every block `s.blocks[i]` lies strictly within `[128, s.bumpPtr)` (`8`-byte aligned, `s.bumpPtr ≤ s.heapLimit`),
    2. Every pair of distinct blocks `i < j` in `s.blocks` satisfies `DisjointRange`,
    3. Every size-class free-list entry `(cls, fAddr) ∈ s.freeEntries` resolves to a `.freeEntry`
       block whose byte interval is `DisjointRange` from **every** live block (`isLive = true`) in `s.blocks`! -/
theorem slab_conservation (s : SlabModel) (hwf : checkSlabDisjoint s = true) :
    (128 ≤ s.bumpPtr ∧ s.bumpPtr % 8 = 0 ∧ s.bumpPtr ≤ s.heapLimit) ∧
    (∀ (i : Nat) (hi : i < s.blocks.length),
      128 ≤ s.blocks[i].addr ∧ s.blocks[i].addr % 8 = 0 ∧ s.blocks[i].endAddr ≤ s.bumpPtr) ∧
    (∀ (i j : Nat) (_hij : i < j) (hj : j < s.blocks.length),
      DisjointRange (s.blocks[i]'(Nat.lt_trans _hij hj)).addr
                    (s.blocks[i]'(Nat.lt_trans _hij hj)).byteSize
                    s.blocks[j].addr s.blocks[j].byteSize) ∧
    (∀ (cls fAddr : Nat), (cls, fAddr) ∈ s.freeEntries →
      ∃ (fb : SlabBlock),
        findBlock? fAddr s.blocks = some fb ∧
        fb.kind = .freeEntry ∧
        ∀ (i : Nat) (hi : i < s.blocks.length),
          s.blocks[i].isLive = true →
          DisjointRange fb.addr fb.byteSize s.blocks[i].addr s.blocks[i].byteSize) := by
  simp only [checkSlabDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, _hNd⟩, hFree⟩
  refine ⟨⟨hb1, hb2, hb3⟩, ?_, ?_, ?_⟩
  · intro i hi
    exact allBlocksInBounds_getElem hIn i hi
  · intro i j hij hj
    exact pairwiseDisjointBlocks_getElem hDisj i j hij hj
  · intro cls fAddr hmem
    have hfv := allFreeEntriesValid_mem hFree hmem
    unfold freeEntryValid at hfv
    cases hfind : findBlock? fAddr s.blocks with
    | none => rw [hfind] at hfv; nomatch hfv
    | some fb =>
      rw [hfind] at hfv
      simp only [Bool.and_eq_true, beq_iff_eq] at hfv
      have hkind : fb.kind = .freeEntry := hfv.1.1
      obtain ⟨k, hk, hkb⟩ := findBlock?_getElem_idx hfind
      refine ⟨fb, rfl, hkind, ?_⟩
      intro i hi hlive
      have hneIdx : k ≠ i := by
        intro heq
        subst heq
        rw [hkb] at hlive
        unfold SlabBlock.isLive at hlive
        rw [hkind] at hlive
        nomatch hlive
      rcases Nat.lt_trichotomy k i with hlt | heq | hgt
      · have hd := pairwiseDisjointBlocks_getElem hDisj k i hlt hi
        simpa [hkb] using hd
      · exact absurd heq hneIdx
      · have hd := pairwiseDisjointBlocks_getElem hDisj i k hgt hk
        rw [hkb] at hd
        rcases hd with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2

#trjitt_verify_axioms slab_conservation

/-- **All-Operations Slab Non-Overlap Preservation Theorem:**
    `checkSlabDisjoint` (and hence pairwise `DisjointRange`, `[128, bumpPtr)` confinement, and
    live/free-list partition disjointness via `slab_conservation`) holds on the initial slab `{}`
    and is preserved across `allocSpec`, `freeShellSpec`, `resetSpec`, `reuseOrAllocSpec`, and
    `drainDropsSpec`. -/
theorem slab_alloc_free_non_overlap :
    checkSlabDisjoint {} = true ∧
    (∀ (s s' : SlabModel) (tag : UInt16) (nfields addr : Nat),
      checkSlabDisjoint s = true → allocSpec s tag nfields = some (addr, s') →
      checkSlabDisjoint s' = true) ∧
    (∀ (s : SlabModel) (addr : Nat),
      checkSlabDisjoint s = true → checkSlabDisjoint (freeShellSpec s addr) = true) ∧
    (∀ (s : SlabModel) (addr : Nat),
      checkSlabDisjoint s = true → checkSlabDisjoint (resetSpec s addr).1 = true) ∧
    (∀ (s s' : SlabModel) (tok? : Option Nat) (tag : UInt16) (nfields addr : Nat),
      checkSlabDisjoint s = true → reuseOrAllocSpec s tok? tag nfields = some (addr, s') →
      checkSlabDisjoint s' = true) ∧
    (∀ (maxSteps : Nat) (s : SlabModel),
      checkSlabDisjoint s = true → checkSlabDisjoint (drainDropsSpec maxSteps s).2 = true) :=
  ⟨rfl,
   allocSpec_preserves_disjoint,
   freeShellSpec_preserves_disjoint,
   resetSpec_preserves_disjoint,
   reuseOrAllocSpec_preserves_disjoint,
   drainDropsSpec_preserves_disjoint⟩

#trjitt_verify_axioms slab_alloc_free_non_overlap

/-! ## 7. Inhabited 7-Node Binary Tree Lifecycle Witness in `Sinter.Ir.evalModule` -/

open AllocBuildM in
/-- A shared leaf and two passes of the bounded worklist. -/
def treeLifecycleDriver : SinterFunc :=
  buildProc "mach_tree_lifecycle_driver" 0 do
    let b0 ← reserveBlock []
    enterBlock b0
    let cZero ← constI64 0
    let cNil  ← constI64 1 -- tagged scalar `(0 <<< 1) ||| 1`
    let cTwo  ← constI64 2

    -- 1. Allocate 7-node binary tree (`N1` shared `rc = 2`, `N2..N7` unique `rc = 1`;
    --    freshly initialized payload words start at null sentinel `0 < 128`, plus explicit tagged `cNil = 1`)
    let n1     ← callI64 procAllocIdx [← constI64 10, cTwo] -- 1280 (shared leaf)
    let n1Keep ← callI64 procDupIdx [n1]                    -- N1.rc := 2

    let n2 ← callI64 procAllocIdx [← constI64 20, cTwo]     -- 1344 (left = N1, right = tagged 1)
    store64 heapViewId n2 n1 8
    store64 heapViewId n2 cNil 16

    let n3 ← callI64 procAllocIdx [← constI64 30, cTwo]     -- 1408 (leaf: null 0, 0)

    let n4 ← callI64 procAllocIdx [← constI64 40, cTwo]     -- 1472 (left = N2, right = N3)
    store64 heapViewId n4 n2 8
    store64 heapViewId n4 n3 16

    let n5 ← callI64 procAllocIdx [← constI64 50, cTwo]     -- 1536 (leaf: null 0, 0)

    let n6 ← callI64 procAllocIdx [← constI64 60, cTwo]     -- 1600 (left = N5, right = null 0)
    store64 heapViewId n6 n5 8

    let n7 ← callI64 procAllocIdx [← constI64 70, cTwo]     -- 1664 (root: left = N4, right = N6)
    store64 heapViewId n7 n4 8
    store64 heapViewId n7 n6 16

    -- 2. O(1) Perceus `mach_reset_obj` + `mach_reuse_or_alloc` on unique root `N7 (1664)`
    let reuseTok   ← callI64 procResetIdx [n7]
    let reusedRoot ← callI64 procReuseAllocIdx [reuseTok, ← constI64 77, cTwo]
    store64 heapViewId reusedRoot n1Keep 8
    store64 heapViewId reusedRoot cNil 16
    let acAfterReuse ← load64 heapViewId cZero offAllocCount -- must still be 7!
    let whAfterReuse ← load64 heapViewId cZero offWorkHead   -- must be 2 (`N4, N6` queued)!

    -- 3. Strict budget drain `mach_drain_drops(maxSteps := 2)`
    let steps1        ← callI64 procDrainDropsIdx [cTwo]     -- must be 2!
    let whAfterDrain1 ← load64 heapViewId cZero offWorkHead  -- must be 1 (`N4` still queued)!

    -- 4. Drain remainder `mach_drain_drops(maxSteps := 16)` & allocate recycled 2-field node
    let steps2       ← callI64 procDrainDropsIdx [← constI64 16] -- must be 3!
    let recycledNode ← callI64 procAllocIdx [← constI64 88, cTwo] -- reissue the lowest released slot

    -- Pack all 6 mid-flight observations into 64-bit return word:
    -- `[recycledNode:24 | steps2:8 | whAfterDrain1:8 | steps1:8 | whAfterReuse:8 | acAfterReuse:8]`
    let w1 ← alu .or64 acAfterReuse (← aluI .shl64 whAfterReuse 8)
    let w2 ← alu .or64 w1 (← aluI .shl64 steps1 16)
    let w3 ← alu .or64 w2 (← aluI .shl64 whAfterDrain1 24)
    let w4 ← alu .or64 w3 (← aluI .shl64 steps2 32)
    let rv ← alu .or64 w4 (← aluI .shl64 recycledNode 40)
    endRet rv

def treeLifecycleModule : SinterModule :=
  { funcs := runtimeFuncs.push treeLifecycleDriver, entryFunc := runtimeFuncs.size.toUInt16 }

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 131072 in
theorem treeLifecycleModule_wf :
    checkModuleWf treeLifecycleModule = true := by decide +kernel

#trjitt_verify_axioms treeLifecycleModule_wf

/-! ### Pure-`List` Pre-Decoded `SinterModule` Kernel Evaluator (Tomar `2611.00373` WHNF Clean)
    Pre-decodes `opsSlab` and `argsSlab` once via `SinterFunc.decodeAllSlots` into `List SinterSlot`
    and maintains register & arena state as structural `List`s (`List.set`, `(xs.drop i).head?`)
    with zero `Array.set!`, zero `USize`, and zero per-step `baReadU64LE`! -/

private structure FastAllocFunc where
  numRegs   : Nat
  blocks    : List SinterBlock
  slots     : List SinterSlot
  argsWords : List VReg

private structure FastAllocFrame where
  callerFunc : Nat
  callerBlk  : Nat
  resumePc   : Nat
  retDst     : Nat
  callerRegs : List UInt64

private structure FastAllocArena where
  mask    : UInt64
  byteLen : UInt64
  words   : List (List UInt8)

/-- The predecoded evaluator stores eight-byte chunks. This keeps the
    cost of a kernel store proportional to the word offset. The last
    chunk retains its actual length, including any guard tail. -/
private def chunkWords : List UInt8 → List (List UInt8)
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    [a,b,c,d,e,f,g,h] :: chunkWords rest
  | [] => []
  | rest => [rest]

private def listGetAt? {α : Type} (xs : List α) (i : Nat) : Option α :=
  (xs.drop i).head?

private def fastReadU64List (bs : List UInt8) (off : Nat) : UInt64 :=
  match bs.drop off with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
    (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
  | _ => 0

private def fastWriteU64List (bs : List UInt8) (off : Nat) (val : UInt64) : List UInt8 :=
  let pfx := bs.take off
  let sfx := bs.drop (off + 8)
  let mid : List UInt8 := [
    (val &&& 0xFF).toUInt8,
    ((val >>> 8)  &&& 0xFF).toUInt8,
    ((val >>> 16) &&& 0xFF).toUInt8,
    ((val >>> 24) &&& 0xFF).toUInt8,
    ((val >>> 32) &&& 0xFF).toUInt8,
    ((val >>> 40) &&& 0xFF).toUInt8,
    ((val >>> 48) &&& 0xFF).toUInt8,
    ((val >>> 56) &&& 0xFF).toUInt8
  ]
  pfx ++ mid ++ sfx

private def FastAllocArena.read (ar : FastAllocArena) (off : Nat) : UInt64 :=
  if off % 8 == 0 then fastReadU64List ((listGetAt? ar.words (off / 8)).getD []) 0
  else fastReadU64List ar.words.flatten off

private def FastAllocArena.write (ar : FastAllocArena) (off : Nat) (v : UInt64) : FastAllocArena :=
  let i := off / 8
  if off % 8 == 0 && ((listGetAt? ar.words i).getD []).length == 8 then
    { ar with words := ar.words.set i (fastWriteU64List [] 0 v) }
  else
    { ar with words := chunkWords (fastWriteU64List ar.words.flatten off v) }

private def decodeArgsStreamFast : List UInt8 → List VReg
  | b0 :: b1 :: rest => (b0.toUInt16 ||| (b1.toUInt16 <<< 8)) :: decodeArgsStreamFast rest
  | _ => []

private def prepFastAllocFunc (fn : SinterFunc) : Option FastAllocFunc :=
  fn.decodeAllSlots.map fun sls =>
    { numRegs   := fn.numRegs.toNat
      blocks    := fn.blocks.toList
      slots     := sls
      argsWords := decodeArgsStreamFast fn.argsSlab.data.toList }

private def fastBindRegs (regs : List UInt64) (formals : List VReg) (vals : List UInt64) : List UInt64 :=
  (formals.zip vals).foldl (fun acc (f, v) => acc.set f.toNat v) regs

private def fastEvalSteps (fns : List FastAllocFunc) :
    Nat → Nat → Nat → Nat → List UInt64 → List FastAllocFrame → List FastAllocArena →
    Option (UInt64 × List FastAllocArena)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, fid, bid, pc, regs, frames, arenas =>
    match listGetAt? fns fid with
    | none => none
    | some fn =>
      match listGetAt? fn.slots pc with
      | none => none
      | some slot =>
        let rd (r : VReg) : UInt64 := (listGetAt? regs r.toNat).getD 0
        let getA (off : UInt16) (cnt : UInt8) : List VReg := (fn.argsWords.drop off.toNat).take cnt.toNat
        match slot with
        | .const64 _ dst imm =>
          fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat imm) frames arenas
        | .mov _ dst src =>
          fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat (rd src)) frames arenas
        | .alu op dst s1 s2 =>
          match evalAlu op (rd s1) (rd s2) with
          | some v => fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
          | none   => none
        | .aluImm op dst s1 imm32 =>
          let imm64 := UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)
          match evalAlu op (rd s1) imm64 with
          | some v => fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
          | none   => none
        | .wide op dstLo dstHi s1 s2 s3 =>
          let carry := if s3 == noReg then 0 else rd s3
          let (lo,hi) := evalWide op (rd s1) (rd s2) carry
          fastEvalSteps fns fuel fid bid (pc + 1)
            ((regs.set dstLo.toNat lo).set dstHi.toNat hi) frames arenas
        | .cmp cc is32 dst s1 s2 =>
          let v := evalCmp cc is32 (rd s1) (rd s2)
          fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
        | .select _ dst cond vt vf =>
          let v := if rd cond != 0 then rd vt else rd vf
          fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
        | .atomicFence .. =>
          fastEvalSteps fns fuel fid bid (pc+1) regs frames arenas
        | .atomicLoad64 dst _ _ vid i _ d => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (ArenaView.atomicIndex (rd i) d &&& ar.mask).toNat
          fastEvalSteps fns fuel fid bid (pc+1) (regs.set dst.toNat (ar.read off)) frames arenas
        | .atomicStore64 _ _ vid i x _ d => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (ArenaView.atomicIndex (rd i) d &&& ar.mask).toNat
          fastEvalSteps fns fuel fid bid (pc+1) regs frames (arenas.set vid.toNat (ar.write off (rd x)))
        | .atomicRmw64 op dst _ _ vid i x _ d => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (ArenaView.atomicIndex (rd i) d &&& ar.mask).toNat
          let old := ar.read off
          let mem := ar.write off (op.apply old (rd x))
          fastEvalSteps fns fuel fid bid (pc+1) (regs.set dst.toNat old) frames (arenas.set vid.toNat mem)
        | .atomicCas64 dst _ _ vid i x y _ d => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (ArenaView.atomicIndex (rd i) d &&& ar.mask).toNat
          let old := ar.read off
          let mem := if old == rd x then arenas.set vid.toNat (ar.write off (rd y)) else arenas
          fastEvalSteps fns fuel fid bid (pc+1) (regs.set dst.toNat old) frames mem
        | .sliceLoad .w8 true dst vid idx _ disp => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
          let word ← listGetAt? ar.words (off / 8)
          let b ← listGetAt? word (off % 8)
          fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat b.toUInt64) frames arenas
        | .sliceStore .w8 _ vid idx valR _ disp => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
          let word ← listGetAt? ar.words (off / 8)
          let ar' := { ar with words := ar.words.set (off / 8) (word.set (off % 8) (rd valR).toUInt8) }
          fastEvalSteps fns fuel fid bid (pc + 1) regs frames (arenas.set vid.toNat ar')
        | .sliceLoad .w64 _ dst vid idx _ disp =>
          match listGetAt? arenas vid.toNat with
          | none => none
          | some ar =>
            let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
            let v := ar.read off
            fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
        | .sliceStore .w64 _ vid idx valR _ disp =>
          match listGetAt? arenas vid.toNat with
          | none => none
          | some ar =>
            let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
            let ar' := ar.write off (rd valR)
            fastEvalSteps fns fuel fid bid (pc + 1) regs frames (arenas.set vid.toNat ar')
        | .viewLen dst vid _ =>
          match listGetAt? arenas vid.toNat with
          | none => none
          | some ar =>
            fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat ar.byteLen) frames arenas
        | .observePt _ _ =>
          fastEvalSteps fns fuel fid bid (pc + 1) regs frames arenas
        | .br tgt aOff aCnt _ =>
          match listGetAt? fn.blocks tgt.toNat with
          | none => none
          | some tb =>
            let vals := (getA aOff aCnt).map rd
            let formals := getA tb.paramsOff tb.paramsCnt
            fastEvalSteps fns fuel fid tgt.toNat tb.startOp.toNat (fastBindRegs regs formals vals) frames arenas
        | .brTable r off count d _ =>
          if off.toNat + count.toNat > fn.argsWords.length then none else
          let ts := (fn.argsWords.drop off.toNat).take count.toNat
          let tgt := tableTarget ts d (rd r)
          match listGetAt? fn.blocks tgt.toNat with
          | some tb =>
            if tb.paramsCnt != 0 then none else
            fastEvalSteps fns fuel fid tgt.toNat tb.startOp.toNat regs frames arenas
          | none => none
        | .brCond cond tb tOff tCnt fb fOff fCnt _ =>
          let (tgt, aOff, aCnt) := if rd cond != 0 then (tb, tOff, tCnt) else (fb, fOff, fCnt)
          match listGetAt? fn.blocks tgt.toNat with
          | none => none
          | some tbBlk =>
            let vals := (getA aOff aCnt).map rd
            let formals := getA tbBlk.paramsOff tbBlk.paramsCnt
            fastEvalSteps fns fuel fid tgt.toNat tbBlk.startOp.toNat (fastBindRegs regs formals vals) frames arenas
        | .call _ dst _ cid aOff aCnt _ =>
          match listGetAt? fns cid.toNat with
          | none => none
          | some callee =>
            match callee.blocks.head? with
            | none => none
            | some entry =>
              let vals := (getA aOff aCnt).map rd
              let formals := (callee.argsWords.drop entry.paramsOff.toNat).take entry.paramsCnt.toNat
              let cRegs := fastBindRegs (List.replicate callee.numRegs 0) formals vals
              let fr : FastAllocFrame := {
                callerFunc := fid, callerBlk := bid, resumePc := pc + 1,
                retDst := dst.toNat, callerRegs := regs }
              fastEvalSteps fns fuel cid.toNat 0 entry.startOp.toNat cRegs (fr :: frames) arenas
        | .tailCall cid aOff aCnt _ =>
          match listGetAt? fns cid.toNat with
          | none => none
          | some callee =>
            match callee.blocks.head? with
            | none => none
            | some entry =>
              let vals := (getA aOff aCnt).map rd
              let formals := (callee.argsWords.drop entry.paramsOff.toNat).take entry.paramsCnt.toNat
              let cRegs := fastBindRegs (List.replicate callee.numRegs 0) formals vals
              fastEvalSteps fns fuel cid.toNat 0 entry.startOp.toNat cRegs frames arenas
        | .ret _ valR _ =>
          let rv := rd valR
          match frames with
          | [] => some (rv, arenas)
          | fr :: rest =>
            fastEvalSteps fns fuel fr.callerFunc fr.callerBlk fr.resumePc
              (fr.callerRegs.set fr.retDst rv) rest arenas
        | _ => none

/-- Pre-decoded pure-`List` `SinterModule` evaluator matching `evalModule` step-for-step with $O(N)$
    kernel WHNF reduction (zero `ByteArray.get!`/`Array.set!` duplication). -/
def evalModulePredecoded (fuel : Nat) (m : SinterModule) (args : List UInt64) (arenas : Array ArenaView) :
    Option (UInt64 × List (List UInt8)) :=
  match m.funcs.toList.mapM prepFastAllocFunc with
  | none => none
  | some fns =>
    match listGetAt? fns m.entryFunc.toNat with
    | none => none
    | some fn =>
      match fn.blocks.head? with
      | none => none
      | some b0 =>
        let formals := (fn.argsWords.drop b0.paramsOff.toNat).take b0.paramsCnt.toNat
        if formals.length != args.length then none else
        let regs0 := fastBindRegs (List.replicate fn.numRegs 0) formals args
        let fArenas := arenas.toList.map fun a =>
          { mask := a.maskPow2Minus1, byteLen := a.byteLen, words := chunkWords a.bytes.data.toList }
        (fastEvalSteps fns fuel m.entryFunc.toNat 0 b0.startOp.toNat regs0 [] fArenas).map fun (rv, ars) =>
          (rv, ars.map fun ar => ar.words.flatten)

private def wideResultAt (result : VReg) : Option (UInt64 × UInt64) := do
  let f := SinterFunc.ofSlots "product" 2 .i64 #[.i64,.i64,.tok,.i64,.i64]
    #[{startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 2, tokParam := 2}]
    #[.wide .umulWide64 3 4 0 1 noReg, .ret .i64 result 2] #[0,1]
  let m : SinterModule := {funcs := #[f], entryFunc := 0}
  let xs := [0xffffffffffffffff,0xffffffffffffffff]
  guard (checkModuleWf m)
  let .returned word .. ← evalModule 2 m xs #[] | none
  let (fast,_) ← evalModulePredecoded 2 m xs #[]
  return (word,fast)

set_option maxRecDepth 16384 in
/-- #tooth. Swapping the two destinations or discarding the high half
    breaks agreement with the exact product of two maximal words. -/
theorem predecoded_wide_product :
    wideResultAt 3 = some (1,1) ∧
    wideResultAt 4 = some (0xfffffffffffffffe,0xfffffffffffffffe) := by decide +kernel

#trjitt_verify_axioms predecoded_wide_product

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 131072 in
/-- The first released slot is issued again. The shared leaf survives
    with one reference and the reused root keeps its address. -/
theorem treeLifecycle_eval_witness :
    (match evalModulePredecoded 4300 treeLifecycleModule [] (mkFreshHeapArenas 2048 64) with
     | some (rv, b0 :: _) =>
       let acAfterReuse  := rv &&& 0xFF
       let whAfterReuse  := (rv >>> 8) &&& 0xFF
       let steps1        := (rv >>> 16) &&& 0xFF
       let whAfterDrain1 := (rv >>> 24) &&& 0xFF
       let steps2        := (rv >>> 32) &&& 0xFF
       let recycledNode  := rv >>> 40
       let sharedLeafHdr := fastReadU64List b0 1280
       let reusedRootHdr := fastReadU64List b0 1664
       let recycledHdr   := fastReadU64List b0 1344
       acAfterReuse == 7 &&
       whAfterReuse == 2 &&
       steps1 == 2 &&
       whAfterDrain1 == 1 &&
       steps2 == 3 &&
       recycledNode == 1344 &&
       fastReadU64List b0 offBumpPtr.toNat == 2048 &&
       fastReadU64List b0 offWorkHead.toNat == 0 &&
       fastReadU64List b0 offAllocCount.toNat == 8 &&
       fastReadU64List b0 offReuseCount.toNat == 1 &&
       fastReadU64List b0 offDropSteps.toNat == 5 &&
       fastReadU64List b0 (256 + offLease.toNat) == 4028 &&
       unpackHdrRc sharedLeafHdr == 1 &&
       unpackHdrTag sharedLeafHdr == 10 &&
       unpackHdrRc reusedRootHdr == 1 &&
       unpackHdrTag reusedRootHdr == 77 &&
       unpackHdrRc recycledHdr == 1 &&
       unpackHdrTag recycledHdr == 88
     | _ => false) = true := by decide +kernel

#trjitt_verify_axioms treeLifecycle_eval_witness

/-! ## 8. `#tooth` Negative / Mutation Refusal Witnesses -/

/-- Mutated `SlabModel` (`#tooth` #1): off-by-one-word bump corruption causing block `[144, 168)`
    to overlap live block `[128, 152)` on `[144, 152)`. -/
def mutatedOverlappingSlab : SlabModel :=
  { bumpPtr     := 176
    heapLimit   := 4096
    blocks      := [
      { addr := 144, nfields := 2, kind := .freeEntry },
      { addr := 128, nfields := 2, kind := .live 1 10 [] }
    ]
    freeEntries := [(1, 144)] }

/-- `#tooth` refusal witness #1: overlapping live & free-list blocks are deterministically rejected. -/
theorem tooth_overlapping_slab_refused :
    checkSlabDisjoint mutatedOverlappingSlab = false := rfl

#trjitt_verify_axioms tooth_overlapping_slab_refused

/-- Mutated `SlabModel` (`#tooth` #2): double-free / use-after-free corruption placing a `.live`
    block's address `128` onto `freeEntries`. -/
def mutatedLiveOnFreeListSlab : SlabModel :=
  { bumpPtr     := 152
    heapLimit   := 4096
    blocks      := [{ addr := 128, nfields := 2, kind := .live 1 10 [] }]
    freeEntries := [(1, 128)] }

/-- `#tooth` refusal witness #2: a live object aliased onto a size-class free list is rejected. -/
theorem tooth_live_on_freelist_refused :
    checkSlabDisjoint mutatedLiveOnFreeListSlab = false := rfl

#trjitt_verify_axioms tooth_live_on_freelist_refused

/-- Mutated `freeShellFunc` reusing stale linear arena token `bFree.tokP` after `sliceStore`
    already consumed `bFree.tokP → tok1`! -/
def mutatedStaleTokFreeShellFunc : SinterFunc :=
  SinterFunc.ofSlots "mach_free_shell_stale_tok" 1 .i64
    #[.i64, .tok, .i64, .tok, .tok, .i64]
    #[{ startOp := 0, endOp := 5, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.const64 .i64 2 0,
      .sliceStore .w64 3 heapViewId 0 2 1 0, -- consumes linear token 1 -> 3
      .sliceStore .w64 4 heapViewId 0 2 1 8, -- STALE linear token 1 reused!
      .const64 .i64 5 0,
      .ret .i64 5 4]
    #[0]

/-- Mutated `allocatorModule` (`#tooth` #3): replaces `proc 5` (`freeShellFunc`) with
    `mutatedStaleTokFreeShellFunc` violating `WireQty.one` linear arena-token threading. -/
def mutatedAllocatorModule : SinterModule :=
  { funcs := runtimeFuncs.set! procFreeShellIdx.toNat mutatedStaleTokFreeShellFunc
    entryFunc := procDrainDropsIdx }

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 131072 in
/-- `#tooth` refusal witness #3: reusing a stale `WireQty.one` arena token inside `allocatorModule`
    is statically rejected by `checkModuleWf`. -/
theorem tooth_stale_tok_allocator_refused :
    checkModuleWf mutatedAllocatorModule = false := by decide +kernel

#trjitt_verify_axioms tooth_stale_tok_allocator_refused

/-! ## Packed positive and mutation witnesses -/

open AllocBuildM in
private def scanDriver (reset : Bool) : SinterFunc :=
  buildProc "scan_driver" 0 do
    let entry ← reserveBlock
    enterBlock entry
    let z ← constI64 0
    let layout ← constI64 0x101
    let child ← callI64 procAllocIdx [z,z]
    let _ ← callI64 procDupIdx [child]
    let victim ← callI64 procAllocIdx [z,z]
    let _ ← callI64 procDupIdx [victim]
    let obj ← callI64 procAllocIdx [z,layout]
    store64 heapViewId obj child 8
    store64 heapViewId obj victim 16
    if reset then
      let _ ← callI64 procResetIdx [obj]
      pure ()
    else
      let _ ← callI64 procDropLazyIdx [obj]
      let _ ← callI64 procDrainDropsIdx [← constI64 1]
      pure ()
    let realRc ← load64 heapViewId child
    let victimRc ← load64 heapViewId victim
    endRet (← alu .or64 realRc (← aluI .shl64 victimRc 8))

private def scanTrial (reset mutate : Bool) : Option UInt64 :=
  let funcs := if mutate then
      runtimeFuncs.set! procDrainDropsIdx.toNat (buildDrain fun hdr => do
        AllocBuildM.totalFields (← AllocBuildM.aluI .lshr64 hdr 48))
    else runtimeFuncs
  let m : SinterModule := { funcs := funcs.push (scanDriver reset), entryFunc := funcs.size.toUInt16 }
  (evalModulePredecoded 2300 m [] (mkFreshHeapArenas 2048 64)).map Prod.fst

set_option maxRecDepth 131072 in
set_option maxHeartbeats 12000000 in
/-- The raw word is literally a live, aligned heap address. Reset and
    drain decrement the scanned child from two to one, leaving the raw
    victim at two. #tooth Changing only the bound corrupts that victim. -/
theorem tooth_raw_alias :
    scanTrial true false = some 0x201 ∧ scanTrial false false = some 0x201 ∧
    scanTrial false true = some 0x101 := by decide +kernel

#trjitt_verify_axioms tooth_raw_alias

open AllocBuildM in
private def sharedDriver (publish : Bool) : SinterFunc :=
  buildProc "shared_driver" 0 do
    let entry ← reserveBlock
    enterBlock entry
    let p ← callI64 procAllocIdx [← constI64 77, ← constI64 0x100]
    if publish then
      let _ ← callI64 procPromoteSharedIdx [p]
      pure ()
    let _ ← callI64 procDupIdx [p]
    let _ ← callI64 procDropLazyIdx [p]
    let _ ← callI64 procDropLazyIdx [p]
    endRet (← load64 heapViewId p)

private def sharedTrial (publish : Bool) : Option (UInt64 × UInt64 × UInt64) := do
  let m : SinterModule :=
    { funcs := runtimeFuncs.push (sharedDriver publish), entryFunc := runtimeFuncs.size.toUInt16 }
  let (hdr,heap :: _) ← evalModulePredecoded 1600 m [] (mkFreshHeapArenas 2048 64) | none
  return (hdr, fastReadU64List heap 16, fastReadU64List heap (256 + offOwned.toNat) &&& 1)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 12000000 in
/-- #tooth The same zero header without promotion is a pending local
    drop. Only publication clears ownership and suppresses enqueue. -/
theorem tooth_shared_vs_queued :
    sharedTrial true = some (packSplitHdr 0 77 0 1,0,0) ∧
    sharedTrial false = some (packSplitHdr 0 77 0 1,1,1) := by decide +kernel

#trjitt_verify_axioms tooth_shared_vs_queued

end Sinter.Runtime
