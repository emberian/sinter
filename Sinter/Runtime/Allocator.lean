/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.IncineratorOps
import Sinter.Perceus.ReturnABI
import Sinter.Runtime.BigNat
import Sinter.Runtime.DomainEffects
import Sinter.Runtime.FlightCounters

/-! The shared zero-C heap, bounded lazy-drop worklist and scheduler ABI.
    A positive count denotes local ownership. With count zero the side
    ownership bitmap distinguishes detached, queued or in-transit cells
    from published tracing roots. Only the scheduler may sweep. -/

set_option autoImplicit false

namespace Sinter.Runtime

open Sinter.Ir.Slab
open Sinter.Ir

/-! ## 1. Arena IDs, Control-Block Layout & 64-Bit Header Convention -/

/-- Arena 0 contains the control page followed by aligned segments. -/
def heapViewId : UInt16 := 0

/-- `Arena 1`: Domain ID, result words and bounded LIFO stack of object offsets. -/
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

theorem unpack_packHdr (rc : UInt32) (tag : UInt16) (scan raw : UInt8) :
    let h := packSplitHdr rc tag scan raw
    unpackHdrRc h = rc ∧ unpackHdrTag h = tag ∧
    unpackHdrNumScanFields h = scan ∧ unpackHdrNumRawWords h = raw ∧
    unpackHdrNFields h = scan.toUInt16 + raw.toUInt16 :=
  Perceus.unpack_packSplitObjHdr rc tag scan raw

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
/-- Mutation debt belongs to the segment and resets on reformat. -/
def offRefDebt : UInt32 := 872
def offRemote : UInt32 := 208
def offSeenEpoch : UInt32 := 216
def offDetached : UInt32 := 224
def procLocalFreeIdx : UInt16 := 28
def procDrainRemoteIdx : UInt16 := 29
def procReturnPoolIdx : UInt16 := 30
def procIncinTickIdx : UInt16 := 31
abbrev procStickyDupIdx := Perceus.runtimeStickyDupIdx
def procDiscoverIdx : UInt16 := 33
def procTrialIdx : UInt16 := 34
def procRefTickIdx : UInt16 := 35

def fullSummary : UInt64 := 0xffffffff
def procTakeSpanIdx : UInt16 := 18
def procPoolIdx : UInt16 := 19
def procSatbLogIdx : UInt16 := Perceus.runtimeSatbLogIdx
def procBarrierIdx : UInt16 := 21
def procShadeIdx : UInt16 := 22
def procMarkIdx : UInt16 := 23
def procRootsIdx : UInt16 := 24
def procTickIdx : UInt16 := 25
def procFieldsIdx : UInt16 := 26
def procLogsIdx : UInt16 := 27

namespace AllocBuildM

-- View 1 is private. Its first word carries the domain number, then
-- the private result area and the drop stack. The first segment reserves 64 cache-separated rows
-- for class heads and counters. Compact heaps use row zero only.
private def domain (z : VReg) : AllocBuildM VReg := do
  aluI .and64 (← load64 worklistViewId z) 63

private def row (id : VReg) : AllocBuildM VReg := aluI .shl64 id 8

private def localRow (z : VReg) : AllocBuildM VReg := do row (← domain z)

-- Class shift of a header followed by n payload words.
private def slotShift (n small : VReg) : AllocBuildM VReg := do
  let positive ← aluI .or64 n 1
  let normal ← alu .sub64 (← constI64 67) (← alu .clz64 positive positive)
  let six ← constI64 6
  sel (← alu .and64 small (← cmp .ult normal six)) six normal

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
    write. A lease miss pays for up to two words of deferred nodes before
    claiming a word or growing the heap. Keep the final 64-node OOM retry
    separate. A node may itself scan a variable number of array elements. -/
private def buildAlloc (profileHeap : Bool) : SinterFunc :=
  buildProc "mach_alloc_obj" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let route ← reserveBlock
    let active ← reserveBlock [.i64]
    let collect ← reserveBlock
    let drain ← reserveBlock
    let retry ← reserveBlock
    let grow ← reserveBlock
    let compact ← reserveBlock
    let normalHeap ← reserveBlock
    let format ← reserveBlock [.i64,.i64]
    let pressure ← reserveBlock
    let init ← reserveBlock [.i64]
    let publish ← reserveBlock
    let compactPublish ← reserveBlock
    let linkFresh ← reserveBlock
    let refill ← reserveBlock [.i64]
    let claim ← reserveBlock
    let pop ← reserveBlock [.i64,.i64,.i64]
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
    let shift ← slotShift n small
    let owner ← domain z
    let localBase ← row owner
    let head ← classHead shift localBase
    let first ← load64 heapViewId head
    endBrCond first active [first] collect []

    -- The last pop may have unlinked the segment. Both misses use one
    -- budget. A warm lease bypasses even the worklist load.
    enterBlock active
    let current := active.params[0]!
    let remaining ← load64 heapViewId current offLease
    let cursor ← load64 heapViewId current offCursor
    endBrCond remaining pop [remaining,cursor,current] collect []

    enterBlock collect
    endBrCond (← load64 heapViewId localBase offWorkHead) drain [] retry []
    enterBlock drain
    let _ ← callI64 procDrainDropsIdx [← constI64 128]
    endBr retry []

    -- Either drain can relink a retired segment. Reload the class head
    -- before growing, and read its summary only after both drains.
    enterBlock retry
    let _ ← callI64 procDrainRemoteIdx [owner]
    let found ← load64 heapViewId head
    endBrCond found refill [found] grow []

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
    endBrCond recycled refill [recycled] fail []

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
    store64 0 fresh z offRefDebt
    endBrCond small compactPublish [] linkFresh []
    enterBlock compactPublish
    store64 0 z stop offBumpPtr
    store64 0 z fresh offFirst
    store64 0 z z offFreeSegPool
    endBr linkFresh []
    enterBlock linkFresh
    store64 heapViewId head fresh
    endBr refill [fresh]

    enterBlock refill
    let seg := refill.params[0]!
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
    endBr pop [free,baseSlot,seg]

    enterBlock pop
    let seg := pop.params[2]!
    let m := pop.params[0]!
    let bit ← alu .ctz64 m m
    let rest ← alu .blsr64 m m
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
    if profileHeap then
      let _ ← callI64 Flight.allocIdx [shift,tag,n]
    let tagSh ← aluI .shl64 (← aluI .and64 tag 65535) 32
    store64 heapViewId out (← alu .or64 (← alu .or64 one tagSh) (← aluI .shl64 layout 48))
    endRet out

    enterBlock fail
    endTrap 10

def allocObjFunc : SinterFunc := buildAlloc false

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
/-- Only the plain checked increment is an exact match for the native
    retain stencil. The public entry also checks the sharing threshold. -/
private def buildDup (sticky : Bool) : SinterFunc :=
  buildProc (if sticky then "mach_dup_val" else "mach_dup_local") 1 do
    let (val,_,hdr) ← countedBox true
    let inc ← reserveBlock
    let fail ← reserveBlock
    endBrCond (← cmp .eq hdr (← constI64 0xffffffff) true) fail [] inc []
    enterBlock inc
    let next ← aluI .add64 hdr 1
    store64 heapViewId val next
    if sticky then
      let promote ← reserveBlock
      let done ← reserveBlock
      endBrCond (← cmp .uge next (← constI64 Perceus.stickyRc) true) promote [] done []
      enterBlock fail
      endTrap 11
      enterBlock promote
      let _ ← callI64 procPromoteSharedIdx [val]
      endBr done []
      enterBlock done
      endRet val
    else
      endRet val
      enterBlock fail
      endTrap 11

def dupValFunc : SinterFunc := buildDup false
def stickyDupFunc : SinterFunc := buildDup true

open AllocBuildM in
/-- Only the last local reference can enqueue. Check worklist capacity
    before touching the header, so a full view cannot wrap and lose work. -/
private def buildDrop (process : Bool) (profileHeap := false) : SinterFunc :=
  buildProc "mach_drop_lazy" 1 do
    let (val,z,hdr) ← countedBox false
    let dec ← reserveBlock
    let last ← reserveBlock
    let push ← reserveBlock
    -- Keep block IDs in emission order, including the optional FD finalizer.
    let close ← if process then do pure (some (← reserveBlock, ← reserveBlock)) else pure none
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
    endBrCond (← cmp .ult (← aluI .add64 head (Perceus.ReturnABI.dropBase / 8)) cap) push [] fail []
    enterBlock push
    if let some (closeFd, enqueue) := close then
      -- Finalize exactly once, including handles reached through a dropped
      -- aggregate. The port borrows val and leaves the buffer to the drain.
      let handle ← constI64 (packSplitHdr 1 Perceus.handleObjTag 1 2)
      endBrCond (← cmp .eq hdr handle) closeFd [] enqueue []
      enterBlock closeFd
      let op ← constI64 Perceus.ProcessOp.closeHandle.code.toUInt64
      let _ ← callI64 Perceus.runtimeProcessIdx [op,val,z]
      endBr enqueue []
      enterBlock enqueue
    store64 heapViewId val (← aluI .sub64 hdr 1)
    store64 worklistViewId (← aluI .shl64 head 3) val Perceus.ReturnABI.dropBase
    let depth ← aluI .add64 head 1
    store64 heapViewId base depth offWorkHead
    if profileHeap then
      let _ ← callI64 Flight.queueIdx [depth]
    endRet one
    enterBlock fail
    endTrap 12

def dropLazyFunc : SinterFunc := buildDrop false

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
    If `reuseTok ≥ 128`, `(reuseTok &&& 1) == 0`, and both payload counts have the same bit length:
    writes new header `1 ||| (tag <<< 32) ||| (layout <<< 48)` in place at `Arena0[reuseTok]`
    (`0` increment to `allocCount`!) and returns `reuseTok`.
    Otherwise recycles `reuseTok` (if boxed) via `proc 5` (`mach_free_shell`) and tail-calls
    `proc 0` (`mach_alloc_obj(tag, layout)`). -/
private def buildReuse (profileHeap : Bool) : SinterFunc :=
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
    -- CLZ distinguishes zero from all regular payload classes. Compact
    -- heaps can only round up, so this credit works on either heap.
    let same ← cmp .eq (← alu .clz64 shellNf shellNf) (← alu .clz64 nfields nfields)
    let matchNf ← alu .and64 same (← cmp .ule layout (← constI64 0xFFFF))
    endBrCond matchNf bReuseHit [] bFreeMiss []

    enterBlock bReuseHit
    if profileHeap then Flight.tick .reuseHits
    let tag16 ← aluI .and64 tag 0xFFFF
    let tagSh ← aluI .shl64 tag16 32
    let nfSh  ← aluI .shl64 layout 48
    let hdr   ← alu .or64 (← alu .or64 cOne tagSh) nfSh
    store64 heapViewId reuseTok hdr 0
    endRet reuseTok

    enterBlock bFreeMiss
    if profileHeap then Flight.tick .reuseMismatch
    let _ ← callI64 procFreeShellIdx [reuseTok]
    endBr bFallback []

    enterBlock bFallback
    if profileHeap then Flight.tick .reuseMisses
    endTailCall procAllocIdx [tag, layout]

def reuseOrAllocFunc : SinterFunc := buildReuse false

open AllocBuildM in
/-- Release a detached shell or a uniquely consumed closure. Clearing an
    active word flushes its unused reservations in the same three stores.
    Traced cells have no ownership bit and cannot enter the free path. -/
private def buildLocalFree (profileHeap : Bool) : SinterFunc :=
  buildProc "mach_incin_local_free" 1 do
    let entry ← reserveBlock [.i64]
    let inspect ← reserveBlock
    let release ← reserveBlock
    let large ← reserveBlock
    let regular ← reserveBlock
    let push ← reserveBlock
    let flush ← reserveBlock
    let clearMarks ← reserveBlock
    let finish ← reserveBlock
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
    let shift ← load64 0 seg offShift
    let start ← alu .add64 seg (← load64 0 seg offPayload)
    let slot ← alu .lshr64 (← alu .sub64 ptr start) shift
    let word ← aluI .lshr64 slot 6
    let addr ← alu .add64 seg (← aluI .shl64 word 3)
    let bit ← alu .shl64 one slot
    let owned ← load64 heapViewId addr offOwned
    endBrCond (← alu .and64 owned bit) release [] done []

    enterBlock release
    if profileHeap then
      let _ ← callI64 Flight.freeIdx [shift,ptr]
    endBrCond (← cmp .eq shift (← constI64 13)) large [] regular []
    enterBlock large
    store64 0 seg z
    store64 0 seg z offOwned
    let _ ← callI64 procPoolIdx [seg]
    endRet z
    enterBlock regular
    let cursor ← load64 heapViewId seg offCursor
    let same ← cmp .eq (← aluI .lshr64 cursor 6) word
    let remaining ← load64 heapViewId seg offLease
    let active ← sel same remaining z
    let marks ← acquire heapViewId addr offMarks
    -- An outlined shell release can return to the current word just
    -- like the inline one. Never resurrect a retired lease or carry
    -- a marked slot into a subsequent allocation.
    endBrCond (← sel (← alu .and64 marks bit) z active) push [] flush []
    enterBlock push
    store64 0 seg (← alu .or64 remaining bit) offLease
    endRet z
    enterBlock flush
    let summary ← load64 heapViewId seg offSummary
    let remove ← alu .or64 bit active
    let keep ← negateBits remove
    clearBits addr keep 0
    store64 heapViewId addr (← alu .and64 owned keep) offOwned
    -- The owner and unused reservations cannot be new tracing roots.
    -- An already-clear mask needs no locked write. When any bit is
    -- set, retain the atomic AND to preserve concurrent sibling marks.
    endBrCond (← alu .and64 marks remove) clearMarks [] finish []
    enterBlock clearMarks
    let _ ← fetch .and64 0 addr keep offMarks
    endBr finish
    enterBlock finish
    store64 heapViewId seg (← sel same z remaining) offLease
    setSummary seg (← alu .and64 summary (← negateBits (← alu .shl64 one word)))
    endBrCond (← retired summary remaining) link [] done []

    enterBlock link
    relink seg
    endBr done []
    enterBlock done
    endRet z

def localFreeShellFunc : SinterFunc := buildLocalFree false

namespace AllocBuildM

/-- Return through the owner's active lease without calling the generic
    release routine. Keep the slot for an open-word check on a miss. -/
private def tryLease (seg ptr cZero : VReg) (bCheck bReturn bFree : BlkHandle)
    (profileHeap : Bool) : AllocBuildM VReg := do
  let lease ← load64 0 seg offLease
  let cursor ← load64 0 seg offCursor
  let slot ← slotOf seg ptr
  -- Only the head can have a nonempty lease. A dedicated extent has
  -- no lease. Retired heads need the ordinary relink on first free.
  let same ← cmp .ult (← alu .sub64 slot cursor) (← constI64 64)
  endBrCond (← sel same lease cZero) bCheck [] bFree []
  enterBlock bCheck
  let addr ← alu .add64 seg (← aluI .lshr64 cursor 3)
  let bit ← alu .shl64 (← constI64 1) slot
  let owned ← load64 0 addr offOwned
  let marks ← acquire 0 addr offMarks
  let privateBits ← alu .and64 owned (← negateBits marks)
  endBrCond (← alu .and64 privateBits bit) bReturn [] bFree []
  enterBlock bReturn
  if profileHeap then
    let _ ← callI64 Flight.freeIdx [← load64 0 seg offShift,ptr]
  -- Both maps still reserve the word. Root scan and sweep flush the
  -- remainder before enumerating live slots, just as for a fresh claim.
  store64 0 seg (← alu .or64 lease bit) offLease
  return slot

private def tryOpen (seg slot : VReg) (bOpened bSlow : BlkHandle) : AllocBuildM VReg := do
  -- On a lease miss, a batch often returns many adjacent slots to
  -- the same word. Once that word is open, neither summary changes.
  -- Retired segments and dedicated extents have no open word.
  -- A word with a live lease is also full in the summary. A
  -- lease in a different word requires no change to the cursor.
  let word ← aluI .lshr64 slot 6
  let available ← load64 0 seg offNonFullSummary
  endBrCond (← alu .and64 available (← alu .shl64 (← constI64 1) word)) bOpened [] bSlow []
  return word

private def clearOpen (seg ptr word slot : VReg) (bOpened bClear bSlow : BlkHandle)
    (profileHeap : Bool) : AllocBuildM Unit := do
  enterBlock bOpened
  let addr ← alu .add64 seg (← aluI .shl64 word 3)
  let bit ← alu .shl64 (← constI64 1) slot
  let owned ← load64 0 addr offOwned
  let marks ← acquire 0 addr offMarks
  let privateBits ← alu .and64 owned (← negateBits marks)
  endBrCond (← alu .and64 privateBits bit) bClear [] bSlow []
  enterBlock bClear
  if profileHeap then
    let _ ← callI64 Flight.freeIdx [← load64 0 seg offShift,ptr]
  let keep ← negateBits bit
  clearBits addr keep 0
  store64 0 addr (← alu .and64 owned keep) offOwned

end AllocBuildM

open AllocBuildM in
/-- Only the owner edits its allocation map. The last remote reference
    has already dropped the children, so its first payload word is free
    for the link. Only an empty-to-nonempty push schedules the segment. -/
private def buildFreeShell (profileHeap : Bool) : SinterFunc :=
  buildProc "mach_free_shell" 1 do
    let entry ← reserveBlock [.i64]
    let inspect ← reserveBlock
    let localFree ← reserveBlock
    let check ← reserveBlock
    let push ← reserveBlock
    let openWord ← reserveBlock
    let opened ← reserveBlock
    let clear ← reserveBlock
    let slow ← reserveBlock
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
    let slot ← tryLease seg ptr z check push openWord profileHeap
    endRet z
    enterBlock openWord
    let word ← tryOpen seg slot opened slow
    clearOpen seg ptr word slot opened clear slow profileHeap
    endRet z
    enterBlock slow
    endTailCall procLocalFreeIdx [ptr]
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

def freeShellFunc := buildFreeShell false

open AllocBuildM in
/-- Batch detach avoids reading a potentially recycled next pointer in
    a Treiber pop. Read the notification link before opening a new batch. -/
def drainRemoteFunc : SinterFunc :=
  buildProc "mach_incin_drain_remote" 1 do
    let entry ← reserveBlock [.i64]
    let detach ← reserveBlock
    let loop ← reserveBlock [.i64]
    let take ← reserveBlock
    let batch ← reserveBlock [.i64]
    let release ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    let z ← constI64 0
    let base ← row entry.params[0]!
    -- An empty drain linearizes at the acquire. A subsequent producer
    -- still publishes its segment for the next drain.
    endBrCond (← acquire 0 base offRemote) detach [] done []
    enterBlock detach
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
/-- Drain at most `maxSteps` nodes from the domain's private worklist.
    Scan fixed fields or a scanned array's initialized elements in order.
    Each observed iteration carries a remaining count and the address one
    word before the next child. Ordinary local releases use the domain
    row already selected on entry. The general drop handles collection,
    process finalizers and worklist overflow. Return one unit of work for
    each recycled shell, independently of its number of children. -/
def buildDrain (bound : VReg → AllocBuildM VReg) (profileHeap := false) : SinterFunc :=
  buildProc "mach_drain_drops" 1 do
    let bEntry    ← reserveBlock [.i64]
    let bOuterHdr ← reserveBlock [.i64]
    let bPopNode  ← reserveBlock []
    let bUnscanned ← reserveBlock
    let bArray    ← reserveBlock
    let bInnerHdr ← reserveBlock [.i64,.i64]
    let bInnerBdy ← reserveBlock []
    let bPointer  ← reserveBlock []
    let bLog      ← reserveBlock
    let bProbe    ← reserveBlock
    let bHeader   ← reserveBlock
    let bTest     ← reserveBlock
    let bDec      ← reserveBlock
    let bLast     ← reserveBlock
    let bRoom     ← reserveBlock
    let bPush     ← reserveBlock
    let bDrop     ← reserveBlock
    let bRecycle  ← reserveBlock
    let bLocal    ← reserveBlock
    let bCheck    ← reserveBlock
    let bReturn   ← reserveBlock
    let bFree     ← reserveBlock
    let bRemote   ← reserveBlock
    let bCount    ← reserveBlock
    let bDone     ← reserveBlock

    enterBlock bEntry
    let maxSteps := bEntry.params[0]!
    let cZero    ← constI64 0
    let baseRow ← localRow cZero
    endBr bOuterHdr [cZero]

    enterBlock bOuterHdr
    let steps := bOuterHdr.params[0]!
    obs 60
    let underCap ← cmp .ult steps maxSteps
    let workHead ← load64 heapViewId baseRow offWorkHead
    let hasWork  ← cmp .ugt workHead cZero
    let cont     ← alu .and64 underCap hasWork
    endBrCond cont bPopNode [] bDone []

    enterBlock bPopNode
    let newHead ← aluI .sub64 workHead 1
    store64 heapViewId baseRow newHead offWorkHead
    let wOff    ← aluI .shl64 newHead 3
    let ptr     ← load64 worklistViewId wOff Perceus.ReturnABI.dropBase
    let hdr     ← load64 heapViewId ptr 0
    let fixed ← bound hdr
    endBrCond fixed bInnerHdr [fixed,ptr] bUnscanned []
    enterBlock bUnscanned
    -- A zero fixed count includes arrays. Only the exact dynamic header
    -- may read a size. Scalar shells and byte buffers skip the scan.
    let dynamic ← cmp .eq (← aluI .lshr64 hdr 32) (← constI64 Perceus.arrayObjTag.toUInt64)
    endBrCond dynamic bArray [] bRecycle []
    enterBlock bArray
    let size ← load64 heapViewId ptr Perceus.ArrayLayout.sizeOff
    let base ← aluI .add64 ptr (Perceus.ArrayLayout.dataOff - 8)
    endBr bInnerHdr [size,base]

    enterBlock bInnerHdr
    let count := bInnerHdr.params[0]!
    let payload := bInnerHdr.params[1]!
    obs 61
    endBrCond count bInnerBdy [] bRecycle []
    enterBlock bInnerBdy
    let childVal ← load64 heapViewId payload 8
    let remaining ← aluI .sub64 count 1
    let nextPayload ← aluI .add64 payload 8
    -- Tagged immediates cannot be candidates for either operation.
    endBrCond (← aluI .and64 childVal 1) bInnerHdr [remaining,nextPayload] bPointer []
    enterBlock bPointer
    -- The scan already filtered odd values. Reuse its private domain
    -- row across sibling releases. During collection, log the outgoing
    -- edge before taking the original release path.
    endBrCond (← acquire 0 cZero offGcPhase) bLog [] bProbe []
    enterBlock bLog
    let _ ← callI64 procSatbLogIdx [childVal]
    endBr bDrop
    enterBlock bProbe
    endBrCond (← cmp .ult childVal (← constI64 heapDataStart))
      bInnerHdr [remaining,nextPayload] bHeader []
    enterBlock bHeader
    let childHdr ← load64 heapViewId childVal
    endBrCond (← cmp .eq childHdr cZero true)
      bInnerHdr [remaining,nextPayload] bTest []
    enterBlock bTest
    endBrCond (← cmp .eq childHdr (← constI64 1) true) bLast [] bDec []
    enterBlock bDec
    store64 heapViewId childVal (← aluI .sub64 childHdr 1)
    endBr bInnerHdr [remaining,nextPayload]
    enterBlock bLast
    -- Process builds finalize handles exactly once on the generic
    -- path. Full worklists retain the same pre-write overflow trap.
    let handle ← constI64 (packSplitHdr 1 Perceus.handleObjTag 1 2)
    endBrCond (← cmp .eq childHdr handle) bDrop [] bRoom []
    enterBlock bRoom
    let head ← load64 heapViewId baseRow offWorkHead
    let cap ← aluI .lshr64 (← viewSize worklistViewId) 3
    let room ← cmp .ult (← aluI .add64 head (Perceus.ReturnABI.dropBase / 8)) cap
    endBrCond room bPush [] bDrop []
    enterBlock bPush
    store64 heapViewId childVal (← aluI .sub64 childHdr 1)
    store64 worklistViewId (← aluI .shl64 head 3) childVal Perceus.ReturnABI.dropBase
    let depth ← aluI .add64 head 1
    store64 heapViewId baseRow depth offWorkHead
    if profileHeap then
      let _ ← callI64 Flight.queueIdx [depth]
    endBr bInnerHdr [remaining,nextPayload]
    enterBlock bDrop
    let _ ← callI64 procDropLazyIdx [childVal]
    endBr bInnerHdr [remaining,nextPayload]

    enterBlock bRecycle
    -- The work stack contains only last references. Check the owner
    -- before touching its private cursor, lease or ownership bitmap.
    let seg ← segmentOf ptr
    let ownerRow ← row (← load64 0 seg offOwnerDomain)
    endBrCond (← cmp .eq ownerRow baseRow) bLocal [] bRemote []
    enterBlock bLocal
    let slot ← tryLease seg ptr cZero bCheck bReturn bFree profileHeap
    endBr bCount
    let bOpened ← reserveBlock
    let bClear ← reserveBlock
    let bSlow ← reserveBlock
    let bAfter ← reserveBlock
    -- Each cold exit falls into a local count block. Reusing the
    -- earlier bCount here would introduce an unobserved back edge.
    let countStep : AllocBuildM Unit := do
      let oldDrp  ← load64 heapViewId baseRow offDropSteps
      let newDrp  ← aluI .add64 oldDrp 1
      store64 heapViewId baseRow newDrp offDropSteps
      let steps1  ← aluI .add64 steps 1
      endBr bOuterHdr [steps1]
    enterBlock bFree
    let word ← tryOpen seg slot bOpened bSlow
    enterBlock bRemote
    let _ ← callI64 procFreeShellIdx [ptr]
    endBr bCount
    enterBlock bCount
    countStep

    enterBlock bDone
    -- Only the host's unlimited drain is a final safepoint. Keep all
    -- finite worklist budgets independent of the size of the heap.
    let collect ← reserveBlock
    let ret ← reserveBlock
    endBrCond (← cmp .eq maxSteps (← constI64 IncineratorGc.allOnes)) collect [] ret []
    clearOpen seg ptr word slot bOpened bClear bSlow profileHeap
    endBr bAfter
    enterBlock bSlow
    let _ ← callI64 procLocalFreeIdx [ptr]
    endBr bAfter
    enterBlock bAfter
    countStep
    enterBlock collect
    let _ ← callI64 procIncinTickIdx [← constI64 Perceus.refTickTag]
    endBr ret []
    enterBlock ret
    endRet steps

def drainDropsFunc : SinterFunc := buildDrain AllocBuildM.scanBound

/-! ## Local tracing for two-view executables

Until a scheduler registers its first participant there is no root row,
gray stack or global handshake. At a Ref mutation boundary the counts
still include every external owner. Discover only the graph reachable
from live cells, then subtract its internal edges. A positive remainder
is an exact root, even when the owner lives in an unspilled register.
The other entry to discovery publishes a complete immutable graph.

The unused suffix of the private drop stack holds 16-byte records. The
first word is the object address. The second is the rollback header,
then the live queue. There are no calls into the mutator during a trial.
A short work view leaves the graph counted and the pending drops intact.
-/

namespace AllocBuildM

private def scratchStart (z : VReg) : AllocBuildM VReg := do
  aluI .add64 (← aluI .shl64 (← load64 0 (← localRow z) offWorkHead) 3) Perceus.ReturnABI.dropBase

private def rememberNode (pos p hdr : VReg) : AllocBuildM VReg := do
  store64 worklistViewId pos p
  store64 worklistViewId pos hdr 8
  -- RC zero is a temporary visited bit. Keep ownership until commit.
  store64 0 p (← alu .and64 hdr (← constI64 0xffffffff00000000))
  aluI .add64 pos 16

private def ownership (p : VReg) : AllocBuildM (VReg × VReg) := do
  let seg ← segmentOf p
  let slot ← slotOf seg p
  return (← wordAddr seg slot, ← alu .shl64 (← constI64 1) slot)

private def unpin (p : VReg) : AllocBuildM Unit := do
  let (addr, bit) ← ownership p
  clearBits addr (← negateBits bit) offOwned

end AllocBuildM

open AllocBuildM in
/-- Publish an allocated object, preserving its tag and both counts.
    Explicit publication still requires pre-published children. Sticky
    retention discovers the transitive closure on an idle local heap.
    No object becomes visible to tracing until discovery succeeds. -/
def promoteSharedRc0Func : SinterFunc :=
  buildProc "mach_promote_shared_rc0" 1 do
    let entry ← reserveBlock [.i64]
    let inspect ← reserveBlock
    let ownerCheck ← reserveBlock
    let owned ← reserveBlock
    let policy ← reserveBlock
    let automatic ← reserveBlock
    let stage ← reserveBlock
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
    endBrCond isOwned policy [] done []
    enterBlock policy
    let layout ← aluI .lshr64 hdr 32
    let mutableCell ← cmp .eq layout (← constI64 (packHdr 0 Perceus.refObjTag 1 >>> 32))
    let finalizer ← cmp .eq layout (← constI64 (packSplitHdr 0 Perceus.handleObjTag 1 2 >>> 32))
    endBrCond (← alu .or64 mutableCell finalizer) done [] automatic []
    enterBlock automatic
    let start ← scratchStart z
    let room ← cmp .ule (← aluI .add64 start 16) (← viewSize worklistViewId)
    let high ← cmp .uge hdr (← constI64 Perceus.stickyRc) true
    endBrCond (← alu .and64 high room) stage [] goScan []
    enterBlock stage
    let _ ← callI64 procDiscoverIdx [start,start,ptr]
    endBr done []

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
    -- A marker observing this RC-zero transition also acquires the
    -- initialized object and segment layout. Ownership stays private.
    publishWord heapViewId ptr (← alu .and64 hdr (← constI64 0xffffffff00000000))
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

open Sinter.Isa.FloatSimd in
private def sweepPairs (seg z ones : VReg) (fold finish : BlkHandle) :
    AllocBuildM (VReg × VReg) := do
  let zero ← freshReg .v128
  emit (.fpSimd FpSimdOp.i64x2Splat.code zero z noReg noReg 0)
  endBr fold [← constI64 256,z,z]
  enterBlock fold
  obs 132
  let disp ← aluI .sub64 fold.params[0]! 16
  let addr ← alu .add64 seg disp
  let rs ← mapFreshRegs [.v128,.v128,.v128,.v128,.v128,.tok,.tok,.i64,.i64]
  (IncineratorFastInline.sweepPairAt addr zero (← peekLiveTok) rs[0]! 0).forM emit
  setLiveTok rs[6]!
  let lo := rs[7]!
  let hi := rs[8]!
  let pair ← alu .or64 (← cmp .eq lo ones) (← aluI .shl64 (← cmp .eq hi ones) 1)
  let summary ← alu .or64 (← aluI .shl64 fold.params[1]! 2) pair
  let bits ← alu .add64 (← alu .popcnt64 lo lo) (← alu .popcnt64 hi hi)
  let total ← alu .add64 fold.params[2]! bits
  endBrCond disp fold [disp,summary,total] finish []
  enterBlock finish
  return (summary,total)

end AllocBuildM

open AllocBuildM Sinter.Isa.FloatSimd in
/-- Flush first. All 2048 - capacity sentinels stay set. Count bits
    directly in each swept pair and compare once against that baseline.
    Visit high words first so summary formation needs only fixed shifts. -/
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
    let (summary,total) ← sweepPairs seg z ones fold finish
    let occupied ← cmp .ne total (← alu .sub64 (← constI64 2048) cap)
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

/-! ## Owner-local traced leaves

A scoped leaf cannot be stored or passed on. At a refill the compiler
can supply one other live leaf. No general stack scan, SATB buffer or
gray stack is needed. The low three frame bits remain scratch occupancy.
The compiler excludes any call or jump that could carry a leaf across
an unregistered safepoint.

The owner leases a 32 KiB extent. Shift zero excludes it from the shared
walk, exactly as for an extent detached from the pool. It is never on a
class list and the physical walk can always advance by offSpan. There is
no dependency on scheduler views in a standalone process.
-/

def offTraceHead : UInt32 := 240
def offTraceLimit : UInt32 := 248

open AllocBuildM in
/-- Cold path for a traced lease. Each call either bumps a virgin segment
    or sweeps just one exhausted segment. Reserve each free run up to the
    next live slot so the mutator can bump without touching any bitmap. -/
def incinTickFunc : SinterFunc :=
  buildProc "mach_incin_tick" 1 do
    let entry ← reserveBlock [.i64]
    let refs ← reserveBlock
    let leaf ← reserveBlock
    let normal ← reserveBlock
    let check ← reserveBlock
    let grow ← reserveBlock
    let init ← reserveBlock [.i64]
    let virgin ← reserveBlock
    let sweep ← reserveBlock
    let fold ← reserveBlock [.i64,.i64,.i64]
    let finish ← reserveBlock
    let claim ← reserveBlock [.i64]
    let lease ← reserveBlock [.i64,.i64]
    let compact ← reserveBlock
    let scratch ← reserveBlock
    let fail ← reserveBlock
    enterBlock entry
    let z ← constI64 0
    let ones ← constI64 IncineratorGc.allOnes
    let root := entry.params[0]!
    -- Low bits 010 are disjoint from both aligned leaves and scalars.
    let mode ← constI64 Perceus.refTickTag
    endBrCond (← cmp .eq (← aluI .and64 root 7) mode) refs [] leaf []
    enterBlock refs
    endRet (← callI64 procRefTickIdx [← alu .sub64 root mode])
    enterBlock leaf
    let len ← load64 0 z offHeapLimit
    endBrCond (← cmp .uge len (← constI64 65536)) normal [] compact []
    enterBlock normal
    let id ← domain z
    let base ← row id
    let endPtr ← load64 0 base offTraceLimit
    let seg ← alu .and64 (← aluI .sub64 endPtr 1) (← constI64 IncineratorGc.segBaseMask)
    endBrCond endPtr check [] grow []
    enterBlock check
    let avail ← load64 0 seg offNonFullSummary
    endBrCond avail claim [avail] sweep []
    enterBlock grow
    let fresh ← callI64 procTakeSpanIdx [← constI64 32768]
    endBrCond fresh init [z] fail []
    enterBlock init
    obs 164
    let i := init.params[0]!
    let addr ← alu .add64 fresh i
    let mask ← sel (← cmp .ult i (← constI64 56)) z
      (← sel (← cmp .eq i (← constI64 56)) (← constI64 0xffff000000000000) ones)
    store64 0 addr ones
    store64 0 addr mask offOwned
    store64 0 addr z offMarks
    let j ← aluI .add64 i 8
    endBrCond (← cmp .ult j (← constI64 256)) init [j] virgin []
    enterBlock virgin
    store64 0 fresh z offShift
    store64 0 fresh (← constI64 32768) offSpan
    store64 0 fresh (← constI64 496) offCapacity
    store64 0 fresh (← constI64 1024) offPayload
    store64 0 fresh id offOwnerDomain
    setSummary fresh (← constI64 fullSummary)
    endBr lease [← aluI .add64 fresh 1024,← aluI .add64 fresh 32768]
    enterBlock sweep
    -- A single live root can pin at most one of the 496 slots.
    -- Unsigned subtraction also rejects null and addresses below start.
    let slot ← aluI .lshr64 (← aluI .sub64 (← alu .sub64 root seg) 1024) 6
    let here ← cmp .ult slot (← constI64 496)
    let a ← wordAddr seg (← sel here slot z)
    store64 0 a (← alu .shl64 here slot) offMarks
    let (summary, _) ← sweepPairs seg z ones fold finish
    setSummary seg summary
    endBr claim [← alu .xor64 summary (← constI64 fullSummary)]
    enterBlock claim
    let free := claim.params[0]!
    let w ← alu .ctz64 free free
    let word ← alu .add64 seg (← aluI .shl64 w 3)
    let taken ← load64 0 word
    let holes ← negateBits taken
    let first ← alu .ctz64 holes holes
    let tailMask ← alu .shl64 ones first
    let stopBits ← alu .and64 tailMask taken
    let last ← alu .ctz64 stopBits stopBits
    let run ← alu .sub64 last first
    -- XOR of the two tails gives the run even for last == 64.
    let stopMask ← sel stopBits (← alu .shl64 ones last) z
    let bits ← alu .or64 taken (← alu .xor64 tailMask stopMask)
    store64 0 word bits
    let full ← alu .xor64 free (← constI64 fullSummary)
    setSummary seg (← alu .or64 full (← alu .shl64 (← cmp .eq bits ones) w))
    let offset ← alu .add64 (← aluI .shl64 w 12) (← aluI .shl64 first 6)
    let start ← alu .add64 (← aluI .add64 seg 1024) offset
    endBr lease [start,← alu .add64 start (← aluI .shl64 run 6)]
    enterBlock lease
    let ptr := lease.params[0]!
    store64 0 base (← aluI .add64 ptr 64) offTraceHead
    store64 0 base lease.params[1]! offTraceLimit
    endRet ptr
    enterBlock compact
    -- Two disjoint scratch slots fit between the compact segment
    -- metadata and its payload. Never mask a short view onto control.
    let fits ← alu .and64 (← cmp .uge len (← constI64 1280)) (← cmp .ule len (← viewSize 0))
    endBrCond fits scratch [] fail []
    enterBlock scratch
    let first ← constI64 1152
    endRet (← sel (← cmp .eq root first) (← constI64 1216) first)
    enterBlock fail
    endTrap 10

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
  -- Acquire before slotOf reads the segment payload offset and shift.
  let hdr ← acquire 0 ptr
  let seg ← segmentOf ptr
  let i ← slotOf seg ptr
  let addr ← wordAddr seg i
  let bit ← alu .shl64 (← constI64 1) i
  let mask ← sel (← cmp .eq hdr z true) bit z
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
/-- Enqueue each new node once. A failed discovery restores every header
    before returning. In particular a path to a mutable cell blocks sticky
    publication of its ancestors. Handles require the process finalizer. -/
def discoverGraphFunc : SinterFunc :=
  buildProc "mach_incin_discover" 3 do
    let entry ← reserveBlock [.i64,.i64,.i64]
    let guardPhase ← reserveBlock
    let stage ← reserveBlock
    let loop ← reserveBlock [.i64,.i64]
    let inspect ← reserveBlock
    let scan ← reserveBlock
    let array ← reserveBlock
    let range ← reserveBlock [.i64,.i64]
    let fields ← reserveBlock [.i64,.i64]
    let read ← reserveBlock
    let check ← reserveBlock
    let room ← reserveBlock
    let add ← reserveBlock
    let advance ← reserveBlock
    let commit ← reserveBlock
    let finish ← reserveBlock [.i64,.i64,.i64]
    let record ← reserveBlock
    let publish ← reserveBlock
    let restore ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    let base := entry.params[0]!
    let root := entry.params[2]!
    let z ← constI64 0
    let one ← constI64 1
    let cap ← viewSize worklistViewId
    let sticky ← cmp .ne root z
    let owner ← domain z
    endBrCond sticky guardPhase [] loop [base,entry.params[1]!]
    enterBlock guardPhase
    endBrCond (← acquire 0 z offGcPhase) finish [base,base,z] stage []
    enterBlock stage
    endBr loop [base,← rememberNode base root (← load64 0 root)]
    enterBlock loop
    obs 170
    let pos := loop.params[0]!
    let stop := loop.params[1]!
    endBrCond (← cmp .ult pos stop) inspect [] commit []
    enterBlock inspect
    let p ← load64 worklistViewId pos
    let layout ← aluI .lshr64 (← load64 0 p) 32
    let cell ← cmp .eq layout (← constI64 (packHdr 0 Perceus.refObjTag 1 >>> 32))
    let handle ← cmp .eq layout (← constI64 (packSplitHdr 0 Perceus.handleObjTag 1 2 >>> 32))
    let blocked ← alu .or64 handle (← alu .and64 sticky cell)
    endBrCond blocked finish [base,stop,z] scan []
    enterBlock scan
    scanRange p array range
    enterBlock range
    let ptr := range.params[0]!
    let limit ← alu .add64 ptr (← aluI .shl64 range.params[1]! 3)
    endBr fields [ptr,stop]
    enterBlock fields
    obs 171
    let cursor := fields.params[0]!
    let tail := fields.params[1]!
    endBrCond (← cmp .ult cursor limit) read [] advance []
    enterBlock read
    let child ← load64 0 cursor
    let next ← aluI .add64 cursor 8
    endBrCond (← isCandidate child z) check [] fields [next,tail]
    enterBlock check
    let hdr ← load64 0 child
    endBrCond (← cmp .eq hdr z true) fields [next,tail] room []
    enterBlock room
    -- Check ownership before the first write to a child header.
    let mine ← cmp .eq (← load64 0 (← segmentOf child) offOwnerDomain) owner
    let fits ← cmp .ule (← aluI .add64 tail 16) cap
    endBrCond (← alu .and64 mine fits) add [] finish [base,tail,z]
    enterBlock add
    endBr fields [next,← rememberNode tail child hdr]
    enterBlock advance
    endBr loop [← aluI .add64 pos 16,tail]
    enterBlock commit
    endBr finish [base,stop,one]
    enterBlock finish
    obs 172
    let i := finish.params[0]!
    let endPos := finish.params[1]!
    let success := finish.params[2]!
    endBrCond (← cmp .ult i endPos) record [] done []
    enterBlock record
    let obj ← load64 worklistViewId i
    let j ← aluI .add64 i 16
    endBrCond (← alu .and64 success sticky) publish [] restore []
    enterBlock publish
    unpin obj
    publishWord 0 obj (← load64 0 obj)
    endBr finish [j,endPos,success]
    enterBlock restore
    store64 0 obj (← load64 worklistViewId i 8)
    endBr finish [j,endPos,success]
    enterBlock done
    endRet (← sel success endPos base)

open AllocBuildM in
/-- Subtract all internal edges. Seed the second column with every
    positive residual, then restore outgoing edges only from live nodes.
    Each zero-to-one transition appends exactly one new queue entry.
    The live queue therefore fits in the discovery records. -/
def trialGraphFunc : SinterFunc :=
  buildProc "mach_incin_trial" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let loop ← reserveBlock [.i64,.i64,.i64]
    let inspect ← reserveBlock
    let array ← reserveBlock
    let range ← reserveBlock [.i64,.i64]
    let fields ← reserveBlock [.i64,.i64]
    let read ← reserveBlock
    let managed ← reserveBlock
    let adjust ← reserveBlock
    let append ← reserveBlock
    let advance ← reserveBlock
    let pass ← reserveBlock
    let seeds ← reserveBlock [.i64,.i64]
    let check ← reserveBlock
    let seed ← reserveBlock
    let release ← reserveBlock [.i64,.i64]
    let test ← reserveBlock
    let dead ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    let base := entry.params[0]!
    let stop := entry.params[1]!
    let z ← constI64 0
    let one ← constI64 1
    endBr loop [base,stop,z]
    enterBlock loop
    obs 173
    let pos := loop.params[0]!
    let endPos := loop.params[1]!
    let live := loop.params[2]!
    endBrCond (← cmp .ult pos endPos) inspect [] pass []
    enterBlock inspect
    let atWord ← alu .add64 pos (← aluI .shl64 live 3)
    scanRange (← load64 worklistViewId atWord) array range
    enterBlock range
    let ptr := range.params[0]!
    let limit ← alu .add64 ptr (← aluI .shl64 range.params[1]! 3)
    endBr fields [ptr,endPos]
    enterBlock fields
    obs 174
    let cursor := fields.params[0]!
    let tail := fields.params[1]!
    endBrCond (← cmp .ult cursor limit) read [] advance []
    enterBlock read
    let child ← load64 0 cursor
    let next ← aluI .add64 cursor 8
    endBrCond (← isCandidate child z) managed [] fields [next,tail]
    enterBlock managed
    -- Existing traced children never contributed to the local count.
    let (addr,bit) ← ownership child
    endBrCond (← alu .and64 (← load64 0 addr offOwned) bit) adjust [] fields [next,tail]
    enterBlock adjust
    let hdr ← load64 0 child
    let first ← alu .and64 live (← cmp .eq hdr z true)
    store64 0 child (← sel live (← aluI .add64 hdr 1) (← aluI .sub64 hdr 1))
    endBrCond first append [] fields [next,tail]
    enterBlock append
    store64 worklistViewId tail child 8
    endBr fields [next,← aluI .add64 tail 16]
    enterBlock advance
    endBr loop [← aluI .add64 pos 16,tail,live]
    enterBlock pass
    endBrCond live release [base,z] seeds [base,base]
    enterBlock seeds
    obs 175
    let i := seeds.params[0]!
    let count := seeds.params[1]!
    endBrCond (← cmp .ult i stop) check [] loop [base,count,one]
    enterBlock check
    let p ← load64 worklistViewId i
    let j ← aluI .add64 i 16
    endBrCond (← cmp .eq (← load64 0 p) z true) seeds [j,count] seed []
    enterBlock seed
    store64 worklistViewId count p 8
    endBr seeds [j,← aluI .add64 count 16]
    enterBlock release
    obs 176
    let k := release.params[0]!
    let reclaimed := release.params[1]!
    endBrCond (← cmp .ult k stop) test [] done []
    enterBlock test
    let obj ← load64 worklistViewId k
    let later ← aluI .add64 k 16
    endBrCond (← cmp .eq (← load64 0 obj) z true) dead [] release [later,reclaimed]
    enterBlock dead
    unpin obj
    endBr release [later,← aluI .add64 reclaimed 1]
    enterBlock done
    endRet reclaimed

open AllocBuildM in
/-- A zero cell requests the final collection. Ordinary stores pay one
    unit of debt. The single-domain path never accesses scheduler views.
    Protect pre-existing traced slots across this local sweep. Their
    external roots are known only to the scheduler. -/
def refTickFunc : SinterFunc :=
  buildProc "mach_incin_ref_tick" 1 do
    let entry ← reserveBlock [.i64]
    let charge ← reserveBlock
    let pay ← reserveBlock
    let drain ← reserveBlock
    let start ← reserveBlock
    let walk ← reserveBlock [.i64,.i64]
    let header ← reserveBlock
    let visit ← reserveBlock
    let words ← reserveBlock [.i64,.i64]
    let bits ← reserveBlock [.i64,.i64]
    let read ← reserveBlock
    let seed ← reserveBlock
    let advance ← reserveBlock
    let next ← reserveBlock [.i64]
    let close ← reserveBlock
    let sweep ← reserveBlock [.i64]
    let inspect ← reserveBlock
    let reclaim ← reserveBlock
    let result ← reserveBlock
    let idle ← reserveBlock
    enterBlock entry
    let cell := entry.params[0]!
    let z ← constI64 0
    -- A completed one-participant handshake leaves the count at one.
    -- Only the sole mutator can start the next handshake in that case.
    let multi ← cmp .ugt (← acquire 0 z offParticipants) (← constI64 1)
    let busy ← alu .or64 (← domain z) (← alu .or64 multi (← acquire 0 z offGcPhase))
    endBrCond busy idle [] charge []
    enterBlock charge
    endBrCond cell pay [] start []
    enterBlock pay
    let owner ← segmentOf cell
    let debt ← aluI .add64 (← load64 0 owner offRefDebt) 1
    -- Compact heaps cannot always hold a full batch.
    let small ← cmp .ult (← load64 0 z offHeapLimit) (← constI64 65536)
    let due ← alu .or64 small (← cmp .uge debt (← constI64 256))
    store64 0 owner (← sel due z debt) offRefDebt
    endBrCond due drain [] idle []
    enterBlock drain
    let _ ← callI64 procDrainDropsIdx [← constI64 4096]
    endBr start []
    enterBlock start
    let base ← scratchStart z
    let limit ← viewSize worklistViewId
    let first ← load64 0 z offFirst
    let stop ← acquire 0 z offBumpPtr
    endBrCond first walk [first,base] idle []
    enterBlock walk
    obs 177
    let s := walk.params[0]!
    let endPos := walk.params[1]!
    endBrCond (← cmp .ult s stop) header [] close []
    enterBlock header
    let shift ← load64 0 s offShift
    let localSeg ← cmp .eq (← load64 0 s offOwnerDomain) z
    endBrCond (← sel localSeg shift z) visit [] next [endPos]
    enterBlock visit
    flushLease s z
    let cap ← load64 0 s offCapacity
    let data ← alu .add64 s (← load64 0 s offPayload)
    endBr words [z,endPos]
    enterBlock words
    obs 178
    let w := words.params[0]!
    let addr ← alu .add64 s (← aluI .shl64 w 3)
    let owned ← load64 0 addr offOwned
    let allocated ← load64 0 addr
    store64 0 addr (← alu .and64 allocated (← negateBits owned)) offMarks
    let candidates ← alu .and64 (← alu .and64 allocated owned) (← validBits w cap z)
    endBr bits [candidates,words.params[1]!]
    enterBlock bits
    obs 179
    let m := bits.params[0]!
    let tail := bits.params[1]!
    endBrCond m read [] advance []
    enterBlock read
    let i ← alu .or64 (← aluI .shl64 w 6) (← alu .ctz64 m m)
    let p ← alu .add64 data (← alu .shl64 i shift)
    let hdr ← load64 0 p
    let layout ← cmp .eq (← aluI .lshr64 hdr 32) (← constI64 (packHdr 0 Perceus.refObjTag 1 >>> 32))
    let live ← alu .and64 layout (← cmp .ne hdr z true)
    let fits ← cmp .ule (← aluI .add64 tail 16) limit
    let rest ← alu .blsr64 m m
    endBrCond (← alu .and64 live fits) seed [] bits [rest,tail]
    enterBlock seed
    endBr bits [rest,← rememberNode tail p hdr]
    enterBlock advance
    let j ← aluI .add64 w 1
    endBrCond (← cmp .ult (← aluI .shl64 j 6) cap) words [j,tail] next [tail]
    enterBlock next
    endBr walk [← alu .add64 s (← load64 0 s offSpan),next.params[0]!]
    enterBlock close
    let endGraph ← callI64 procDiscoverIdx [base,endPos,z]
    let count ← callI64 procTrialIdx [base,endGraph]
    endBr sweep [first]
    enterBlock sweep
    obs 180
    let seg := sweep.params[0]!
    endBrCond (← cmp .ult seg stop) inspect [] result []
    enterBlock inspect
    -- Pooling can merge adjacent extents. Snapshot the successor first.
    let more ← alu .add64 seg (← load64 0 seg offSpan)
    let mine ← cmp .eq (← load64 0 seg offOwnerDomain) z
    endBrCond (← sel mine (← load64 0 seg offShift) z) reclaim [] sweep [more]
    enterBlock reclaim
    let _ ← callI64 procSweepSegmentIdx [seg]
    endBr sweep [more]
    enterBlock result
    endRet count
    enterBlock idle
    endRet z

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
    let frames ← reserveBlock
    let slots ← reserveBlock [.i64]
    let visitSlot ← reserveBlock
    let advanceRow ← reserveBlock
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
    -- Participants are parked. Scratch slots have no ownership bitmap,
    -- but their scanned fields are roots just like ordinary owned edges.
    endBrCond (← cmp .uge (← load64 0 z offHeapLimit) (← constI64 65536)) frames [] advanceRow []
    enterBlock frames
    let baseRow ← aluI .add64 (← aluI .shl64 t 7) Perceus.frameBase
    endBr slots [← aluI .and64 (← load64 0 baseRow) 7]
    enterBlock slots
    obs 147
    let used := slots.params[0]!
    endBrCond used visitSlot [] advanceRow []
    enterBlock visitSlot
    let off ← alu .mul64 (← alu .ctz64 used used) (← constI64 Perceus.frameStride.toUInt64)
    let p ← alu .add64 (← aluI .add64 baseRow 8) off
    let _ ← callI64 procFieldsIdx [p]
    endBr slots [← alu .and64 used (← aluI .sub64 used 1)]
    enterBlock advanceRow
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
    -- Both tests must produce booleans. An even size-class shift is live.
    let active ← cmp .ne (← load64 0 s offShift) z
    endBrCond (← alu .and64 (← cmp .ne span z) active) reclaim [] done []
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

namespace AllocBuildM

private structure LeasePath where
  inspect : BlkHandle
  claim : BlkHandle
  retry : BlkHandle
  ready : BlkHandle

private def reserveLease : AllocBuildM LeasePath := do
  return ⟨← reserveBlock,← reserveBlock,← reserveBlock,← reserveBlock [.i64]⟩

/-- Take only a non-final lease slot. The owner row and size class are
    known at the allocation site. An empty or final lease may require
    collection, refill or retirement, so leave it to the normal allocator.
    The caller supplies the header before making the object observable. -/
private def claimLease (c : LeasePath) (row head shift : VReg)
    (slow : AllocBuildM VReg) : AllocBuildM VReg := do
  let seg ← load64 0 head
  endBrCond seg c.inspect [] c.retry []
  enterBlock c.inspect
  let lease ← load64 0 seg offLease
  let rest ← alu .blsr64 lease lease
  endBrCond rest c.claim [] c.retry []
  enterBlock c.claim
  let bit ← alu .ctz64 lease lease
  let slot ← alu .or64 (← load64 0 seg offCursor) bit
  let start ← alu .add64 seg (← load64 0 seg offPayload)
  let ptr ← alu .add64 start (← alu .shl64 slot shift)
  store64 0 seg rest offLease
  store64 0 row (← aluI .add64 (← load64 0 row offAllocCount) 1) offAllocCount
  endBr c.ready [ptr]
  enterBlock c.retry
  endBr c.ready [← slow]
  enterBlock c.ready
  return c.ready.params[0]!

end AllocBuildM

open AllocBuildM Perceus in
/-- A dynamic array uses a reserved tag and two zero count bytes. Its
    size and capacity are scalars. Only its initialized elements are
    scanned. Small buffers share the constructor leases. Above 508
    elements a single slot spans an integral number of segments. The
    same three bitmaps protect slot zero. Shift 13 denotes a dedicated
    extent, returned to the global pool on either form of release. -/
private def buildArrayAlloc (process : Bool) (profileHeap := false) : SinterFunc :=
  buildProc "mach_array_alloc" 1 do
    let entry ← reserveBlock [.i64]
    let maintenance ← if process then do pure (some (← reserveBlock, ← reserveBlock)) else pure none
    let small ← reserveBlock
    let path ← if profileHeap then pure none else some <$> reserveLease
    let check ← reserveBlock
    let large ← reserveBlock
    let loop ← reserveBlock [.i64]
    let publish ← reserveBlock
    let init ← reserveBlock [.i64]
    let oom ← reserveBlock
    enterBlock entry
    let cap := entry.params[0]!
    let z ← constI64 0
    -- Standalone processes have no scheduler to drain deferred drops.
    if let some (drain, resume) := maintenance then
      endBrCond (← cmp .uge (← load64 0 (← localRow z) offWorkHead) (← constI64 256)) drain [] resume []
      enterBlock drain
      let _ ← callI64 procDrainDropsIdx [← constI64 4096]
      endBr resume []
      enterBlock resume
    endBrCond (← cmp .ule cap (← constI64 508)) small [] check []

    enterBlock small
    -- The cold allocator takes a split physical word count. A warm
    -- lease needs only its size class. Both paths install the header
    -- in the common initialization block.
    let n ← aluI .add64 cap 2
    let slow : AllocBuildM VReg := do
      let lo ← sel (← cmp .ult n (← constI64 255)) n (← constI64 255)
      let layout ← alu .or64 lo (← aluI .shl64 (← alu .sub64 n lo) 8)
      callI64 procAllocIdx [← constI64 arrayObjTag.toUInt64, layout]
    let ptr ← match path with
      | none => slow
      | some site => do
        let base ← localRow z
        let shift ← slotShift n (← cmp .ult (← load64 0 z offHeapLimit) (← constI64 65536))
        claimLease site base (← classHead shift base) shift slow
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
    if profileHeap then
      let _ ← callI64 Flight.allocIdx [← constI64 13,← constI64 arrayObjTag.toUInt64,← aluI .add64 cap 2]
    endBr init [← aluI .add64 s 1024]

    enterBlock init
    let out := init.params[0]!
    store64 0 out (← constI64 (packObjHdr 1 arrayObjTag 0))
    store64 0 out z ArrayLayout.sizeOff
    store64 0 out cap ArrayLayout.capOff
    endRet out
    enterBlock oom
    endTrap 10

def arrayAllocFunc : SinterFunc := buildArrayAlloc false

open AllocBuildM Perceus in
/-- Consume one reference, yielding a unique buffer. A growing unique
    buffer transfers its references. Shared copies acquire each slot. -/
private def buildArrayPrepare (profileHeap : Bool) : SinterFunc :=
  buildProc "mach_array_prepare" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let drain ← reserveBlock []
    let ready ← reserveBlock []
    let reuse ← reserveBlock []
    let clone ← reserveBlock []
    let loop ← reserveBlock [.i64]
    let copy ← reserveBlock []
    let retain ← reserveBlock []
    let peek ← reserveBlock
    let inc ← reserveBlock
    let slow ← reserveBlock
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
    if profileHeap then Flight.tick .cowInPlace
    endRet a
    enterBlock clone
    let maxCap ← constI64 0x7fffffffffffffff
    let twice ← aluI .shl64 cap 1
    let four ← constI64 4
    let doubled ← sel (← cmp .ult twice four) four twice
    let bigger ← sel (← cmp .ule cap maxCap) doubled maxCap
    -- Only the scanned ABI owns references. A raw slab keeps the same
    -- stride on growth and copies exactly the initialized words. Its
    -- capacity was bounded by the arena at allocation, so doubling the
    -- physical word count cannot overflow.
    let raw ← cmp .eq (← aluI .and64 (← aluI .lshr64 hdr 32) 65535)
      (← constI64 rawArrayObjTag.toUInt64)
    let stride ← sel raw (← aluI .lshr64 hdr 56) one
    let words ← alu .mul64 n stride
    let moveWords ← alu .or64 unique raw
    let logical ← sel grow bigger cap
    let dst ← callI64 ArrayLayout.alloc [← alu .mul64 logical stride]
    let layout ← alu .and64 hdr (← constI64 0xffffffff00000000)
    store64 0 dst (← alu .or64 layout one)
    store64 0 dst logical ArrayLayout.capOff
    store64 0 dst n ArrayLayout.sizeOff
    endBr loop [z]
    enterBlock loop
    obs 80
    let i := loop.params[0]!
    endBrCond (← cmp .ult i words) copy [] finish []
    enterBlock copy
    let off ← aluI .shl64 i 3
    let v ← load64 0 (← alu .add64 a off) ArrayLayout.dataOff
    endBrCond (← alu .or64 moveWords (← aluI .and64 v 1)) write [] retain []
    enterBlock retain
    -- Shared scanned arrays own one incoming edge per element. Odd
    -- words and raw moves were excluded above. Fast-path the exact
    -- local interval, keeping zero counts, promotion and overflow on
    -- the checked retain implementation.
    endBrCond (← cmp .ult v (← constI64 heapDataStart)) write [] peek []
    enterBlock peek
    let child ← load64 0 v
    let below ← aluI .sub64 child 1
    let ordinary ← cmp .ult below (← constI64 (stickyRc - 2)) true
    endBrCond ordinary inc [] slow []
    enterBlock inc
    store64 0 v (← aluI .add64 child 1)
    endBr write
    enterBlock slow
    let _ ← callI64 procStickyDupIdx [v]
    endBr write
    enterBlock write
    store64 0 (← alu .add64 dst off) v ArrayLayout.dataOff
    endBr loop [← aluI .add64 i 1]
    enterBlock finish
    if profileHeap then
      -- Only a completed shared copy is a COW miss. Immutable constants
      -- and transfer on capacity exhaustion have separate counters.
      let shared ← cmp .ugt hdr one true
      let immortal ← cmp .eq hdr z true
      Flight.count .cowClones shared
      Flight.count .cowWords (← sel shared words z)
      Flight.count .growths unique
      Flight.count .growthWords (← sel unique words z)
      Flight.count .immortalClones immortal
      Flight.count .immortalWords (← sel immortal words z)
    endBrCond unique free [] dec []
    enterBlock free
    let _ ← callI64 procFreeShellIdx [a]
    endRet dst
    enterBlock dec
    let _ ← callI64 procDropLazyIdx [a]
    endRet dst

def arrayPrepareFunc : SinterFunc := buildArrayPrepare false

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
    let retain ← reserveBlock []
    let write ← reserveBlock []
    let done ← reserveBlock []
    enterBlock entry
    let n := entry.params[0]!
    let v := entry.params[1]!
    let a ← callI64 ArrayLayout.alloc [n]
    -- Immediate words skip the retain in countedBox. Check the
    -- invariant once, retaining all possible boxed values as before.
    let odd ← aluI .and64 v 1
    let small ← cmp .ult v (← constI64 heapDataStart)
    let immediate ← alu .or64 odd small
    endBr loop [← constI64 0]
    enterBlock loop
    obs 120
    let i := loop.params[0]!
    endBrCond (← cmp .ult i n) fill [] done []
    enterBlock fill
    endBrCond immediate write [] retain []
    enterBlock retain
    let _ ← callI64 procStickyDupIdx [v]
    endBr write []
    enterBlock write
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
  let drain ← reserveBlock
  let ready ← reserveBlock
  let fast ← reserveBlock
  let clone ← reserveBlock
  enterBlock entry
  let a := entry.params[0]!
  let need := entry.params[1]!
  -- Deferred drops can be the last aliases of the destination.
  let one ← constI64 1
  let hdr ← refreshedHeader a (← constI64 0) one drain ready
  let cap ← load64 0 a ArrayLayout.capOff
  let unique ← cmp .eq hdr one true
  let fits ← cmp .ule need cap
  endBrCond (← alu .and64 unique fits) fast [] clone []
  enterBlock fast
  endRet a
  enterBlock clone
  let n ← size a
  let grown ← larger need (← larger (← aluI .shl64 cap 1) (← constI64 8))
  let out ← invoke .reserve [← sel fits cap grown]
  resize out n
  -- Both buffers are word-aligned. Copy only complete initialized
  -- words, then the exact tail without touching capacity padding.
  each (← aluI .lshr64 n 3) fun i => do
    let offset ← aluI .shl64 i 3
    let w ← load64 0 (← alu .add64 a offset) ArrayLayout.dataOff
    store64 0 (← alu .add64 out offset) w ArrayLayout.dataOff
  let tailBytes ← aluI .and64 n 7
  let start ← alu .sub64 n tailBytes
  each tailBytes fun i => do
    let j ← alu .add64 start i
    put out j (← byteAt a j)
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

/-- Compare the initialized prefix only. The main loop starts at offset
    zero and stops at the largest multiple of eight at most `n`. Neither
    operand needs a terminator or initialized capacity padding. -/
def equalFunc := proc "bytes_equal" .equal fun xs => do
  let a := xs[0]!
  let b := xs[1]!
  let lengths ← reserveBlock
  let words ← reserveBlock [.i64]
  let word ← reserveBlock
  let bytes ← reserveBlock [.i64]
  let byte ← reserveBlock
  let no ← reserveBlock
  let yes ← reserveBlock
  endBrCond (← cmp .eq a b) yes [] lengths []
  enterBlock lengths
  let n ← size a
  let stop ← aluI .and64 n 0xfffffffffffffff8
  endBrCond (← cmp .eq n (← size b)) words [← constI64 0] no []
  enterBlock words
  obs 95
  let i := words.params[0]!
  endBrCond (← cmp .ult i stop) word [] bytes [i]
  enterBlock word
  let x ← load64 0 (← alu .add64 a i) ArrayLayout.dataOff
  let y ← load64 0 (← alu .add64 b i) ArrayLayout.dataOff
  endBrCond (← cmp .eq x y) words [← aluI .add64 i 8] no []
  enterBlock bytes
  obs 95
  let j := bytes.params[0]!
  endBrCond (← cmp .ult j n) byte [] yes []
  enterBlock byte
  let eq ← cmp .eq (← byteAt a j) (← byteAt b j)
  endBrCond eq bytes [← aluI .add64 j 1] no []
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
  let text ← if chars then do pure (some (← reserveBlock, ← reserveBlock)) else pure none
  let done ← reserveBlock
  -- The first character needs one to four bytes. Start a nonempty
  -- string at the same eight-byte capacity as its first growth.
  let cap ← if chars then do sel (← aluI .and64 xs[0]! 1) (← constI64 0) (← constI64 8)
    else constI64 0
  let start ← callI64 (if chars then ByteOp.reserve.idx else ArrayLayout.alloc) [cap]
  endBr loop [xs[0]!,start]
  enterBlock loop
  obs 91
  let node := loop.params[0]!
  let acc := loop.params[1]!
  endBrCond (← aluI .and64 node 1) done [] step []
  enterBlock step
  let hd ← load64 0 node 8
  let next ← if let some (write, push) := text then do
    -- The accumulator is private until done. Only a multibyte scalar
    -- or a full buffer needs the ordinary UTF-8 encoder and COW path.
    let c ← aluI .lshr64 hd 1
    let n ← size acc
    let fits ← cmp .ult n (← load64 0 acc ArrayLayout.capOff)
    endBrCond (← alu .and64 fits (← cmp .ult c (← constI64 128))) write [] push []
    enterBlock write
    put acc n c
    resize acc (← aluI .add64 n 1)
    endBr loop [← load64 0 node 16,acc]
    enterBlock push
    invoke .pushChar [acc,c]
  else do callI64 ArrayLayout.push [acc,← callI64 procStickyDupIdx [hd]]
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
  endBr loop [prev,← cons (← callI64 procStickyDupIdx [hd]) acc]
  enterBlock done
  endRet acc

def highBits : UInt64 := 0x8080808080808080

-- Only bit 7 of each byte survives. Shifting puts bit 6 of that same
-- byte under the mask, so the carry across byte boundaries is irrelevant.
private def continuations (w high mask : VReg) : AllocBuildM VReg := do
  let bits ← alu .and64 high (← alu .xor64 (← aluI .shl64 w 1) mask)
  alu .popcnt64 bits bits

/-- Strings have already passed UTF-8 validation. Each non-continuation
    starts one scalar, even if the rest of it falls in the next word. -/
def lengthFunc := proc "string_length" .length fun xs => do
  let loop ← reserveBlock [.i64,.i64,.i64]
  let word ← reserveBlock
  let multi ← reserveBlock
  let tail ← reserveBlock
  let short ← reserveBlock
  let done ← reserveBlock
  let mask ← constI64 highBits
  let eight ← constI64 8
  endBr loop [xs[0]!,← size xs[0]!,← constI64 0]
  enterBlock loop
  obs 93
  let p := loop.params[0]!
  let n := loop.params[1]!
  let acc := loop.params[2]!
  endBrCond (← cmp .uge n eight) word [] tail []
  enterBlock word
  let w ← load64 0 p ArrayLayout.dataOff
  let high ← alu .and64 w mask
  let next ← aluI .add64 p 8
  let rest ← aluI .sub64 n 8
  let total ← aluI .add64 acc 8
  endBrCond high multi [] loop [next,rest,total]
  enterBlock multi
  endBr loop [next,rest,← alu .sub64 total (← continuations w high mask)]
  enterBlock tail
  endBrCond n short [] done []
  enterBlock short
  -- allocFunc rounds up to words. Shift out all padding (possibly
  -- stale from a previous use) and introduce only zero bytes.
  let pad ← aluI .shl64 (← alu .sub64 eight n) 3
  let last ← alu .shl64 (← load64 0 p ArrayLayout.dataOff) pad
  let count ← continuations last (← alu .and64 last mask) mask
  endRet (← alu .sub64 (← alu .add64 acc n) count)
  enterBlock done
  endRet acc

/-- Walk UTF-8 backwards so that constructing a list needs no reversal.
    Reject lone or excess continuations, overlong encodings, surrogates
    and code points outside the Unicode range. -/
private def decodeFunc (op : ByteOp) (profileHeap := false) := proc (if op == .toList then "string_list"
    else "utf8_valid") op fun xs => do
  let loop ← reserveBlock [.i64,.i64,.i64,.i64]
  let read ← reserveBlock
  let ascii ← reserveBlock
  let high ← reserveBlock
  let cont ← reserveBlock
  let lead ← reserveBlock
  let accept ← reserveBlock [.i64]
  let path ← if op == .toList && !profileHeap then some <$> reserveLease else pure none
  let finish ← reserveBlock
  let fail ← reserveBlock
  let done ← reserveBlock
  let z ← constI64 0
  let one ← constI64 1
  -- The domain and two-field class stay fixed. Hoist the head address
  -- only. A slow allocation can retire or replace the segment itself.
  let lease ← path.mapM fun c => do
    let row ← localRow z
    let small ← cmp .ult (← load64 0 z offHeapLimit) (← constI64 65536)
    let shift ← sel small (← constI64 6) (← constI64 5)
    return (c,row,← classHead shift row,shift)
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
  endBrCond (← cmp .ult b (← constI64 128)) ascii [] high []
  enterBlock ascii
  -- A pending continuation still needs a multibyte leading byte.
  endBrCond shift fail [] accept [b]
  enterBlock high
  endBrCond (← cmp .ult b (← constI64 192)) cont [] lead []
  enterBlock cont
  let more ← alu .or64 bits (← alu .shl64 (← aluI .and64 b 63) shift)
  endBrCond (← cmp .ult shift (← constI64 18)) loop [prev,acc,more,← aluI .add64 shift 6] fail []
  enterBlock lead
  let two ← cmp .ult b (← constI64 224)
  let three ← cmp .ult b (← constI64 240)
  let expected ← sel two (← constI64 6) (← sel three (← constI64 12) (← constI64 18))
  let minVal ← sel two (← constI64 128) (← sel three (← constI64 2048) (← constI64 65536))
  let mask ← sel two (← constI64 31) (← sel three (← constI64 15) (← constI64 7))
  let c ← alu .or64 bits (← alu .shl64 (← alu .and64 b mask) shift)
  let ok ← alu .and64 (← cmp .eq expected shift) (← cmp .ule b (← constI64 244))
  let valid ← alu .and64 (← cmp .uge c minVal) (← scalarValid c)
  endBrCond (← alu .and64 ok valid) accept [c] fail []
  enterBlock accept
  let next ← if op == .toList then do
    let hd ← tagged accept.params[0]!
    let some (site,row,head,shape) := lease | cons hd acc
    let cell ← claimLease site row head shape (do callI64 procAllocIdx [← constI64 1,← constI64 2])
    store64 0 cell (← constI64 (packObjHdr 1 1 2))
    store64 0 cell hd 8
    store64 0 cell acc 16
    pure cell
  else pure z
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
    pushCharFunc, fromListFunc true, decodeFunc .toList, lengthFunc,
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
    scanRootsFunc, handshakeTickFunc, scanOwnedFieldsFunc, scanLogFunc, localFreeShellFunc, drainRemoteFunc, returnPoolFunc, incinTickFunc,
    stickyDupFunc, discoverGraphFunc, trialGraphFunc, refTickFunc]

def runtimeFuncs : Array SinterFunc := allocatorRuntime ++ BigNat.SSA.funcs ++ Packed.funcs

open AllocBuildM in
/-- The process port is only linked in a Linux executable. Its unlinked
    semantics reject calls, including accidental use from an interpreter. -/
def processRuntime : Array SinterFunc := (runtimeFuncs.set! coreRuntimeFuncs.size (buildArrayAlloc true)
  |>.set! procDropLazyIdx.toNat (buildDrop true)).push <|
  buildProc "mach_process" 3 do
    let entry ← reserveBlock [.i64,.i64,.i64]
    enterBlock entry
    endTrap 13

/-- Build a separate prefix. Numeric launches retain the unused port
slot until pruning, so both launch ABIs share probe indices. -/
def flightRuntime (process : Bool) : Array SinterFunc :=
  Flight.withProbes <| processRuntime
    |>.set! procAllocIdx.toNat (buildAlloc true)
    |>.set! procDropLazyIdx.toNat (buildDrop process true)
    |>.set! procReuseAllocIdx.toNat (buildReuse true)
    |>.set! procFreeShellIdx.toNat (buildFreeShell true)
    |>.set! procLocalFreeIdx.toNat (buildLocalFree true)
    |>.set! procDrainDropsIdx.toNat (buildDrain AllocBuildM.scanBound true)
    |>.set! Perceus.ArrayLayout.alloc.toNat (buildArrayAlloc process true)
    |>.set! Perceus.ArrayLayout.prepare.toNat (buildArrayPrepare true)
    |>.set! Perceus.ByteOp.toList.idx.toNat (Packed.decodeFunc .toList true)

def runtimeExports : List (String × Nat) :=
  runtimeFuncs.toList.zipIdx.map fun (f,i) => (f.name,i)

/-- Standalone `SinterModule` for the Zero-C allocator runtime (`entryFunc = 6`: `mach_drain_drops`). -/
def allocatorModule : SinterModule :=
  { funcs := runtimeFuncs, entryFunc := procDrainDropsIdx }

/-- Construct fresh power-of-two `Arena 0` (heap + control block) and `Arena 1` (lazy drop worklist)
    with `Arena0[0] = 128` (`bumpPtr`), `Arena0[8] = heapBytesPow2` (`heapLimit`), and 16-byte SFI
    guard tails so `ArenaView.wf = true` holds on both arenas. -/
def mkFreshHeapArenas (heapBytesPow2 : Nat := 4096) (workBytesPow2 : Nat := 1024) : Array ArenaView :=
  -- The two words at offsets zero and eight always fit, even for an
  -- empty heap. Write them once instead of rechecking 16 array updates.
  let b0 := ByteArray.mk ⟨SinterFunc.prependWord heapDataStart
    (SinterFunc.prependWord heapBytesPow2.toUInt64 (List.replicate heapBytesPow2 0))⟩
  let b1 := ByteArray.mk { toList := List.replicate (workBytesPow2 + 16) 0 }
  #[{ basePtr        := 0x100000
      maskPow2Minus1 := (heapBytesPow2 - 1).toUInt64
      byteLen        := heapBytesPow2.toUInt64
      bytes          := b0 },
    { basePtr        := 0x200000
      maskPow2Minus1 := (workBytesPow2 - 1).toUInt64
      byteLen        := workBytesPow2.toUInt64
      bytes          := b1 }]

end Sinter.Runtime
