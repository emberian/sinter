/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.NativePorts

/-! Linux AMD64 unwind data. Every offset in the search table is relative
to its first byte. Pointers in the CIE/FDE stream use a different base,
the address of the pointer itself. All distances are checked before
narrowing. The checker reads both streams back from the emitted bytes. -/
set_option autoImplicit false
namespace Sinter.Object.NativePorts.X64Asm
open Sinter.Backend X64
private def portEdges : Array (List Nat) := Id.run do
  let mut edges := Array.replicate Label.sentinel.ctorIdx []
  let mut next := []
  for (l,insns) in blocks.reverse do
    let mut deps := next
    if let some last := insns.getLast? then
      match last.view with
      | [0xe9,_,_,_,_] | [0xc3] | [0x0f,0x0b] => deps := []
      | _ => pure ()
    for e in insns do
      for f in (e.write (CodeBuf.empty e.length)).fixups do
        if let .func i := f.target then deps := i :: deps
    edges := edges.set! l.ctorIdx deps
    next := [l.ctorIdx]
  return edges

/-- Preserve the original selector numbers, including aliases of a
shared handler. Relink in the original block order to keep fallthroughs. -/
def slicedBlocks (mask : UInt64) : Option (List Block) := do
  guard (selectors.length ≤ 64)
  let active := selectors.zipIdx.filter fun (_,i) => mask &&& (1 <<< i.toUInt64) != 0
  let mut live := Array.replicate portEdges.size false
  let mut todo := #[]
  for (l,_) in active do
    unless live[l.ctorIdx]! do
      live := live.set! l.ctorIdx true
      todo := todo.push l.ctorIdx
  for cursor in [:portEdges.size] do
    let some i := todo[cursor]? | break
    for j in portEdges[i]! do
      unless live[j]! do
        live := live.set! j true
        todo := todo.push j
  let dispatch := active.flatMap fun (l,i) => [cmpI32 rsi i,je l]
  let body := blocks.filter fun (l,_) => live[l.ctorIdx]!
  return (.start,prologue ++ dispatch ++ [encUd2]) :: body

def portBlocksFor (m : Ir.SinterModule) (port : Nat) (argv : Bool) : Option (List Block) :=
  let full := fun _ : Unit =>
    let dispatch := selectors.zipIdx.flatMap fun (l,i) => [cmpI32 rsi i,je l]
    some ((.start,prologue ++ dispatch ++ [encUd2]) :: blocks)
  match Opt.RuntimeSlice.processSelectors m port argv with
  | some mask => slicedBlocks mask <|> full ()
  | none => full ()

end Sinter.Object.NativePorts.X64Asm

namespace Sinter.Object.DwarfUnwind
open Sinter.Backend Sinter.Ir DebugSym

structure Procedure where
  pc : Nat
  size : Nat
  cfi : ByteArray
  deriving Inhabited

structure Tables where
  header : ByteArray
  frames : ByteArray

/-- DWARF 4, zR, 8-byte addresses, no segment selector. Code alignment
1, data alignment -8, return column 16, pcrel|sdata4. On entry the CFA
is RSP+8 and RIP is saved at CFA-8. -/
def cie : ByteArray := ⟨#[20,0,0,0, 0,0,0,0, 4,122,82,0, 8,0,
  1,0x78,16, 1,0x1b, 0x0c,7,8, 0x90,1]⟩

def frameOff (n : Nat) := 16 + 8*n

private def delta (src dst : Nat) : Option UInt32 := do
  return (Int32.ofInt (← relative32 src dst)).toUInt32

private def build (va : Nat) (ps : Array Procedure) : Option Tables := do
  let start := va + frameOff ps.size
  let mut hdr := (CodeBuf.empty (frameOff ps.size)).push4 1 0x1b 3 0x3b
    |>.pushU32LE (← delta (va+4) start) |>.pushU32LE ps.size.toUInt32
  let mut buf := (CodeBuf.empty (28 + ps.size*40)).put cie
  for p in ps do
    let atFde := start + buf.size
    let len := align 8 (17 + p.cfi.size)
    guard (p.size < 2^31 && len < 2^32 && buf.size + 4 < 2^32)
    hdr := hdr.pushU32LE (← delta va p.pc) |>.pushU32LE (← delta va atFde)
    buf := buf.pushU32LE (len-4).toUInt32 |>.pushU32LE (buf.size+4).toUInt32
      |>.pushU32LE (← delta (atFde+8) p.pc) |>.pushU32LE p.size.toUInt32
      |>.push8 0 |>.put p.cfi |>.zeros (len - 17 - p.cfi.size)
  return ⟨hdr.bytes,(buf.pushU32LE 0).bytes⟩

private def signed (b : ByteArray) (i : Nat) : Int :=
  (CodeBuf.readU32LE b i).toInt32.toInt

/-- A search key and its pointer, decoded independently of the input. -/
def key (t : Tables) (va i : Nat) : Int := va + signed t.header (12+8*i)
def fde (t : Tables) (va i : Nat) : Int := va + signed t.header (16+8*i)
def offset (t : Tables) (i : Nat) : Nat :=
  (signed t.header (16+8*i) - frameOff (u32 t.header 8)).toNat

def recordOK (t : Tables) (va i : Nat) (p : Procedure) : Bool :=
  let k := offset t i
  let n := u32 t.header 8
  let b := t.frames
  let stop := k + 4 + u32 b k
  let next := if i+1 < n then offset t (i+1) else b.size-4
  key t va i == (p.pc : Int) && 0 < p.size && p.size < 2^31 &&
  fde t va i == (↑(va + frameOff n + k) : Int) &&
  24 ≤ k && k % 8 == 0 && k+17+p.cfi.size ≤ stop && stop ≤ b.size-4 &&
  stop == next && stop % 8 == 0 && u32 b (k+4) == k+4 &&
  fde t va i + 8 + signed b (k+8) == key t va i &&
  u32 b (k+12) == p.size && b[k+16]! == 0 &&
  b.extract (k+17) (k+17+p.cfi.size) == p.cfi &&
  stop - (k+17+p.cfi.size) < 8 &&
  (b.extract (k+17+p.cfi.size) stop).data.all (· == 0)

def valid (va : Nat) (ps : Array Procedure) (t : Tables) : Bool :=
  va % 8 == 0 && t.header.size == 12+8*ps.size &&
  u32 t.header 0 == 0x3b031b01 && 4 + signed t.header 4 == (frameOff ps.size : Int) &&
  u32 t.header 8 == ps.size && t.frames.extract 0 24 == cie &&
  t.frames.size ≥ 28 && u32 t.frames (t.frames.size-4) == 0 &&
  (if ps.isEmpty then t.frames.size == 28 else offset t 0 == 24) &&
  (List.range ps.size).all fun i =>
    recordOK t va i ps[i]! &&
    (i+1 ≥ ps.size || key t va i + (ps[i]!.size : Int) ≤ key t va (i+1))

def emit (va : Nat) (ps : Array Procedure) : Option Tables :=
  (build va ps).filter (valid va ps)

/-- The actual binary search keys are strictly increasing. Each key
points to an aligned, in-bounds FDE whose decoded PC and extent match
the procedure. The intervals are disjoint even for nonadjacent rows. -/
theorem ehFrame_certified {va : Nat} {ps : Array Procedure} {t : Tables}
    (h : emit va ps = some t) :
    va % 8 = 0 ∧ (va + frameOff ps.size) % 8 = 0 ∧
    t.header.size = 12+8*ps.size ∧ u32 t.header 8 = ps.size ∧
    (∀ i < ps.size, recordOK t va i ps[i]! = true ∧
      offset t i % 8 = 0 ∧ offset t i + 4 + u32 t.frames (offset t i) ≤ t.frames.size-4 ∧
      key t va i = (ps[i]!.pc : Int) ∧ u32 t.frames (offset t i+12) = ps[i]!.size) ∧
    ∀ i j, i < j → j < ps.size →
      key t va i < key t va j ∧ ps[i]!.pc + ps[i]!.size ≤ ps[j]!.pc := by
  have ok := (Option.filter_eq_some_iff.mp h).2
  simp only [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, and_assoc] at ok
  obtain ⟨a,b,_,_,count,_,_,_,_,rows⟩ := ok
  have row (i : Nat) (hi : i < ps.size) := (rows i hi).1
  have exactPC (i : Nat) (hi : i < ps.size) :
      key t va i = (ps[i]!.pc : Int) ∧ 0 < ps[i]!.size := by
    have r := row i hi
    simp only [recordOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at r
    exact ⟨r.1,r.2.1⟩
  refine ⟨a,by unfold frameOff; omega,b,count,?_,?_⟩
  · intro i hi
    have r := row i hi
    refine ⟨r,?_⟩
    simp only [recordOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at r
    grind
  · intro i j ij hj
    have pi := exactPC i (by omega)
    have pj := exactPC j hj
    suffices key t va i + (ps[i]!.size : Int) ≤ key t va j by omega
    clear pj
    induction j with
    | zero => omega
    | succ k ih =>
      have step := (rows k (by omega)).2
      by_cases e : i = k
      · subst k; omega
      · have prev := ih (by omega) (by omega)
        omega

open X64

-- CFI changes take effect at the PC *after* each instruction. Keep
-- absolute code offsets until the final DW_CFA_advance_loc encoding.
private structure Writer where
  pc : Nat
  buf : CodeBuf := .empty
  depth : Nat := 8
  fp : Bool := false

private def Writer.seek (w : Writer) (pc : Nat) : Writer :=
  let d := pc - w.pc
  let b := w.buf
  let b := if d == 0 then b else if d < 64 then b.push8 (0x40+d.toUInt8)
    else if d < 256 then b.push2 2 d.toUInt8
    else if d < 65536 then (b.push8 3).pushU16LE d.toUInt16
    else (b.push8 4).pushU32LE d.toUInt32
  {w with pc, buf := b}

private def Writer.adjust (w : Writer) (pc depth : Nat) : Writer :=
  if w.fp then {w with depth} else
  let w := w.seek pc
  {w with depth, buf := leb (w.buf.push8 14) depth}

private def column (r : PReg) := if r == rbp then 6 else r

private def Writer.save (w : Writer) (pc : Nat) (r : PReg) : Writer :=
  let w := (w.adjust pc (w.depth+8)).seek pc
  {w with buf := leb (w.buf.push8 (0x80 + column r)) (w.depth/8 : Nat)}

private def Writer.pop (w : Writer) (pc : Nat) (r : PReg) : Writer :=
  let w := w.seek pc
  let w := {w with buf := w.buf.push8 (0xc0 + column r)}
  if w.fp && r == rbp then
    {w with fp := false, depth := 8, buf := w.buf.push3 12 7 8}
  else w.adjust pc (w.depth-8)

/-- The public heap entry is a real caller of the private body. It
copies any incoming stack arguments before the call and restores the
initial row at the private entry. -/
private def bridge (w : Writer) (arity : UInt8) : Writer := Id.run do
  let n := arity.toNat - 5
  let pad := n % 2
  let mut pc := w.pc + (encPush r15).length
  let mut w := w.save pc r15
  pc := pc + (encMov64rr r15 rdi).length + (encLoad64Disp r11 rdi 0).length
  if pad != 0 then
    pc := pc + (encPush rax).length
    w := w.adjust pc (w.depth+8)
  for _ in [:n] do
    pc := pc + (encLoad64Disp rax rsp (8*(n+pad+1) : Nat)).length + (encPush rax).length
    w := w.adjust pc (w.depth+8)
  pc := pc + (encCallRel32 0).length
  if n != 0 then
    pc := pc + (encGrp1Imm true 0 rsp (8*(n+pad) : Nat)).length
    w := w.adjust pc 16
  return w.pop (pc + (encPop r15).length) r15

private def prologue (w : Writer) (start : Nat) (saves : List PReg) (fp : Bool)
    (bytes : Nat) : Writer := Id.run do
  let mut pc := start
  let mut w := w
  if fp then
    pc := pc + (encPush rbp).length
    w := w.save pc rbp
    pc := pc + (encMov64rr rbp rsp).length
    w := w.seek pc
    w := {w with fp := true, buf := w.buf.push2 13 6}
  for r in saves do
    pc := pc + (encPush r).length
    w := w.save pc r
  if bytes != 0 then
    w := w.adjust (pc + (encStackAlloc bytes).length) (w.depth+bytes)
  return w

/-- Each epilogue restores the entry rules. A later physical block
may still run with the full frame, so bracket nonfinal exits with
DW_CFA_remember_state / DW_CFA_restore_state. -/
private def epilogue (w : Writer) (start stop : Nat) (more : Bool)
    (saves : List PReg) (bytes : Nat) : Writer := Id.run do
  let original := w
  let mut w := w.seek start
  if more then w := {w with buf := w.buf.push8 10}
  let mut pc := start
  if bytes != 0 then
    pc := pc + (encGrp1Imm true 0 rsp bytes).length
    w := w.adjust pc (w.depth-bytes)
  for r in saves.reverse do
    pc := pc + (encPop r).length
    w := w.pop pc r
  if w.fp then w := w.pop (pc + (encPop rbp).length) rbp
  if !more then return w
  return {original with pc := stop, buf := (w.seek stop).buf.push8 11}

-- Only RSP-relative frames need temporary CFA changes across calls.
-- The allocator may keep a volatile save live across two calls, so
-- do not reset the depth between slots.
private def volatileCall (w : Writer) (code : ByteArray) (pc stop : Nat)
    (p : PreparedFunc) (fn : SinterFunc) (m : SinterModule) (heap : Bool)
    (sl : SinterSlot) : Option Writer := do
  let .call ty _ tok id off count _ := sl | return w
  let mut w := w
  let mut pc := pc
  let (before,after) := X64.callCuts p.info tok
  for r in before do
    pc := pc + (encPush r).length
    w := w.adjust pc (w.depth+8)
  if !(heap && ty == .i64 && count == 1 && isRetain m id) then
    let regs := callerSavesForCall p.callLiveByTok p.plan tok
    for r in regs do
      pc := pc + (encPush r).length
      w := w.adjust pc (w.depth+8)
    let simd := callerSimdSavesForCall p.callLiveByTok p.plan tok
    let size := 16 * simd.length
    let (save,restore) := emitSimdCallerSaves simd
    if size != 0 then
      w := w.adjust (pc + (encGrp1Imm true 5 rsp size).length) (w.depth+size)
      pc := pc + save.length
    let args ← fn.getArgs off count
    let stack := args.drop 5
    let words := stack.length + stack.length%2
    if stack.length%2 != 0 then
      pc := pc + (encPush rax).length
      w := w.adjust pc (w.depth+8)
    for a in stack.reverse do
      let bytes := match p.plan.locOf a with
        | .physGpr r => encPush (physGprOf r)
        | _ => loadVRegInto p.plan a rax ++ encPush rax
      pc := pc + bytes.length
      w := w.adjust pc (w.depth+8)
    pc := pc + (emitCallRegs p.plan args heap).length
    guard (pc+5 ≤ stop && code[pc]! == 0xe8)
    pc := pc + 5
    if words != 0 then
      pc := pc + (encGrp1Imm true 0 rsp (8*words : Nat)).length
      w := w.adjust pc (w.depth-8*words)
    if size != 0 then
      if ty == .f32 || ty == .f64 || ty == .v128 then
        pc := pc + (encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) xmm12 0).length
      pc := pc + restore.length
      w := w.adjust pc (w.depth-size)
    for r in regs.reverse do
      pc := pc + (encPop r).length
      w := w.adjust pc (w.depth-8)
  guard (pc + (after.encode encPop).length ≤ stop)
  pc := stop - (after.encode encPop).length
  for r in after do
    pc := pc + (encPop r).length
    w := w.adjust pc (w.depth-8)
  return w

private def matchesAt (code : ByteArray) (pc : Nat) (e : Encoding) :=
  code.extract pc (pc+e.length) == (e.write (CodeBuf.empty e.length)).bytes

/-- Derive CFA transitions from the allocation and final, relaxed block
addresses. Branches, inline data, folded aliases and immediates are never
scanned for byte patterns. Check the setup and all teardown templates
against the actual payload. -/
private def nativeCFI (m : SinterModule) (fn : SinterFunc) (fw : X64FuncWitness)
    (code : ByteArray) (stop : Nat) (heap : Bool) (initial : Writer) : Option Writer := do
  let d ← decodeNative fn
  let p := X64.prepare fn d heap fw.alloc
  let (_,saves,fp,bytes) := (replayFrame fn fw.alloc heap d.usesTable d.hasCalls).2
  let entry := fw.entryOff + (if heap then (heapEntry fn.arity).length else 0)
  -- Physical layout can disable a delayed frame. The first witnessed
  -- block starts at the entry exactly when setup has not run there.
  let delayed := p.info.delayed.isSome && fw.blkOffs[0]? == some entry
  let p := if delayed then p else {p with info := {p.info with delayed := none}}
  let start ← if delayed then fw.blkOffs[2]? else some entry
  guard (fw.blkOffs.size == d.blocks.size && start+p.setup.length ≤ stop &&
    matchesAt code start p.setup)
  let mut w := prologue initial start saves fp bytes
  let depth := w.depth
  let body := bodyWithFrame heap (some m) p.callLiveByTok fn fw.alloc #[] p.info p.setup
  let order := fw.blkOffs.zipIdx.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  -- Elided jumps can share a PC with the next physical block.
  let mut next := 0
  for i in [:order.size] do
    let (pc,bi) ← order[i]?
    for j in [next:order.size] do
      if order[j]!.1 != pc then break
      next := j+1
    let limit := (order[next]?.map Prod.fst).getD stop
    guard (pc ≤ limit && limit ≤ stop)
    if delayed && bi < 2 then continue
    let slots ← p.blocks[bi]?
    if !fp && slots.any (fun | .call .. => true | _ => false) then
      let mut cur := pc
      for j in [:slots.size-1] do
        let sl ← slots[j]?
        let e ← body cur sl
        if let .call .. := sl then
          let beginCall := if delayed && bi == 2 && j == 0 then cur+p.setup.length else cur
          w ← volatileCall w code beginCall (cur+e.length) p fn m heap sl
        cur := cur + e.length
      guard (cur ≤ limit && w.depth == depth)
    let tail := match ← slots.back? with
      | .ret .. => 1
      | .tailCall .. => 5
      | _ => 0
    if tail != 0 && p.teardown.length != 0 then
      let teardown := limit - tail - p.teardown.length
      guard (pc ≤ teardown && w.pc ≤ teardown && matchesAt code teardown p.teardown)
      w := epilogue w teardown limit (limit < stop) saves bytes
  return w

open NativePorts.X64Asm in
-- These local routines have their own return address. All other
-- handlers are jump targets within the port's large allocation.
private def helper : Label → Bool
  | .packPath | .pathLoop | .badPath | .pathReady | .openPath | .reap | .openRetry
  | .openEnd | .closeFd | .writeAll | .writeRetry | .wrote | .writeError
  | .normalize | .utfReset | .utfLoop | .utfLead | .notE0 | .notED | .notF0
  | .utfEnd | .utfDrop | .utfReturn | .utfBad | .utfReplace | .skipInvalid
  | .utfRestart | .getFd | .fdDone | .allocBytes | .readSome | .lineBuffer
  | .haveBuffer | .peek | .peekDone | .mkdirAt | .statAt | .statEnd | .systemTime => true
  | _ => false

private def portCFI (m : SinterModule) (idx : Nat) (argv heap : Bool)
    (code : ByteArray) (start stop : Nat) (initial : Writer) : Option Writer := do
  let mut w := initial
  let mut pc := start
  if heap then
    guard (matchesAt code start processBridge)
    pc := start + (heapEntry 3).length
    w := w.adjust (pc+(encPush r11).length) 16
    pc := start + processBridge.length
    w := w.adjust (pc-1) 8
  let blocks ← NativePorts.X64Asm.portBlocksFor m idx argv
  guard (code.extract pc stop == (← NativePorts.X64Asm.assemble blocks))
  -- RBP is also used as a moving path cursor. Use RSP throughout.
  let saves := [rbp,rbx,r12,r13,r14,r15]
  let mut localCall := false
  let mut mainDepth := 8
  for (label,insns) in blocks do
    if helper label != localCall then
      w := w.seek pc
      localCall := !localCall
      if localCall then
        mainDepth := w.depth
        let b := w.buf.push3 10 14 8
        w := {w with depth := 8, buf := saves.foldl (fun b r => b.push8 (0xc0 + column r)) b}
      else
        w := {w with depth := mainDepth, buf := w.buf.push8 11}
    let exit := label == .done || label == .utfReturn
    let depth := w.depth
    if exit then
      w := w.seek pc
      w := {w with buf := w.buf.push8 10}
    for e in insns do
      pc := pc + e.length
      let insn := e.view
      if insn == (encStackAlloc 12552).view || insn == (encGrp1Imm true 5 rsp 12552).view then
        w := w.adjust pc (w.depth+12552)
      else if insn == (encGrp1Imm true 0 rsp 12552).view then w := w.adjust pc (w.depth-12552)
      else if insn == (encGrp1Imm true 5 rsp 8).view then w := w.adjust pc (w.depth+8)
      else if insn == (encGrp1Imm true 0 rsp 8).view then w := w.adjust pc (w.depth-8)
      else if let some r := (rdx::rsi::saves).find? (fun r => insn == (encPush r).view) then
        w := if saves.contains r then w.save pc r else w.adjust pc (w.depth+8)
      else if let some r := (rdx::rsi::saves).find? (fun r => insn == (encPop r).view) then
        w := if saves.contains r then w.pop pc r else w.adjust pc (w.depth-8)
    if exit then w := {w with pc, depth, buf := (w.seek pc).buf.push8 11}
  guard (pc == stop)
  return w

/-- One range per physical procedure, irrespective of the number of
logical aliases. The earliest declaration is its representative. -/
def layout (m : SinterModule) (wit : X64ModWitness) (code : ByteArray)
    (xs : Symbols) (heap argv : Bool) (addr : Nat) (sources : Sources) (runtime : Nat) :
    Option (Array Procedure × Array LineRow) := do
  guard (xs.size == m.funcs.size && wit.funcs.size == xs.size && validRanges xs addr code.size)
  let order := (wit.funcs.map (·.entryOff)).zipIdx.qsort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let mut ps := #[]
  let mut rows := #[]
  let mut last := 0
  for (start,i) in order do
    let (name,off,len) ← xs[i]?
    guard (off.toNat == start)
    if start < last then continue
    let stop := start + len.toNat
    let fw ← wit.funcs[i]?
    let f ← m.funcs[i]?
    let mut w : Writer := {pc := start}
    if heap then
      guard (matchesAt code start (heapEntry f.arity))
      w := bridge w f.arity
    let port := fw.blkOffs.isEmpty && f.name == "mach_process"
    w ← if port then portCFI m i argv heap code start stop w
      else nativeCFI m f fw code stop heap w
    guard (w.pc ≤ stop)
    let source := if port then ("Sinter/Object/NativePorts.lean",1)
      else if let some loc := sources[name]? then loc
      else if i < runtime then
        (if name.startsWith "nat_" || name.startsWith "int_" then "Sinter/Runtime/BigNat.lean"
          else "Sinter/Runtime/Allocator.lean",i+1)
      else ("Sinter/Frontend/LeanExpr.lean",i-runtime+1)
    ps := ps.push (⟨addr+start,len.toNat,w.buf.bytes⟩ : Procedure)
    rows := rows.push (⟨addr+start,len.toNat,source.1,source.2⟩ : LineRow)
    last := stop
  return (ps,rows)

end Sinter.Object.DwarfUnwind
