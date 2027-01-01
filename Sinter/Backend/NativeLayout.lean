/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.RegAlloc
import Sinter.Opt.CodeLayout

/-! Shared layout for ordinary native emission and replay of external witnesses. -/
set_option autoImplicit false
namespace Sinter.Cert
open Sinter.Ir Sinter.Backend

/-- A delayed frame assumes that only the entry and its leaf return
precede block 2. Otherwise a linear unwind table could describe framed
code as unframed. Restore the regular result home and prologue together. -/
private def placedFrame (order : Opt.CodeLayout.Plan) (info : BranchInfo) :=
  if info.delayed.isNone || (order.ids[1]? == some 1 && order.ids[2]? == some 2)
  then info else
    {info with delayed := none, values := info.values.map fun
      | .result => .ordinary
      | v => v}

/-- The same successor relation drives inversion and jump elision in
sizing, code production and witness replay. -/
def placedInfo (fn : SinterFunc) (order : Opt.CodeLayout.Plan) (info : BranchInfo) :=
  if fn.blocks.size == 1 then info else {placedFrame order info with nextBlock := order.next}

/-- The predicate used by both branch encoders recognizes exactly the
physical successor, including the true arm of an inverted guard. -/
theorem placedInfo_falls (fn : SinterFunc) (order : Opt.CodeLayout.Plan) (info : BranchInfo)
    (size : order.size = fn.blocks.size) (i : Nat) (hi : i+1 < order.size)
    (t : UInt16) :
    (placedInfo fn order info).falls order.ids[i]! t = true ↔
      order.ids[i+1]? = some t.toNat := by
  have many : ¬fn.blocks.size = 1 := by omega
  have lt : i+1 < order.ids.size := by rw [order.sizes.1]; exact hi
  simp only [placedInfo,beq_iff_eq,many,↓reduceIte,BranchInfo.falls,order.adjacent i hi,
    getElem?_pos order.ids (i+1) lt,Option.some.injEq]
  exact eq_comm

/-- The common guard orientation used by both encoders. Inverting a
test preserves the selected destination *and* its entire parallel move
sequence. If either arm follows, the final jump is redundant. -/
theorem orient_guard (info : BranchInfo) (bi : Nat) (test : Bool) (t f : UInt16)
    (tm fm : Encoding) :
    let flip := info.falls bi t || (!tm.isEmpty && fm.isEmpty && !info.falls bi f)
    let (a, am, b, bm) := if flip then (f,fm,t,tm) else (t,tm,f,fm)
    (if (if flip then !test else test) then (a,am) else (b,bm)) =
      (if test then (t,tm) else (f,fm)) ∧
    info.falls bi b = (info.falls bi t || info.falls bi f) := by
  cases ht : info.falls bi t <;> cases hf : info.falls bi f <;>
    cases tm.isEmpty <;> cases fm.isEmpty <;>
    simp only [ht,hf,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,
      Bool.true_or,Bool.false_or,Bool.false_eq_true,↓reduceIte,Opt.CodeLayout.invert,
      true_and]

/-- Sort the allocation rows by physical position, retaining source PC
order within each block. Observation maps keep their original labels. -/
def placedObservations (plan : AllocPlan) (order : Opt.CodeLayout.Plan) :=
  Opt.CodeLayout.stableSort plan.liveAtObs fun (_,a,_,_) (_,b,_,_) =>
    order.position a.toNat ≤ order.position b.toNat

structure ReplayedBody where
  entry : Nat
  arity : UInt8
  offsets : Array Nat
  points : List ObserveEntry
  text : ByteArray
  deriving DecidableEq

structure NativeLayout where
  cursor : Nat := 0
  text : ByteArray := ByteArray.empty
  obsRev : List ObserveEntry := []
  -- Complete, independently replayed heap bodies and their live maps.
  bodies : List ReplayedBody := []
  deriving DecidableEq

def NativeLayout.bytes (l : NativeLayout) : List UInt8 := l.text.data.toList

def NativeLayout.push (l : NativeLayout) (e : Encoding) : NativeLayout :=
  { l with cursor := l.cursor + e.length, text := (e.write {bytes := l.text}).bytes }

structure Templates where
  plan : AllocPlan
  entry : Nat
  offsets : Array Nat
  alignment : Nat
  prologue : Encoding
  body : Nat → SinterSlot → Option Encoding
  term : Nat → Nat → SinterSlot → Option Encoding
  physical : RegLoc → PhysLoc
  order : Opt.CodeLayout.Plan := Opt.CodeLayout.identity 0

/-- Check source coverage in logical coordinates independently of the
order in which native bytes are appended. -/
def sourceStart (fn : SinterFunc) (bi : Nat) : Nat :=
  if bi == 0 then 0 else fn.blocks[bi-1]!.endOp.toNat

def layoutFunc (fn : SinterFunc) (t : Templates) (start : NativeLayout)
    (windows := fn.blockSlices) :
    Option NativeLayout := do
  guard (start.cursor == t.entry && t.entry % t.alignment == 0 &&
    t.prologue.length % t.alignment == 0 && t.offsets.size == fn.blocks.size)
  let slices ← windows
  let (out, stop) ← (t.order.visit fn.blocks.size).foldlM
      (init := (start.push t.prologue, 0)) fun (cur, first) bi => do
    let blk ← fn.blocks[bi]?
    let offset ← t.offsets[bi]?
    guard (offset == cur.cursor && blk.startOp.toNat == sourceStart fn bi)
    let slots ← slices[bi]?
    let term ← slots.getLast?
    let (body, _) ← (slots.take (slots.length - 1)).foldlM
        (init := (cur, blk.startOp.toNat)) fun (l, pc) sl => do
      guard (slotSupportedNative sl)
      let bytes ← t.body l.cursor sl
      guard (bytes.length % t.alignment == 0)
      let next := l.push bytes
      match sl with
      | .observePt id _ =>
        guard (bi < 65536 && l.cursor < 4294967296)
        -- The allocation check ties liveAtObs to the recomputed CFG live sets.
        let (_, _, _, live) ← t.plan.liveAtObs.find? fun (i, b, p, _) =>
          i == id && b.toNat == bi && p.toNat == pc
        let row : ObserveEntry :=
          ⟨id, bi.toUInt16, pc.toUInt32, l.cursor.toUInt32,
            (live.map fun (r, loc) => (r, t.physical loc)).toArray⟩
        pure ({ next with obsRev := row :: l.obsRev }, pc + 1)
      | _ => pure (next, pc + 1)
    guard (slotSupportedNative term)
    let endBytes ← t.term bi body.cursor term
    guard (endBytes.length % t.alignment == 0)
    pure (body.push endBytes, if bi+1 == fn.blocks.size then blk.endOp.toNat else first)
  guard (stop == fn.numOps.toNat)
  pure out

/-- Replay duplicates from their claimed entry with the final call map.
    An alias must match a complete earlier procedure, including its block
    boundaries and arity. The canonical bytes occur exactly once in text. -/
def layoutPrivate (fn : SinterFunc) (t : Templates) (start : NativeLayout)
    (windows : Option (Array (List SinterSlot))) : Option NativeLayout := do
  let part ← layoutFunc fn t { cursor := t.entry } windows
  if t.entry == start.cursor then
    let bodies := ReplayedBody.mk t.entry fn.arity t.offsets part.obsRev part.text :: start.bodies
    return { cursor := part.cursor, text := start.text ++ part.text,
             obsRev := part.obsRev ++ start.obsRev, bodies }
  guard (decide (t.entry < start.cursor))
  let ⟨_,arity,labels,points,text⟩ ← start.bodies.find? (·.entry == t.entry)
  guard (arity == fn.arity && labels == t.offsets && points == part.obsRev &&
    text == part.text)
  return {start with obsRev := part.obsRev ++ start.obsRev}

def withReplay (ir : SinterModule) (fetch : Nat → SinterFunc → ReplayData)
    (i : Nat) (k : SinterFunc → ReplayData → Option NativeLayout) : Option NativeLayout := do
  let f ← ir.funcs[i]?
  k f (fetch i f)

theorem withReplay_eq (ir : SinterModule) (cache : ModuleReplay ir) :
    withReplay ir cache.fetch = withReplay ir (fun _ => replayData) := by
  funext i k
  unfold withReplay
  cases h : ir.funcs[i]? with
  | none => rfl
  | some f => simp only [Option.bind_eq_bind, Option.bind_some, cache.fetch_eq h]

/-- Width pass. Only addresses and branch-width choices survive this pass.
The second pass writes each byte with all call and block targets available. -/
structure AddressRow where
  entry : Nat
  offsets : Array Nat
  widths : Array (Bool × Bool)
  deriving Inhabited

structure Sizing where
  order : Opt.CodeLayout.Plan := Opt.CodeLayout.identity 0
  setup : Nat
  body : Nat → SinterSlot → Option Encoding
  term : Nat → Array Nat → Nat → SinterSlot → Option (Encoding × Bool × Bool)

/-- Width computation from a row reader. Serial callers can keep the
    ordinary decoder, while a checked module exposes its shared rows. -/
def measureRows (count : Nat) (read : Nat → Option (SinterFunc × ReplayData))
    (plans : Array AllocPlan)
    (size : SinterFunc → AllocPlan → DecodedFunc → Sizing) (limit : Nat) :
    Option (Array AddressRow) := do
  let mut rows := #[]
  let mut pc := 0
  for i in List.range count do
    let (fn, row) ← read i
    let plan ← plans[i]?
    let data ← row.native
    let t := size fn plan data
    let entry := pc
    pc := pc + t.setup
    let mut offsets := Array.emptyWithCapacity data.blocks.size
    let mut widths := Array.replicate data.blocks.size (false,false)
    for bi in t.order.visit data.blocks.size do
      offsets := offsets.push pc
      let slots ← data.blocks[bi]?
      for k in List.range (slots.size - 1) do
        let bytes ← t.body pc (← slots[k]?)
        pc := pc + bytes.length
      let (bytes,a,b) ← t.term bi offsets pc (← slots.back?)
      pc := pc + bytes.length
      widths := widths.set! bi (a,b)
    guard (pc ≤ limit)
    let labels := if t.order.size == offsets.size then t.order.labels offsets else offsets
    rows := rows.push ⟨entry,labels,widths⟩
  return rows

def measure (m : SinterModule) (plans : Array AllocPlan)
    (size : SinterFunc → AllocPlan → DecodedFunc → Sizing) (limit : Nat) :
    Option (Array AddressRow) :=
  measureRows m.funcs.size (fun i => m.funcs[i]?.map fun f => (f,replayData f))
    plans size limit

theorem measureRows_eq (m : SinterModule) (c : ModuleReplay m) :
    measureRows m.funcs.size (fun i => c.rows[i]?) = measure m := by
  have read : (fun i : Nat => c.rows[i]?) = (fun i => m.funcs[i]?.map fun f => (f,replayData f)) := by
    funext i
    simp only [c.valid, Array.getElem?_map]
  rw [read]
  rfl

end Sinter.Cert
