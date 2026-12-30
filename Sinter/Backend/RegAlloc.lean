/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Opt.SsaMin
import Sinter.Backend.CodeBuf

/-! SSA tree-scan allocation with separate GPR, SIMD and spill banks.
Tokens and shape guards erase. Copy preferences never merge interfering
live ranges. See Hack, Grund and Goos (2006), sections 3 and 4. -/

set_option autoImplicit false

namespace Sinter.Backend

open Sinter.Ir

/-- Physical storage assigned to a virtual SSA register (`erased` for `ValTy.tok` & `ValTy.shapeGuard`). -/
inductive RegLoc where
  | physGpr  (idx : UInt8)
  | physSimd (idx : UInt8)
  | spill    (slot : UInt16)
  | spill128 (slot : UInt16)
  | erased
  deriving DecidableEq, Repr, Inhabited

namespace RegLoc

@[inline] def isSimd : RegLoc → Bool
  | .physSimd _ | .spill128 _ => true
  | _                         => false

end RegLoc

/-- Complete register-allocation plan for one `SinterFunc`. -/
structure AllocPlan where
  numPhysUsed : UInt8
  numSimdUsed : UInt8 := 0
  numSpills   : UInt16
  numSpill128 : UInt16 := 0
  locs        : Array RegLoc
  liveAtObs   : List (UInt32 × UInt16 × UInt32 × List (VReg × RegLoc))
  deriving Repr, Inhabited

namespace AllocPlan

@[inline] def locOf (plan : AllocPlan) (r : VReg) : RegLoc :=
  if h : r.toNat < plan.locs.size then plan.locs[r.toNat] else .erased

end AllocPlan

/-- A parallel copy uses one reserved temporary per register bank. Spill-to-spill
    copies must use a different temporary while a cycle is being rotated. -/
inductive ParallelMove where
  | copy (src dst : VReg)
  | save (src : VReg)
  | restore (dst : VReg)
  deriving Repr, DecidableEq

/-- Schedule one bank of block arguments by physical location, including spills.
    Emit a copy only when its destination has no pending readers. If none is ready,
    distinct destinations imply that the remaining graph consists of cycles. Save
    one source, redirect its readers to the temporary, then drain that cycle before
    breaking another. Each copy needs at most one additional save. -/
def scheduleParallelMoves (srcPlan dstPlan : AllocPlan) (actuals formals : List VReg)
    (simd : Bool) : List ParallelMove :=
  let pairs := (actuals.zip formals).filterMap fun (a, f) =>
    let dst := dstPlan.locOf f
    if dst.isSimd == simd && dst != .erased && srcPlan.locOf a != dst then
      some (some a, f)
    else none
  let rec loop : Nat → List (Option VReg × VReg) → List ParallelMove
    | 0, _ | _, [] => []
    | fuel + 1, pending@((first, _) :: _) =>
      let ready := pending.find? fun (_, f) =>
        !pending.any fun (src, _) => src.any fun a => srcPlan.locOf a == dstPlan.locOf f
      match ready with
      | some (src, f) =>
        let move := match src with
          | some a => ParallelMove.copy a f
          | none => ParallelMove.restore f
        move :: loop fuel (pending.erase (src, f))
      | none =>
        let saved := first.getD noReg
        let rest := pending.map fun (src, f) =>
          if src.any (fun a => srcPlan.locOf a == srcPlan.locOf saved) then (none, f)
          else (src, f)
        .save saved :: loop fuel rest
  loop (2 * pairs.length) pairs

/-- Decidable predicate: `AluOp`s lowered by native `aluImm` emitters (zero wildcards). -/
def aluOpSupportsImm : AluOp → Bool
  | .add64 | .sub64 | .and64 | .or64 | .xor64 | .mul64 | .shl64 | .lshr64 | .ashr64
  | .add32 | .sub32 | .and32 | .or32 | .xor32 | .mul32 | .shl32 | .lshr32 | .ashr32 => true
  | .udiv64 | .urem64 | .sdiv64 | .srem64
  | .udiv32 | .urem32 | .sdiv32 | .srem32
  | .blsr64 | .clz64 | .ctz64 | .popcnt64 | .clz32 | .ctz32 | .popcnt32
  | .bswap64 | .bswap32 | .bswap16
  | .zext8 | .zext16 | .zext32 | .sext8 | .sext16 | .sext32 => false

/-- Decidable predicate: `SinterSlot`s that have total native machine-code lowering
    (rejecting unsupported `aluImm` opcodes, unknown `fpSimd` opcodes, and unlowered
    abstract-heap `shape*` ops so zero silent miscompilations can ever pass emission
    or native certificate checking). -/
def slotSupportedNative : SinterSlot → Bool
  | .const64 .. | .mov .. | .alu .. | .wide .. | .cmp .. | .select ..
  | .atomicFence .. | .observePt .. | .call ..
  | .br .. | .brCond .. | .brTable .. | .tailCall .. | .ret .. | .trap .. => true
  | .sliceLoad _ _ _ vid .. | .sliceStore _ _ vid ..
  | .atomicLoad64 _ _ _ vid .. | .atomicStore64 _ _ vid .. | .atomicCas64 _ _ _ vid ..
  | .atomicRmw64 _ _ _ _ vid ..
  | .viewLen _ vid .. | .atomicOr64 _ vid .. => vid < 1024  -- A64 scaled LDR of the view table
  | .aluImm op .. => aluOpSupportsImm op
  | .fpSimd opCode .. => (Sinter.Isa.FloatSimd.FpSimdOp.ofCode? opCode).isSome
  | .shapeGuard .. | .shapeLoad .. | .shapeStore .. => false

/-- How the emitter represents a definition near a conditional branch. -/
inductive BranchValue where
  | ordinary
  | flags (cc : CmpCond) (imm : Option UInt64)
  | omit
  | result
  deriving Inhabited, DecidableEq

structure BranchInfo where
  values : Array BranchValue := #[]
  delayed : Option VReg := none
  deriving Inhabited

def BranchInfo.atReg (b : BranchInfo) (r : VReg) :=
  b.values[r.toNat]?.getD .ordinary

def entryFormals (fn : SinterFunc) : List VReg :=
  if fn.blocks.size > 0 then
    (fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt).getD []
  else []

def slotUsesTable : SinterSlot → Bool
    | .atomicLoad64 .. | .atomicStore64 .. | .atomicRmw64 .. | .atomicCas64 ..
    | .sliceLoad .. | .sliceStore .. | .viewLen .. | .atomicOr64 .. | .call .. | .tailCall .. => true
    | _ => false

def usesTable (fn : SinterFunc) : Bool :=
  (fn.decodeAllSlots.getD []).any slotUsesTable

def hasCalls (fn : SinterFunc) : Bool :=
  (fn.decodeAllSlots.getD []).any fun | .call .. => true | _ => false

def savedGprs (plan : AllocPlan) (bank : List UInt8) : List UInt8 :=
  bank.filter fun i => i < plan.numPhysUsed && plan.locs.contains (.physGpr i)

/-- A guard on the incoming word followed by an immediate return. No
    alternate edges may enter the unframed blocks or repeat the frame setup.
    The slow successor must start with a value definition, before any
    observation or use of a spill. -/
private def earlyReturn? (fn : SinterFunc) (blocks : Array (List SinterSlot))
    (vs : BranchInfo) : Option (VReg × VReg) := do
  let [p] := entryFormals fn | none
  let entry ← blocks[0]?
  let [.aluImm .and64 d a 1, .brCond c 1 _ 0 2 _ 0 _] :=
    entry.dropWhile (fun | .observePt .. => true | _ => false) | none
  guard (p == a && d == c && vs.atReg c == .flags .ne none)
  let [.const64 .i64 v _, .ret .i64 r _] ← blocks[1]? | none
  guard (v == r)
  let some first := (← blocks[2]?).head? | none
  let [start] := slotDefs first | none
  guard ((blocks.toList.drop 1).all fun b =>
    match b.getLast? with
    | some (.br t ..) => t > 2
    | some (.brTable _ off n d _) => (fn.tableEdges off n d).all (· > 2)
    | some (.brCond _ t _ _ f ..) => t > 2 && f > 2
    | _ => true)
  return (v, start)

/-- A fused definition must immediately precede its sole consumer in the
    same block. Count *all* uses, including edge arguments and dominated
    blocks. An adjacent one-use constant can become a compare immediate. -/
def branchInfoWith (fn : SinterFunc) (canDelay : Bool) (blocks : Array (List SinterSlot)) : BranchInfo := Id.run do
  if fn.blocks.size == 1 then return {}
  let mut uses := Array.replicate fn.numRegs.toNat (0 : Nat)
  for block in blocks.toList do
    for sl in block do
      for r in slotUses fn sl do
        uses := uses.modify r.toNat (· + 1)
  let once := fun (r : VReg) => uses[r.toNat]? == some 1
  let mut vs := Array.replicate fn.numRegs.toNat BranchValue.ordinary
  for block in blocks.toList do
    let .brCond c .. :: sl :: rest := block.reverse | continue
    if !once c then continue
    match sl with
    | .cmp cc _ d _ b =>
      if d == c then
        let mut imm := none
        if let .const64 _ r n :: _ := rest then
          if b == r && once r && n < 4096 then
            imm := some n
            vs := vs.set! r.toNat .omit
        vs := vs.set! c.toNat (.flags cc imm)
    | .aluImm .and64 d _ 1 =>
      if d == c then vs := vs.set! c.toNat (.flags .ne none)
    | .aluImm .lshr64 d word 1 =>
      -- A scalar comparison can cross a lowering region as a tagged Bool.
      -- Only elide a complete, contiguous, single-use encode/decode pair.
      let .aluImm .or64 w sh 1 :: .aluImm .shl64 u raw 1 :: .cmp cc _ v _ _ :: _ := rest
        | continue
      if c == d && word == w && sh == u && raw == v && once w && once u && once v then
        vs := vs.set! v.toNat (.flags cc none)
        vs := vs.set! u.toNat .omit
        vs := vs.set! w.toNat .omit
        vs := vs.set! c.toNat (.flags cc none)
    | _ => pure ()
  let info : BranchInfo := { values := vs }
  if canDelay then
    if let some (r, start) := earlyReturn? fn blocks info then
      return { values := vs.set! r.toNat .result, delayed := some start }
  return info

def branchInfo (fn : SinterFunc) (canDelay : Bool) : BranchInfo :=
  if fn.blocks.size == 1 then {} else
  branchInfoWith fn canDelay (fn.blockSlices.getD #[])

namespace TreeScan

structure Points where
  obs : List Obs := []
  calls : List (VReg × List VReg) := []

def points (fn : SinterFunc) (flow : Flow) : Points := Id.run do
  let mut result : Points := {}
  for b in (List.range fn.blocks.size).reverse do
    let mut live := flow.outs[b]!
    let mut pc := fn.blocks[b]!.endOp
    for sl in flow.bodies[b]!.reverse do
      pc := pc - 1
      for r in slotDefs sl do live := live.erase r
      if let .call _ _ tok .. := sl then
        result := { result with calls := (tok,live) :: result.calls }
      for r in slotUses fn sl do
        if !live.contains r then live := r :: live
      if let .observePt obsId _ := sl then
        result := { result with obs := (obsId,b.toUInt16,pc,live) :: result.obs }
  return result

end TreeScan

def computeObserveLiveSets (fn : SinterFunc) : List TreeScan.Obs :=
  (TreeScan.points fn (TreeScan.analyze fn)).obs
def computeCallLiveSets (fn : SinterFunc) : List (VReg × List VReg) :=
  (TreeScan.points fn (TreeScan.analyze fn)).calls

/-- Diagnostic hulls only. Never used to decide interference. -/
def computeLiveIntervals (fn : SinterFunc) :
    Array (Option (Nat × Nat)) × List TreeScan.Obs := Id.run do
  let flow := TreeScan.analyze fn
  let extend (a : Array (Option (Nat × Nat))) (pc : Nat) (r : VReg) :=
    if h : r.toNat < a.size then
      let (lo,hi) := a[r.toNat].getD (pc,pc)
      a.set r.toNat (some (min lo pc,max hi pc))
    else a
  let mut a := Array.replicate fn.numRegs.toNat none
  for b in List.range fn.blocks.size do
    let mut pc := fn.blocks[b]!.startOp.toNat
    for r in flow.ins[b]! ++ flow.params[b]! do a := extend a pc r
    for sl in flow.bodies[b]! do
      for r in slotUses fn sl ++ slotDefs sl do a := extend a pc r
      pc := pc + 1
    for r in flow.outs[b]! do a := extend a (pc - 1) r
  return (a,(TreeScan.points fn flow).obs)

def defaultCalleeSavedGprs (numPhysGprs : Nat) : List UInt8 :=
  if numPhysGprs == 16 then [12, 13, 14, 15]
  else if numPhysGprs == 10 || numPhysGprs == 9 then [0, 1, 2, 3]
  else []

namespace TreeScan

structure Bank where
  phys : UInt32 := 0
  stack : Nat := 0

private def bit (p : UInt8) : UInt32 := 1 <<< p.toUInt32

private def ctz (x : UInt32) : UInt8 :=
  ((x &&& (0 - x)).toNat.log2).toUInt8

private def full (n : Nat) : UInt32 :=
  if n >= 32 then 0xffffffff else (1 <<< n.toUInt32) - 1

private def Bank.mark (a : Bank) (l : RegLoc) (on : Bool) : Bank :=
  match l with
  | .physGpr p | .physSimd p =>
    { a with phys := if on then a.phys ||| bit p else a.phys &&& ~~~(bit p) }
  | .spill p | .spill128 p =>
    let m := 1 <<< p.toNat
    { a with stack := if on then a.stack ||| m else a.stack - (a.stack &&& m) }
  | .erased => a

private structure Colors where
  locs : Array RegLoc
  int : Bank := {}
  vec : Bank := {}
  gprs : Nat := 0
  simds : Nat := 0
  spills : Nat := 0
  wide : Nat := 0

private def Colors.mark (s : Colors) (l : RegLoc) (on : Bool) : Colors :=
  if l.isSimd then { s with vec := s.vec.mark l on }
  else { s with int := s.int.mark l on }

private structure Config where
  flow : Flow
  types : Array ValTy
  cross : Array Bool
  gp : UInt32
  fp : UInt32
  saved : UInt32
  cold : Array Bool := #[]

private def hint (vec : Bool) (pool : UInt32) (l : RegLoc) : UInt32 :=
  if vec != l.isSimd then 0 else match l with
    | .physGpr p | .physSimd p => pool &&& bit p
    | _ => 0

private def paint (cfg : Config) (s : Colors) (r : VReg) (reuse : RegLoc) : Colors :=
  let i := r.toNat
  let ty := cfg.types[i]?.getD .tok
  if ty == .tok || ty == .shapeGuard || i >= s.locs.size then s else
  let vec := ty == .v128 || ty == .f32 || ty == .f64
  let bank := if vec then s.vec else s.int
  let avail := if !vec && cfg.cold[i]?.getD false then 0 else
    (if vec then cfg.fp else cfg.gp) &&& ~~~bank.phys
  let loc := if avail == 0 then
      -- Lowest clear bit, also for frames larger than 32 slots.
      let slot := ((bank.stack + 1) ^^^ bank.stack).log2.toUInt16
      if vec then RegLoc.spill128 slot else .spill slot
    else
      let pref := if vec then avail else
        avail &&& (if cfg.cross[i]! then cfg.saved else ~~~cfg.saved)
      let pool := if pref == 0 then avail else pref
      let bias := cfg.flow.partners[i]!.foldl (init := 0) fun a y =>
        a ||| hint vec pool s.locs[y.toNat]!
      let dying := hint vec pool reuse
      let p := ctz (if bias != 0 then bias else if dying != 0 then dying else pool)
      if vec then RegLoc.physSimd p else .physGpr p
  let s := { s with locs := s.locs.set! i loc }
  let s := match loc with
    | .physGpr p => { s with gprs := max s.gprs (p.toNat+1) }
    | .physSimd p => { s with simds := max s.simds (p.toNat+1) }
    | .spill p => { s with spills := max s.spills (p.toNat+1) }
    | .spill128 p => { s with wide := max s.wide (p.toNat+1) }
    | .erased => s
  s.mark loc true

-- Distinguish read and write phases. Compute last uses in a single
-- reverse walk, using the block index as a generation stamp.
private def color (fn : SinterFunc) (tree : Tree) (cfg : Config) : Colors := Id.run do
  let flow := cfg.flow
  let mut s : Colors := { locs := Array.replicate fn.numRegs.toNat .erased }
  let mut seen := Array.replicate fn.numRegs.toNat fn.blocks.size
  for b in tree.order do
    s := { s with int := {}, vec := {} }
    for r in flow.ins[b]! do s := s.mark s.locs[r.toNat]! true
    for r in flow.outs[b]! do seen := seen.set! r.toNat b
    let mut body := []
    for sl in flow.bodies[b]!.reverse do
      let mut kills := []
      for r in slotUses fn sl do
        if r.toNat < seen.size && seen[r.toNat]! != b then
          seen := seen.set! r.toNat b
          kills := r :: kills
      body := (kills,slotDefs sl) :: body
    -- Take available incoming colors before unhinted parameters can
    -- occupy them. Parameters are simultaneous, including dead ones.
    let mut later := []
    for r in flow.params[b]! do
      let free := (flow.partners[r.toNat]?.getD []).any fun x =>
        let l := s.locs[x.toNat]!
        hint l.isSimd (~~~(if l.isSimd then s.vec.phys else s.int.phys)) l != 0
      if free then s := paint cfg s r .erased else later := r :: later
    -- Use reverse parameter order on ties, as in the ABI trace witnesses.
    for r in later do s := paint cfg s r .erased
    for r in flow.params[b]! do
      if r.toNat < seen.size && seen[r.toNat]! != b then s := s.mark s.locs[r.toNat]! false
    for (kills,defs) in body do
      let mut dying := RegLoc.erased
      let mut latest := 0
      for r in kills do
        let l := s.locs[r.toNat]!
        s := s.mark l false
        if r.toNat >= latest then
          dying := l
          latest := r.toNat
      for d in defs do
        if cfg.flow.used[d.toNat]?.getD false then s := paint cfg s d dying
  return s

-- A MIN miss in one arm can be expensive if the same unsplit
-- name is read often in another arm. Compare the two legal colorings
-- by counting actual frame accesses, without building a conflict graph.
def blockWeights (depth : Array Nat) : Array Nat := (depth.toList.map (fun d => 8 ^ d)).toArray

private def frameCost (fn : SinterFunc) (flow : Flow) (weights : Array Nat) (c : Colors) : Nat := Id.run do
  let mut cost := 0
  for (body, weight) in flow.bodies.toList.zip weights.toList do
    for s in body do
      for r in slotUses fn s ++ slotDefs s do
        match c.locs[r.toNat]? with
        | some (.spill _) | some (.spill128 _) => cost := cost + weight
        | _ => pure ()
  return cost

def allocateWith (fn : SinterFunc) (flow : Flow) (pts : Points) (ng nv : Nat)
    (saved : List UInt8) : AllocPlan := Id.run do
  let mut cross := Array.replicate fn.numRegs.toNat false
  for (_,rs) in pts.calls do
    for r in rs do
      if r.toNat < cross.size then cross := cross.set! r.toNat true
  let mask := saved.foldl (fun a p => if p < 32 then a ||| bit p else a) 0
  let tree := dominators flow
  let cfg : Config := ⟨flow,fn.regTypes,cross,full ng,full nv,mask,#[]⟩
  let first := color fn tree cfg
  -- A perfect coloring never pays for MIN. Under pressure reserve
  -- homes before coloring, so a replacement cannot retroactively
  -- invalidate a color in a previously visited sibling subtree.
  let c := if first.spills == 0 || ng == 0 then first else
    let minPlan := Sinter.Opt.Min.plan fn flow tree ng ng true
    let weights := blockWeights minPlan.depth
    let second := color fn tree { cfg with cold := minPlan.cold }
    if frameCost fn flow weights second <= frameCost fn flow weights first then second else first
  let obs := pts.obs.map fun (id,b,pc,rs) =>
    (id,b,pc,rs.map fun r => (r,c.locs[r.toNat]?.getD .erased))
  return ⟨c.gprs.toUInt8,c.simds.toUInt8,c.spills.toUInt16,c.wide.toUInt16,c.locs,obs⟩

def allocate (fn : SinterFunc) (ng nv : Nat) (saved : List UInt8) : AllocPlan :=
  let flow := analyze fn
  allocateWith fn flow (points fn flow) ng nv saved

end TreeScan

/-- Shared by both targets. Block arrays borrow slots from the same decode
used to compute the dominance tree, fusion candidates and live sets. -/
structure DecodedFunc where
  blocks : Array (Array SinterSlot)
  flow : TreeScan.Flow
  points : TreeScan.Points
  callLiveByTok : Array (List VReg)
  usesTable : Bool
  hasCalls : Bool

def indexCallLive (n : Nat) (calls : List (VReg × List VReg)) : Array (List VReg) :=
  if calls.isEmpty then #[] else
  calls.foldr (fun (tok,rs) a => a.modify tok.toNat (fun _ => rs)) (Array.replicate n [])

def callLiveTable (fn : SinterFunc) := indexCallLive fn.numRegs.toNat (computeCallLiveSets fn)

/-- Untrusted data is decoded once. Both validation and replay read the
    original unsliced stream as well as individual block windows. -/
structure ReplayData where
  slots : Option (List SinterSlot)
  slices : Option (Array (List SinterSlot))
  analysis : Thunk (TreeScan.Flow × TreeScan.Points)
  table : Bool
  calls : Bool

def ReplayData.flow (d : ReplayData) := d.analysis.get.1
def ReplayData.points (d : ReplayData) := d.analysis.get.2

def replayData (fn : SinterFunc) : ReplayData :=
  let slots := fn.decodeAllSlots
  let slices := fn.slicesFrom slots
  -- Defer the live-set walk until after the structural checks have passed.
  let analysis := Thunk.mk fun _ =>
    let flow := TreeScan.analyzeWithSlices fn (slices.getD (Array.replicate fn.blocks.size []))
    (flow, TreeScan.points fn flow)
  ⟨slots, slices, analysis, (slots.getD []).any slotUsesTable,
    (slots.getD []).any fun | .call .. => true | _ => false⟩

def ReplayData.native (d : ReplayData) : Option DecodedFunc := do
  let slots ← d.slots
  guard (slots.all slotSupportedNative)
  let blocks ← d.slices
  return ⟨(blocks.toList.map List.toArray).toArray, d.flow, d.points,
    indexCallLive d.flow.used.size d.points.calls, d.table, d.calls⟩

def decodeNative (fn : SinterFunc) : Option DecodedFunc := (replayData fn).native

/-- The proof ties every cached row to its input function, independently
    of the native witness. It is erased from the executable. -/
structure ModuleReplay (m : SinterModule) where
  rows : Array (SinterFunc × ReplayData)
  valid : rows = m.funcs.map (fun f => (f, replayData f))

def prepareReplay (m : SinterModule) : ModuleReplay m :=
  ⟨m.funcs.map (fun f => (f, replayData f)), rfl⟩

namespace ModuleReplay
variable {m : SinterModule}

def wf (c : ModuleReplay m) : Bool :=
  m.entryFunc.toNat < m.funcs.size &&
    c.rows.toList.all fun (f,d) => checkFuncSlices m.funcs f d.slices

theorem wf_eq (c : ModuleReplay m) : c.wf = checkModuleWf m := by
  simp only [wf, c.valid, Array.toList_map, List.all_map, Function.comp_def]
  rfl

def native (c : ModuleReplay m) : Option (Array DecodedFunc) :=
  c.rows.mapM fun row => row.2.native

theorem native_eq (c : ModuleReplay m) : c.native = m.funcs.mapM decodeNative := by
  simp only [native, c.valid, Array.mapM_map, Function.comp_def]
  rfl

def fetch (c : ModuleReplay m) (i : Nat) (f : SinterFunc) : ReplayData :=
  match c.rows[i]? with
  | some row => row.2
  | none => replayData f

theorem fetch_eq (c : ModuleReplay m) {i : Nat} {f : SinterFunc}
    (h : m.funcs[i]? = some f) : c.fetch i f = replayData f := by
  simp only [fetch, c.valid, Array.getElem?_map, h, Option.map_some]

#trjitt_verify_axioms wf_eq
#trjitt_verify_axioms native_eq
#trjitt_verify_axioms fetch_eq

end ModuleReplay

structure PreparedFunc extends DecodedFunc where
  plan : AllocPlan
  info : BranchInfo
  setup : Encoding
  teardown : Encoding

/-- Live points are already in program order. Consume one row per point. -/
def recordObservation (buf : CodeBuf) (id : UInt32) (bi pc : Nat)
    (live : List (VReg × RegLoc)) (physical : RegLoc → PhysLoc) : CodeBuf :=
  let row : ObserveEntry := ⟨id, bi.toUInt16, pc.toUInt32, buf.size.toUInt32,
    (live.map fun (r,loc) => (r,physical loc)).toArray⟩
  { buf with obs := buf.obs.push row }

/-- Compatibility entry point for native emitters and existing certificates. -/
def linearScanAlloc (fn : SinterFunc) (numPhysGprs : Nat) (numPhysSimds : Nat := 12)
    (calleeSavedGprs : List UInt8 := defaultCalleeSavedGprs numPhysGprs) : AllocPlan :=
  TreeScan.allocate fn numPhysGprs numPhysSimds calleeSavedGprs

/-! ## Canonical State Recovery from Physical Registers & Stack Spills at `ObservePt` -/

/-- Read a `RegLoc` from a physical host state `(readPhysGpr, readSpillSlot)`. -/
def readRegLoc (readGpr : UInt8 → UInt64) (readSpill : UInt16 → UInt64) : RegLoc → UInt64
  | .physGpr p  => readGpr p
  | .physSimd p => readGpr (128 + p)
  | .spill s    => readSpill s
  | .spill128 s => readSpill (32768 + s)
  | .erased     => 0

/-- Reconstruct canonical `SinterSSA` live register valuation at an `ObservePt` from its side-table
    (both as a direct lookup `recoverObserveReg?` and a dense `Array UInt64` `recoverObserveState`). -/
def recoverObserveReg? (liveMap : List (VReg × RegLoc))
    (readGpr : UInt8 → UInt64) (readSpill : UInt16 → UInt64) (r : VReg) : Option UInt64 :=
  match liveMap.find? (fun p => p.1 == r) with
  | some (_, loc) => some (readRegLoc readGpr readSpill loc)
  | none          => none

def recoverObserveState (numRegs : Nat) (liveMap : List (VReg × RegLoc))
    (readGpr : UInt8 → UInt64) (readSpill : UInt16 → UInt64) : Array UInt64 :=
  (List.range numRegs).foldl (init := Array.empty) fun acc ri =>
    acc.push ((recoverObserveReg? liveMap readGpr readSpill ri.toUInt16).getD 0)

/-- **Observation Side-Table Recovery Theorem (`#trjitt_verify_axioms`)**:
    Whenever `(r, loc) ∈ liveMap` (with distinct register keys in `liveMap`) and the physical host
    state `(readGpr, readSpill)` holds `canonVal r` at `loc`, `recoverObserveReg?` recovers the
    exact canonical value `some (canonVal r)` for every live SSA variable `r`! -/
theorem recoverObserveReg?_eq (liveMap : List (VReg × RegLoc))
    (readGpr : UInt8 → UInt64) (readSpill : UInt16 → UInt64)
    (canonVal : VReg → UInt64)
    (hnodup : (liveMap.map Prod.fst).Nodup)
    (hmatch : ∀ r loc, (r, loc) ∈ liveMap → readRegLoc readGpr readSpill loc = canonVal r) :
    ∀ r loc, (r, loc) ∈ liveMap →
      recoverObserveReg? liveMap readGpr readSpill r = some (canonVal r) := by
  induction liveMap with
  | nil =>
    intro _ _ hmem
    nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨rk, lk⟩
    rcases List.nodup_cons.mp hnodup with ⟨hnotIn, hndTl⟩
    intro r loc hmem
    unfold recoverObserveReg?
    simp only [List.find?_cons]
    by_cases heq : rk == r
    · simp only [heq]
      have hr : rk = r := beq_iff_eq.mp heq
      subst hr
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact congrArg some (hmatch rk lk (.head _))
      · exfalso
        have hmemFst : rk ∈ tl.map Prod.fst := by
          simpa using List.mem_map_of_mem (f := Prod.fst) htl
        exact hnotIn hmemFst
    · simp only [heq]
      rcases List.mem_cons.mp hmem with hhd | htl
      · injection hhd with hr _
        subst hr
        simp at heq
      · exact ih hndTl (fun r' l' hm' => hmatch r' l' (.tail _ hm')) r loc htl

#trjitt_verify_axioms recoverObserveReg?_eq

/-! ## Coalescing & Call-Crossing Allocation Witnesses -/

/-- Sample function with a short leaf value (`r0`, dies at `.call`) and a call-crossing
    value (`r1`, live across `.call`), plus a dying `.mov` (`r3 → r4`) that coalesces. -/
def sampleCallAndMovFunc : SinterFunc :=
  SinterFunc.ofSlots "call_and_mov" 2 .i64
    #[.i64, .i64, .tok, .i64, .i64, .i64, .tok, .i64]
    #[{ startOp := 0, endOp := 5, paramsOff := 0, paramsCnt := 2, tokParam := 2 }]
    #[.aluImm .add64 3 0 7,
      .mov .i64 4 3,
      .call .i64 5 6 0 2 1 2,
      .alu .add64 7 5 1,
      .ret .i64 7 6]
    #[0, 1, 4]

/-- Two-parameter countdown loop where exit block precedes loop body so both loop-carried
    parameters `(i, acc)` coalesce across the back-edge with zero parallel moves. -/
def sampleCoalesceLoopFunc : SinterFunc :=
  SinterFunc.ofSlots "coalesce_loop" 1 .i64
    #[.i64, .tok, .i64, .i64, .i64, .tok, .i64, .tok, .tok, .i64, .i64]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 2, endOp := 5, paramsOff := 3, paramsCnt := 2, tokParam := 5 },
      { startOp := 5, endOp := 6, paramsOff := 5, paramsCnt := 0, tokParam := 7 },
      { startOp := 6, endOp := 9, paramsOff := 5, paramsCnt := 0, tokParam := 8 }]
    #[.const64 .i64 2 0,
      .br 1 1 2 1,
      .observePt 1 5,
      .cmp .eq false 6 3 2,
      .brCond 6 2 5 0 3 5 0 5,
      .ret .i64 4 7,
      .alu .add64 9 4 3,
      .aluImm .sub64 10 3 1,
      .br 1 5 2 8]
    #[0, 0, 2, 3, 4, 10, 9]

set_option maxRecDepth 32768 in
/-- Coalescing witness:
    1. In `sampleLoopFunc`, entry param `3 → 5` and back-edge index `13 → 4` coalesce.
    2. In `sampleCoalesceLoopFunc`, BOTH loop back-edge arguments `(10 → 3, 9 → 4)` coalesce
       to `scheduleParallelMoves = []` (`0`-byte back-edge parallel moves on both x64 & ARM64!).
    3. In `sampleCallAndMovFunc`, dying `.mov` (`3 → 4`) coalesces to the same GPR (`0` bytes!). -/
theorem regalloc_coalesces_mov_and_loop_backedge :
    let pLoopX := linearScanAlloc sampleLoopFunc 10
    let pLoopA := linearScanAlloc sampleLoopFunc 16 16
    let pCoalX := linearScanAlloc sampleCoalesceLoopFunc 10
    let pCoalA := linearScanAlloc sampleCoalesceLoopFunc 16 16
    let pCallX := linearScanAlloc sampleCallAndMovFunc 10
    pLoopX.locOf 13 == pLoopX.locOf 4 &&
    pLoopX.locOf 3 == pLoopX.locOf 5 &&
    pLoopA.locOf 13 == pLoopA.locOf 4 &&
    pLoopA.locOf 3 == pLoopA.locOf 5 &&
    scheduleParallelMoves pCoalX pCoalX [10, 9] [3, 4] false == [] &&
    scheduleParallelMoves pCoalA pCoalA [10, 9] [3, 4] false == [] &&
    pCallX.locOf 4 == pCallX.locOf 3 := by decide +kernel

set_option maxRecDepth 32768 in
/-- Call-crossing witness: on both x86-64 (`0..3` callee-saved, `4..9` caller-saved) and ARM64
    (`12..15` callee-saved, `0..11` caller-saved), call-crossing `r1` gets a callee-saved GPR
    while non-call-crossing `r0` gets a caller-saved GPR! -/
theorem regalloc_prefers_callee_saved_across_call :
    let pX := linearScanAlloc sampleCallAndMovFunc 10
    let pA := linearScanAlloc sampleCallAndMovFunc 16 16
    (match pX.locOf 1, pX.locOf 0 with
     | .physGpr c, .physGpr l => c < 4 && 4 ≤ l
     | _, _ => false) &&
    (match pA.locOf 1, pA.locOf 0 with
     | .physGpr c, .physGpr l => 12 ≤ c && l < 12
     | _, _ => false) := by decide +kernel

#trjitt_verify_axioms regalloc_coalesces_mov_and_loop_backedge
#trjitt_verify_axioms regalloc_prefers_callee_saved_across_call

end Sinter.Backend
