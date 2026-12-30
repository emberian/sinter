-- SPDX-License-Identifier: AGPL-3.0-only
-- Dense SSA IDs make Nat a convenient arbitrary-width bitset.
abbrev Bits := Nat

def bit (x : Nat) : Bits := 1 <<< x
def member (s : Bits) (x : Nat) : Bool := (s &&& bit x) != 0
def minus (a b : Bits) := a ^^^ (a &&& b)

structure Inst where
  dst : Nat
  args : Array Nat
  move : Bool := false
  deriving Inhabited

structure Edge where
  target : Nat
  -- Parallel copies into successor phi destinations.
  copies : Array (Nat × Nat) := #[]
  deriving Inhabited

structure Block where
  code : Array Inst
  edges : Array Edge
  deriving Inhabited

abbrev CFG := Array Block

partial def visit (cfg : CFG) (i : Nat) (seen : Bits) (post : Array Nat) : Bits × Array Nat := Id.run do
  if member seen i then return (seen,post)
  let mut s := seen ||| bit i
  let mut order := post
  for edge in cfg[i]!.edges do
    let (s',o) := visit cfg edge.target s order
    s := s'
    order := o
  return (s,order.push i)

def predecessors (cfg : CFG) : Array (Array Nat) := Id.run do
  let mut pred := Array.replicate cfg.size #[]
  for i in [:cfg.size] do
    for e in cfg[i]!.edges do pred := pred.modify e.target (·.push i)
  return pred

def dominators (cfg : CFG) (order : Array Nat) : Array Bits := Id.run do
  let pred := predecessors cfg
  let allBits := bit cfg.size - 1
  let mut dom := (Array.replicate cfg.size allBits).set! 0 1
  repeat
    let mut changed := false
    for b in order do
      if b == 0 then continue
      let common := pred[b]!.foldl (fun d p => d &&& dom[p]!) allBits
      let d := common ||| bit b
      if d != dom[b]! then
        dom := dom.set! b d
        changed := true
    if !changed then break
  return dom

structure Flow where
  defs : Bits := 0
  uses : Bits := 0
  liveIn : Bits := 0
  liveOut : Bits := 0
  deriving Inhabited

def summarize (b : Block) : Flow := Id.run do
  let mut d := 0
  let mut u := 0
  for inst in b.code do
    for x in inst.args do
      if !member d x then u := u ||| bit x
    d := d ||| bit inst.dst
  return { defs := d, uses := u }

def liveness (cfg : CFG) (order : Array Nat) : Array Flow := Id.run do
  let mut info := cfg.map summarize
  let backward := order.reverse
  repeat
    let mut changed := false
    for b in backward do
      let mut out := 0
      for e in cfg[b]!.edges do
        out := out ||| info[e.target]!.liveIn
        for (src,_) in e.copies do out := out ||| bit src
      let f := info[b]!
      let input := f.uses ||| minus out f.defs
      if input != f.liveIn || out != f.liveOut then
        changed := true
        info := info.set! b { f with liveIn := input, liveOut := out }
    if !changed then break
  return info

-- Split module
structure Segment where
  id : Nat
  start : Nat
  stop : Nat
  hint : Option Nat := none
  deriving Inhabited

-- Split live ranges at block boundaries. Number reads before writes so a
-- dying source and the destination of a copy may share a physical slot.
def segments (block : Block) (flow : Flow) (count : Nat) : Array Segment := Id.run do
  let mut last := Array.replicate count 0
  let mut ranges := #[]
  for i in [:block.code.size] do
    let inst := block.code[i]!
    for x in inst.args do last := last.set! x (2*i+1)
  for x in [:count] do
    if member flow.liveOut x then last := last.set! x (2*block.code.size+1)
    if member flow.liveIn x then ranges := ranges.push ⟨x,0,last[x]!,none⟩
  for i in [:block.code.size] do
    let inst := block.code[i]!
    let start := 2*i+2
    let hint := if inst.move then inst.args[0]? else none
    ranges := ranges.push ⟨inst.dst,start,max start last[inst.dst]!,hint⟩
  return ranges

structure Allocation where
  slots : Array Nat
  spills : Nat
  coalesced : Nat
  deriving Inhabited

def allocate (ranges : Array Segment) (preferred : Array Nat) (regs : Nat) : Allocation := Id.run do
  let mut slots := Array.replicate preferred.size regs
  let mut occupiedUntil := Array.replicate regs 0
  let mut spills := 0
  let mut joined := 0
  for r in ranges do
    let pref := match r.hint with
      | some src => slots[src]!
      | none => preferred[r.id]!
    let mut reg := regs
    if pref < regs && occupiedUntil[pref]! ≤ r.start then
      reg := pref
      if r.hint.isSome then joined := joined+1
    else
      for j in [:regs] do
        if occupiedUntil[j]! ≤ r.start then
          reg := j
          break
    if reg == regs then
      spills := spills+1
      reg := regs + r.id
    else occupiedUntil := occupiedUntil.set! reg (r.stop+1)
    slots := slots.set! r.id reg
  return ⟨slots,spills,joined⟩

def plan (cfg : CFG) (order : Array Nat) (live : Array Flow) (count regs : Nat) :
    Array Allocation := Id.run do
  let mut results := Array.replicate cfg.size (default : Allocation)
  let mut pref := Array.replicate count regs
  for b in order do
    let segs := segments cfg[b]! live[b]! count
    let alloc := allocate segs pref regs
    results := results.set! b alloc
    for r in segs do pref := pref.set! r.id alloc.slots[r.id]!
    for e in cfg[b]!.edges do
      for (src,dst) in e.copies do pref := pref.set! dst alloc.slots[src]!
  return results

-- Account for required transfers across split ranges, including both arms
-- of a diamond and loop backedges. Spilled IDs have stable stack slots.
def transfers (a : Array Allocation) (live : Array Flow) (b : Nat) (e : Edge) : Nat := Id.run do
  let src := a[b]!.slots
  let dst := a[e.target]!.slots
  let mut copies := 0
  for i in [:src.size] do
    if member live[e.target]!.liveIn i && src[i]! != dst[i]! then copies := copies+1
  for (x,y) in e.copies do
    if src[x]! != dst[y]! then copies := copies+1
  return copies

-- Split module
def cfgFor (n : Nat) : CFG := Id.run do
  let mut cfg := #[]
  for i in [:n] do
    let b := 4*i
    let v := 8*i
    let args := if i == 0 then #[] else #[v-1,0]
    let head : Array Inst := #[⟨v,args,false⟩, ⟨v+1,#[v,0],false⟩]
    cfg := cfg.push ⟨head,#[⟨b+1,#[]⟩,⟨b+2,#[]⟩]⟩
    for arm in [:2] do
      let x := v+2+2*arm
      let code : Array Inst := #[⟨x,#[v+arm,v+1,0],false⟩, ⟨x+1,#[x],true⟩]
      cfg := cfg.push ⟨code,#[⟨b+3,#[(x+1,v+6)]⟩]⟩
    let mut edges : Array Edge := #[]
    if i+1 < n then edges := edges.push ⟨b+4,#[]⟩
    if i%5 == 4 then edges := edges.push ⟨b+1,#[]⟩
    cfg := cfg.push ⟨#[⟨v+6,#[],false⟩,⟨v+7,#[v+6,v,v+1,0],false⟩],edges⟩
  return cfg

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let cfg := cfgFor n
  let order := (visit cfg 0 0 #[]).2.reverse
  if order.size != cfg.size then return 0
  let dom := dominators cfg order
  let live := liveness cfg order
  let alloc := plan cfg order live (8*n) 4
  let mut h : UInt64 := 13
  for b in order do
    if !member dom[b]! (b/4*4) || !member dom[b]! b then return 0
    let a := alloc[b]!
    h := h*131 + (a.spills*31+a.coalesced).toUInt64
    for inst in cfg[b]!.code do h := h*131 + a.slots[inst.dst]!.toUInt64
    for e in cfg[b]!.edges do
      h := h*65599 + (transfers alloc live b e).toUInt64
      if member dom[b]! e.target then h := h+1
    h := h ^^^ (live[b]!.liveOut >>> (2*b)).toUInt64
  return h
