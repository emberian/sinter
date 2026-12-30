-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Opt.LoopSim

/-! Natural-loop discovery and edge-sensitive unsigned comparison folding. -/
set_option autoImplicit false
namespace Sinter.Opt.LoopOpt
open Sinter.Ir
variable {f g : SinterFunc} {p q : UInt32} {r : Words} {a : Mem}

-- Each natural-loop descriptor comes from a backedge whose target dominates
-- its source. Grow the body backwards from the latch, stopping at the header.
structure Loop where
  header : Nat
  latch : Nat
  body : List Nat
  outside : List Nat
  deriving Repr, Inhabited

def grow (dom : AeGraph.DomInfo) (header : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc
  | _+1, [], acc => acc
  | k+1, x::xs, acc =>
    if acc.contains x then grow dom header k xs acc
    else grow dom header k ((dom.allPreds[x]?.getD []) ++ xs) (x :: acc)

def naturalLoops (f : SinterFunc) : List Loop :=
  if f.blocks.size < 2 then [] else
  let dom := AeGraph.computeDomInfo f
  let n := f.blocks.size
  (List.range n).flatMap fun h =>
    let ps := dom.allPreds[h]?.getD []
    let outside := ps.filter fun p => !dom.dominates h p
    ps.filterMap fun b =>
      if dom.dominates h b then
        some ⟨h,b,grow dom h (2*n+1) [b] [h],outside⟩
      else none

theorem pc_inc {p q : UInt32} : p+1 = q+1 ↔ p = q :=
  ⟨fun h => by simpa using congrArg (fun x : UInt32 => x - 1) h, by rintro rfl; rfl⟩

theorem pc_ne (p : UInt32) : p+1 ≠ p := by
  intro h
  have e := congrArg (fun x : UInt32 => x - p) h
  rw [UInt32.add_comm p 1] at e
  simp at e

theorem any_slot {o : Option SinterSlot} {s : SinterSlot} :
    o.any (AeGraph.slotEq s) = true ↔ o = some s := by
  cases o with
  | none => simp
  | some t => exact (AeGraph.slotEq_iff s t).trans (eq_comm.trans (by simp only [Option.some.injEq]))

namespace Bounds

def cond (lt : Bool) := if lt then CmpCond.ult else .uge
def bit (yes : Bool) : UInt64 := if yes then 1 else 0

theorem reuse (s t w : Bool) (x y : UInt64) :
    evalCmp (cond t) w x y = bit ((evalCmp (cond s) w x y != 0) == (s == t)) := by
  cases w
  · by_cases h : x < y
    · have h' : ¬ y ≤ x := UInt64.not_le.mpr h
      cases s <;> cases t <;> simp [bit,cond,evalCmp,h,h']
    · have h' : y ≤ x := UInt64.not_lt.mp h
      cases s <;> cases t <;> simp [bit,cond,evalCmp,h,h']
  · by_cases h : x.toUInt32 < y.toUInt32
    · have h' : ¬ y.toUInt32 ≤ x.toUInt32 := UInt32.not_le.mpr h
      cases s <;> cases t <;> simp [bit,cond,evalCmp,h,h']
    · have h' : y.toUInt32 ≤ x.toUInt32 := UInt32.not_lt.mp h
      cases s <;> cases t <;> simp [bit,cond,evalCmp,h,h']

structure Fact where
  guardPC : UInt32
  usePC : UInt32
  x : VReg
  y : VReg
  guardReg : VReg
  dst : VReg
  width32 : Bool
  guardLt : Bool
  useLt : Bool
  yes : Bool
  region : List (Nat × Nat)

/-- A union of half-open PC intervals, cut at the consuming comparison.
    The source transfer rules below require closure under every incoming
    jump and fallthrough, including malformed overlapping blocks. -/
def Fact.inside (c : Fact) (p : UInt32) : Bool :=
  p == c.usePC || c.region.any (fun (l,h) => l ≤ p.toNat && p.toNat < h)

def Fact.constant (c : Fact) := bit (c.yes == (c.guardLt == c.useLt))
def Fact.test (c : Fact) := SinterSlot.cmp (cond c.guardLt) c.width32 c.guardReg c.x c.y
def Fact.check (c : Fact) := SinterSlot.cmp (cond c.useLt) c.width32 c.dst c.x c.y

def Fact.safe (c : Fact) (p : UInt32) :=
  p != c.guardPC+1 && c.inside p != true && p != c.usePC+1

def Fact.pred (c : Fact) (f : SinterFunc) (i : Nat) (s : SinterSlot) : Bool :=
  (s.isTerminator || !c.inside (i.toUInt32+1) ||
    (c.inside i.toUInt32 && avoids (dsts s) [c.x,c.y])) &&
  (targets s).all fun e =>
    match f.blocks[e.b.toNat]? with
    | none => true
    | some block =>
      if !c.inside block.startOp then c.safe block.startOp else
      let keep := (f.getArgs block.paramsOff block.paramsCnt).any (fun ds => avoids ds [c.x,c.y])
      (block.startOp != c.guardPC+1 && block.startOp != c.usePC+1) &&
        ((c.inside i.toUInt32 && keep) ||
         (i == (c.guardPC+1).toNat &&
          match s with
          | .brCond d t _ _ u _ _ _ =>
            d == c.guardReg && (if c.yes then u else t) != e.b && keep
          | _ => false))

def Fact.enabled (c : Fact) (f : SinterFunc) :=
  (c.guardReg != c.x && c.guardReg != c.y) &&
  (c.guardReg.toNat < f.numRegs.toNat && c.dst.toNat < f.numRegs.toNat) &&
  (c.guardPC != c.usePC && c.inside (c.guardPC+1) != true && c.inside (c.usePC+1) != true) &&
  (f.blocks[0]?.any (fun b => c.safe b.startOp)) &&
  (f.getSlot? c.guardPC.toNat).any (AeGraph.slotEq c.test) &&
  (f.getSlot? c.usePC.toNat).any (AeGraph.slotEq c.check) &&
  allOps f (c.pred f)

def Fact.holds (c : Fact) (f : SinterFunc) : Inv := fun p r _ =>
  r.size = f.numRegs.toNat ∧
  (p = c.guardPC+1 → rdReg r c.guardReg =
    evalCmp (cond c.guardLt) c.width32 (rdReg r c.x) (rdReg r c.y)) ∧
  (c.inside p = true → evalCmp (cond c.useLt) c.width32 (rdReg r c.x) (rdReg r c.y) = c.constant) ∧
  (p = c.usePC+1 → rdReg r c.dst = c.constant)

def Fact.fold (c : Fact) (s : SinterSlot) : SinterSlot :=
  match s with
  | .brCond d b o n k l z t =>
    if d == c.dst then
      if c.constant != 0 then .br b o n t else .br k l z t
    else s
  | _ => s

def Fact.apply (c : Fact) (f : SinterFunc) :=
  let g := patch f c.usePC.toNat (.const64 .i64 c.dst c.constant)
  match f.getSlot? (c.usePC+1).toNat with
  | none => g
  | some s => patch g (c.usePC+1).toNat (c.fold s)

variable {c : Fact}

theorem away (size : r.size = f.numRegs.toNat) (h : c.safe p = true) :
    c.holds f p r a := by
  simp only [Fact.safe,Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨size,fun e => (h.1.1 e).elim,fun e => (h.1.2 e).elim,fun e => (h.2 e).elim⟩

theorem get_fold (h : f.getSlot? c.usePC.toNat = some c.check) (p : UInt32) :
    (c.apply f).getSlot? p.toNat =
    if p = c.usePC then some (.const64 .i64 c.dst c.constant)
    else if p = c.usePC+1 then (f.getSlot? p.toNat).map c.fold else f.getSlot? p.toNat := by
  let g := patch f c.usePC.toNat (.const64 .i64 c.dst c.constant)
  have a : ∀ q : UInt32, g.getSlot? q.toNat =
      if q = c.usePC then some (.const64 .i64 c.dst c.constant) else f.getSlot? q.toNat := by
    intro q
    unfold g; simp only [fetch h,UInt32.toNat_inj]
  unfold Fact.apply
  cases eq : f.getSlot? (c.usePC+1).toNat with
  | none =>
    by_cases e : p = c.usePC+1
    · subst p; simpa only [pc_ne,eq,↓reduceIte,Option.map_none] using a (c.usePC+1)
    · simpa [e] using a p
  | some s =>
    have next : g.getSlot? (c.usePC+1).toNat = some s := by rw [a,ite_eq_right (pc_ne _),eq]
    change (patch g (c.usePC+1).toNat (c.fold s)).getSlot? p.toNat = _
    simp only [fetch next,UInt32.toNat_inj,a]
    by_cases e : p = c.usePC+1
    · subst p; simp only [pc_ne,eq,↓reduceIte,Option.map_some]
    · simp [e]

theorem branch_fact {s : SinterSlot} {e : Edge} {ds : List VReg}
    (h : (match s with
      | .brCond d t _ _ u _ _ _ =>
        d == c.guardReg && (if c.yes then u else t) != e.b && avoids ds [c.x,c.y]
      | _ => false) = true) (hp : picked r s = some e)
    (guard : rdReg r c.guardReg = evalCmp (cond c.guardLt) c.width32 (rdReg r c.x) (rdReg r c.y))
    (vs : List UInt64) :
    evalCmp (cond c.useLt) c.width32 (rdReg (bindParams r ds vs) c.x)
      (rdReg (bindParams r ds vs) c.y) = c.constant := by
  cases s <;> try contradiction
  case brCond d t o n u l k tok =>
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
    obtain ⟨⟨rfl,no⟩,avoid⟩ := h
    have yes : (rdReg r c.guardReg != 0) = c.yes := by
      simp only [picked,choose] at hp
      cases h₁ : (rdReg r c.guardReg != 0) <;> cases h₂ : c.yes <;>
        simp [h₁] at hp <;> subst e <;> simp [h₂] at no <;> rfl
    rw [bind_read _ _ _ _ (avoids_ok avoid _ (by simp)),bind_read _ _ _ _ (avoids_ok avoid _ (by simp)),
      reuse c.guardLt,← guard,yes]
    rfl

theorem edges_ok {s : SinterSlot} (h : c.pred f p.toNat s = true)
    (inv : c.holds f p r a) (e : Edge) (hp : picked r s = some e) :
    edge f (c.apply f) (c.holds f) r a e := by
  intro hf hg xs ds _ hds
  have ab : (c.apply f).blocks = f.blocks := by
    unfold Fact.apply; split <;> rfl
  apply Land.same (by simp [ab])
  have size := (Dce.size_bind r ds (xs.map (rdReg r))).trans inv.1
  have chk := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e (picked_mem hp)
  simp only [Array.getElem?_eq_getElem hf] at chk
  split at chk
  · exact away size chk
  next =>
    obtain ⟨pos,src⟩ := Bool.and_eq_true_iff.mp chk
    simp only [Bool.and_eq_true,bne_iff_ne] at pos
    refine ⟨size,fun h => (pos.1 h).elim,fun _ => ?_,fun h => (pos.2 h).elim⟩
    rcases Bool.or_eq_true_iff.mp src with live | first
    · obtain ⟨inRegion,preserve⟩ := Bool.and_eq_true_iff.mp live
      rw [hds] at preserve
      have avoid := avoids_ok (ds := ds) (xs := [c.x,c.y]) preserve
      rw [bind_read _ _ _ _ (avoid _ (by simp)),bind_read _ _ _ _ (avoid _ (by simp))]
      exact inv.2.2.1 (by simpa [Nat.toUInt32] using inRegion)
    · obtain ⟨eq,chk⟩ := Bool.and_eq_true_iff.mp first
      have guard := inv.2.1 (UInt32.toNat_inj.mp (beq_iff_eq.mp eq))
      refine branch_fact (s := s) (ds := ds) ?_ hp guard _
      cases s <;> try contradiction
      simpa [hds] using chk

theorem fold_ok {s : SinterSlot} (h : post f (c.apply f) (c.holds f) p r a s)
    (eq : rdReg r c.dst = c.constant) :
    Rule f (c.apply f) (c.holds f) p r a (some s) (some (c.fold s)) := by
  cases s <;> try exact .keep h
  case brCond d t o n u l k tok =>
    by_cases hd : d = c.dst
    · subst d
      change edge f _ _ r a (choose r c.dst ⟨t,o,n⟩ ⟨u,l,k⟩) at h
      by_cases ht : (c.constant != 0) = true <;>
        simp only [choose,eq,ht,↓reduceIte,Fact.fold,beq_self_eq_true,Bool.false_eq_true] at h ⊢
      · exact Rule.taken (t := ⟨t,o,n⟩) (u := ⟨u,l,k⟩) (e := ⟨t,o,n⟩)
          (by simp only [choose,eq,ht,↓reduceIte]) h
      · exact Rule.taken (t := ⟨t,o,n⟩) (u := ⟨u,l,k⟩) (e := ⟨u,l,k⟩)
          (by simp only [choose,eq,ht,↓reduceIte,Bool.false_eq_true]) h
    · simp only [Fact.fold,beq_iff_eq,hd,↓reduceIte]
      exact .keep h

theorem same_info (h : f.argsSlab = g.argsSlab) (r : f.numRegs = g.numRegs)
    (b : f.blocks = g.blocks) : Info f g := by
  refine ⟨r,?_,by rw [b],?_,?_⟩
  · funext x y; simp only [SinterFunc.getArgs, SinterFunc.getArgs_eq_window,SinterFunc.getArgsWindow,h]
  · intro i x y; simp [b]
  · intro x y; simp [b]

theorem folded_info (c : Fact) (f : SinterFunc) : Info f (c.apply f) := by
  apply same_info <;> unfold Fact.apply <;> split <;> simp only [patch]

theorem sound (h : c.enabled f = true) : correct f (c.apply f) := by
  simp only [Fact.enabled,Bool.and_eq_true,any_slot,bne_iff_ne,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨nx,ny⟩,gr,dr⟩,⟨ne,diff⟩,outside⟩,entry⟩,test⟩,check⟩,pred⟩ := h
  have info := folded_info c f
  refine ⟨c.holds f,⟨info,?_,?_⟩⟩
  · intro he r a size
    rw [Array.getElem?_eq_getElem he] at entry
    exact away size entry
  intro p r a inv
  rw [get_fold check]
  have size := inv.1
  by_cases atUse : p = c.usePC
  · subst p
    rw [check,ite_eq_left rfl]
    apply Rule.known (inv.2.2.1 (by simp [Fact.inside]))
    refine ⟨by simp [size],fun h => (ne (pc_inc.mp h).symm).elim,
      fun h => (outside h).elim,fun _ => rd_set (by rw [size]; exact dr) _⟩
  rw [ite_eq_right atUse]
  by_cases atTest : p = c.guardPC
  · subst p
    rw [test]
    have sameTest : c.fold c.test = c.test := rfl
    simp only [Option.map_some,sameTest,ite_self]
    apply Rule.keep
    simp only [Fact.test,post]
    refine ⟨by simp [size],fun _ => ?_,fun h => (diff h).elim,fun h => (ne (pc_inc.mp h)).elim⟩
    rw [rd_set (by rw [size];exact gr),← rd_other _ _ _ _ (Ne.symm nx),← rd_other _ _ _ _ (Ne.symm ny)]
  cases hs : f.getSlot? p.toNat with
  | none => simp only [Option.map_none,ite_self]; exact .bad
  | some s =>
    have ok := atOp pred hs
    have more (nt : s.isTerminator = false) (u : Words) (b : Mem) (sz : u.size = r.size)
        (reads : ∀ x, x ∉ dsts s → rdReg r x = rdReg u x) : c.holds f (p+1) u b := by
      refine ⟨sz.trans size,fun h => (atTest (pc_inc.mp h)).elim,?_,fun h => (atUse (pc_inc.mp h)).elim⟩
      intro use
      have step := (Bool.and_eq_true_iff.mp ok).1
      simp only [nt,Bool.false_or,show p.toNat.toUInt32 = p by simp [Nat.toUInt32],
        use,Bool.not_true,Bool.and_eq_true] at step
      have avoid := avoids_ok step.2
      rw [← reads _ (avoid c.x (by simp)),← reads _ (avoid c.y (by simp))]
      exact inv.2.2.1 step.1
    have pr : post f (c.apply f) (c.holds f) p r a s := by
      apply ordinary s (edges_ok ok inv)
      · exact fun nt _ _ hf => more nt _ _ hf.1.symm hf.2.1
      · intro call d z b hd
        have nt : s.isTerminator = false := by cases s <;> first | rfl | contradiction
        exact more nt _ _ (Dce.size_wr ..) (written s r a d z hd).2.1
    split
    · next e => exact fold_ok pr (inv.2.2.2 e)
    · exact .keep pr

def sense : CmpCond → Option Bool
  | .ult => some true
  | .uge => some false
  | _ => none

-- The edge may dominate a whole subtree. The syntactic transfer above
-- handles shared successors and loop-carried parameter redefinitions.
def candidates (f : SinterFunc) (dom : AeGraph.DomInfo) (blocks : List Nat) (i : Nat) :
    List Fact := Id.run do
  let some b := f.blocks[i]? | return []
  if b.endOp.toNat < b.startOp.toNat + 2 then return []
  let p := b.endOp - 2
  let some (.cmp cc w d x y) := f.slotReader p.toNat | return []
  let some lt := sense cc | return []
  let some (.brCond r t _ _ u _ _ _) := f.slotReader (p+1).toNat | return []
  if r != d || t == u then return []
  return [(true,t),(false,u)].flatMap fun (yes,j) =>
    if !blocks.contains j.toNat then [] else
    let subtree := blocks.filter fun k => k != i && dom.dominates j.toNat k
    subtree.flatMap fun k =>
      let a := f.blocks[k]!
      (List.range (a.endOp.toNat - a.startOp.toNat)).filterMap fun n => do
        let pc := a.startOp.toNat + n
        let .cmp cc' w' dst x' y' ← f.slotReader pc | none
        let lt' ← sense cc'
        if (x,y,w) != (x',y',w') then none else
        let path := grow dom j.toNat (2*f.blocks.size+1) [k] [j.toNat]
        let area := (subtree.filter path.contains).map fun v =>
          let z := f.blocks[v]!
          (z.startOp.toNat,if v == k then pc else z.endOp.toNat)
        return ⟨p,pc.toUInt32,x,y,d,dst,w,lt,lt',yes,area⟩

private def scanCandidateSlots (f : SinterFunc) (dom : AeGraph.DomInfo)
    (subtree : List Nat) (p : UInt32) (x y d : VReg) (w lt yes : Bool)
    (j : UInt16) (k : Nat) (pc : Nat) : List SinterSlot → List Fact
  | [] => []
  | s :: rest =>
    let tail := scanCandidateSlots f dom subtree p x y d w lt yes j k (pc + 1) rest
    match s with
    | .cmp cc' w' dst x' y' =>
      match sense cc' with
      | none => tail
      | some lt' =>
        if (x,y,w) != (x',y',w') then tail else
        let path := grow dom j.toNat (2*f.blocks.size+1) [k] [j.toNat]
        let area := (subtree.filter path.contains).map fun v =>
          let z := f.blocks[v]!
          (z.startOp.toNat,if v == k then pc else z.endOp.toNat)
        ⟨p,pc.toUInt32,x,y,d,dst,w,lt,lt',yes,area⟩ :: tail
    | _ => tail

def candidatesFromSlices (f : SinterFunc) (bSlices : Array (List SinterSlot))
    (dom : AeGraph.DomInfo) (blocks : List Nat) (i : Nat) : List Fact := Id.run do
  let some b := f.blocks[i]? | return []
  let some biSlots := bSlices[i]? | return []
  if b.endOp.toNat < b.startOp.toNat + 2 then return []
  let p := b.endOp - 2
  let SinterSlot.brCond r t _ _ u _ _ _ :: SinterSlot.cmp cc w d x y :: _ := biSlots.reverse | return []
  let some lt := sense cc | return []
  if r != d || t == u then return []
  return [(true,t),(false,u)].flatMap fun (yes,j) =>
    if !blocks.contains j.toNat then [] else
    let subtree := blocks.filter fun k => k != i && dom.dominates j.toNat k
    subtree.flatMap fun k =>
      let a := f.blocks[k]!
      scanCandidateSlots f dom subtree p x y d w lt yes j k a.startOp.toNat (bSlices[k]?.getD [])

theorem scalar_apply (h : c.enabled f = true) (low : scalar f = true) :
    scalar (c.apply f) = true := by
  have chk := any_slot.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have num : (c.apply f).numOps = f.numOps := by unfold Fact.apply; split <;> rfl
  unfold scalar at low ⊢
  rw [allOps_eq_slow] at low ⊢
  unfold allOpsSlow at low ⊢
  rw [num,List.all_eq_true]
  intro i hi
  have lt := List.mem_range.mp hi
  have h₁ : i.toUInt32.toNat = i := by
    exact Nat.mod_eq_of_lt (Nat.lt_trans lt f.numOps.toNat_lt)
  have get := get_fold chk i.toUInt32
  rw [h₁] at get
  rw [get]
  by_cases eu : i.toUInt32 = c.usePC <;> simp only [eu,↓reduceIte]
  · rfl
  · have ok := List.all_eq_true.mp low i hi
    by_cases ej : i.toUInt32 = c.usePC+1 <;> simp only [ej,↓reduceIte]
    · cases hs : f.getSlot? i with
      | none => rfl
      | some s =>
        rw [hs] at ok
        cases s <;> try exact ok
        simp only [Option.map_some,Fact.fold]
        split <;> first | rfl | split <;> rfl
    · exact ok

end Bounds

end Sinter.Opt.LoopOpt
