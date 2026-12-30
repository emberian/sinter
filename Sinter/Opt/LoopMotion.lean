-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Opt.LoopBounds

/-! Natural loops in the serialized IR. The unit of motion is a header
instruction immediately following its preheader's unconditional jump.
Rotate it across that jump and advance the header. This keeps observation
PCs fixed and executes even a possibly missing view query on the same
first path. No entry observation may be crossed. -/
set_option autoImplicit false
namespace Sinter.Opt.LoopOpt
open Sinter.Ir
variable {f g : SinterFunc} {p q : UInt32} {r : Words} {a : Mem}

namespace Motion

def read : SinterSlot → Option (VReg × Value)
  | .const64 ty d n => some (d,.lit ty n)
  | .alu op d x y => if Dce.totalAlu op then some (d,.bin op x y) else none
  | .aluImm op d x n => if Dce.totalAlu op then some (d,.imm op x n) else none
  | .cmp cc w d x y => some (d,.test cc w x y)
  | .viewLen d vid _ => some (d,.len vid)
  | .sliceLoad .w64 true d vid x _ off => some (d,.word vid x off)
  | _ => none

def inputs : Value → List VReg
  | .bin _ x y | .test _ _ x y => [x,y]
  | .imm _ x _ | .word _ x _ => [x]
  | _ => []

structure Lift where
  pc : UInt32
  e : Edge
  tok : VReg
  d : VReg
  v : Value
  inTok : VReg

def Lift.jump (c : Lift) := SinterSlot.br c.e.b c.e.off c.e.cnt c.tok
def Lift.src (c : Lift) := c.v.slot c.d c.inTok
def Lift.watch (c : Lift) := c.d :: inputs c.v
def Lift.head (c : Lift) := c.pc+1

def needsMemory : Value → Bool
  | .word .. => true
  | _ => false

def Lift.after (c : Lift) (i : Nat) (s : SinterSlot) :=
  if i < c.pc.toNat then (targets s).isEmpty
  else if c.head.toNat < i then
    (targets s).all (fun e => e.b != 0) && avoids (dsts s) c.watch &&
    (!isCall s || match c.v with | .len _ | .word .. => false | _ => true) &&
    (!needsMemory c.v || readOnly s)
  else true

def Lift.starts (c : Lift) (f : SinterFunc) (i : Nat) :=
  if i == 0 then true else
  let b := f.blocks[i]!
  (if i == c.e.b.toNat then b.startOp == c.head else c.head.toNat < b.startOp.toNat) &&
    (f.getArgs b.paramsOff b.paramsCnt).any (fun ds => avoids ds c.watch)

def Lift.enabled (c : Lift) (f : SinterFunc) : Bool :=
  (c.e.b != 0 && c.e.b.toNat < f.blocks.size) &&
  (c.pc.toNat + 1 = c.head.toNat && c.head.toNat + 1 = (c.head+1).toNat) &&
  (f.blocks[0]!.startOp.toNat ≤ c.pc.toNat && f.blocks[0]!.endOp == c.head) &&
  (f.blocks[c.e.b.toNat]!.endOp.toNat > c.head.toNat+1) &&
  (f.getSlot? c.pc.toNat).any (AeGraph.slotEq c.jump) &&
  (f.getSlot? c.head.toNat).any (AeGraph.slotEq c.src) &&
  (! (inputs c.v).contains c.d && c.d.toNat < f.numRegs.toNat) &&
  (f.getArgs c.e.off c.e.cnt).any (fun xs => !xs.contains c.d) &&
  (List.range f.blocks.size).all (c.starts f) &&
  allOps f c.after

def Lift.moveBlock (c : Lift) (i : Nat) (b : SinterBlock) :=
  if i == 0 then {b with endOp := c.head+1}
  else if i == c.e.b.toNat then {b with startOp := c.head+1} else b

def Lift.apply (c : Lift) (f : SinterFunc) :=
  let g := patch (patch f c.pc.toNat (c.v.slot c.d c.tok)) c.head.toNat c.jump
  {g with blocks := f.blocks.mapIdx c.moveBlock}

def Lift.ready (c : Lift) (r : Words) (a : Mem) :=
  c.v.eval r a = some (rdReg r c.d)

def Lift.holds (c : Lift) (f : SinterFunc) : Inv := fun p r a =>
  r.size = f.numRegs.toNat ∧ p ≠ c.head ∧ (c.head.toNat < p.toNat → c.ready r a)

variable {c : Lift} {v : Value}

theorem same_value {r u : Words} {a b : Mem}
    (reads : ∀ x ∈ inputs v, rdReg r x = rdReg u x)
    (lens : ∀ i : Nat, a[i]?.map (·.byteLen) = b[i]?.map (·.byteLen))
    (mem : needsMemory v = true → a = b) :
    v.eval r a = v.eval u b := by
  cases v <;> simp [inputs] at reads <;> simp only [Value.eval]
  case word => rw [reads,mem rfl]
  all_goals first | rfl | exact lens _ | rw [reads.1,reads.2] | rw [reads]

theorem stable {r u : Words} {a b : Mem} (h : c.ready r a)
    (reads : ∀ x ∈ c.watch, rdReg r x = rdReg u x)
    (lens : ∀ i : Nat, a[i]?.map (·.byteLen) = b[i]?.map (·.byteLen))
    (mem : needsMemory c.v = true → a = b) :
    c.ready u b := by
  simp only [Lift.watch,List.mem_cons,forall_eq_or_imp] at reads
  rw [Lift.ready,← same_value reads.2 lens mem,← reads.1]
  exact h

theorem wr_same (r : Words) (d : VReg) :
    wrReg r d (rdReg r d) = r := by
  unfold wrReg rdReg
  by_cases h : d.toNat < r.size <;> simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,h]

theorem swap {d e : VReg} (ne : d ≠ e) (r : Words) (x y : UInt64) :
    wrReg (wrReg r d x) e y = wrReg (wrReg r e y) d x := by
  have notEq : d.toNat ≠ e.toNat := fun h => ne (UInt16.toNat_inj.mp h)
  by_cases hd : d.toNat < r.size <;> by_cases he : e.toNat < r.size <;>
    simp [wrReg,Array.set!_eq_setIfInBounds,Array.setIfInBounds,hd,he]
  apply Array.ext
  · simp
  intro i h k
  simp [Array.getElem_set]
  split <;> split <;> first | rfl | omega

theorem commute (r : Words) (d : VReg) (z : UInt64) (ds xs : List VReg)
    (hd : d ∉ ds) (hx : d ∉ xs) :
    bindParams (wrReg r d z) ds (xs.map (rdReg (wrReg r d z))) =
    wrReg (bindParams r ds (xs.map (rdReg r))) d z := by
  rw [show xs.map (rdReg (wrReg r d z)) = xs.map (rdReg r) from
    List.map_congr_left fun x h => (rd_other r d x z (by rintro rfl; contradiction)).symm]
  generalize xs.map (rdReg r) = vs
  induction ds generalizing vs r with
  | nil => rfl
  | cons e ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.mem_cons,not_or] at hd
      change bindParams (wrReg (wrReg r d z) e v) ds vs = wrReg (bindParams (wrReg r e v) ds vs) d z
      rw [swap hd.1,ih _ hd.2 vs]

theorem sameArgs (h : f.argsSlab = g.argsSlab) : f.getArgs = g.getArgs := by
  funext x y
  simp only [SinterFunc.getArgs, SinterFunc.getArgs_eq_window,SinterFunc.getArgsWindow,h]

theorem info (c : Lift) (f : SinterFunc) : Info f (c.apply f) := by
  refine ⟨rfl,?_,by simp [Lift.apply],?_,?_⟩
  · apply sameArgs
    simp only [Lift.apply,patch]
  · intro i h k
    simp only [Lift.apply,Array.getElem_mapIdx,Lift.moveBlock]
    split <;> first | exact ⟨rfl,rfl⟩ | split <;> exact ⟨rfl,rfl⟩
  · intro h k
    simp [Lift.apply,Lift.moveBlock]

theorem block (c : Lift) (f : SinterFunc) {i : Nat} (h : i < f.blocks.size)
    (k : i < (c.apply f).blocks.size) :
    (c.apply f).blocks[i] = c.moveBlock i f.blocks[i] := by
  simp [Lift.apply]

theorem get_blocks (f : SinterFunc) (bs : Array SinterBlock) (p : Nat) :
    ({f with blocks := bs} : SinterFunc).getSlot? p = f.getSlot? p := by
  simp only [SinterFunc.getSlot?]

theorem get_rot (br : f.getSlot? c.pc.toNat = some c.jump)
    (slot : f.getSlot? c.head.toNat = some c.src) (ne : c.pc ≠ c.head) (p : UInt32) :
    (c.apply f).getSlot? p.toNat =
    if p = c.head then some c.jump else
    if p = c.pc then some (c.v.slot c.d c.tok) else f.getSlot? p.toNat := by
  let g := patch f c.pc.toNat (c.v.slot c.d c.tok)
  have hs : g.getSlot? c.head.toNat = some c.src := by
    unfold g
    simp only [fetch br,UInt32.toNat_inj,Ne.symm ne,↓reduceIte,slot]
  unfold Lift.apply
  rw [get_blocks]
  change (patch g c.head.toNat c.jump).getSlot? p.toNat = _
  simp only [fetch hs,UInt32.toNat_inj]
  unfold g
  simp only [fetch br,UInt32.toNat_inj]

def Starts (c : Lift) (f : SinterFunc) :=
  ∀ i, i < f.blocks.size → c.starts f i = true

theorem start_ok (h : Starts c f) {i : Nat} (hi : i < f.blocks.size) (pos : i ≠ 0) :
    (if i = c.e.b.toNat then f.blocks[i].startOp = c.head
      else c.head.toNat < f.blocks[i].startOp.toNat) ∧
    ∃ ds, f.getArgs f.blocks[i].paramsOff f.blocks[i].paramsCnt = some ds ∧
      ∀ x ∈ c.watch, x ∉ ds := by
  have ok := h i hi
  simp only [Lift.starts,beq_iff_eq,pos,↓reduceIte,getElem!_pos f.blocks i hi,Bool.and_eq_true] at ok
  constructor
  · split <;> simp_all
  · cases eq : f.getArgs f.blocks[i].paramsOff f.blocks[i].paramsCnt with
    | none => rw [eq] at ok; cases ok.2
    | some ds =>
      rw [eq] at ok
      exact ⟨ds,rfl,avoids_ok ok.2⟩

theorem bind_ready (h : c.ready r a) (ds : List VReg) (vs : List UInt64)
    (ok : ∀ x ∈ c.watch, x ∉ ds) : c.ready (bindParams r ds vs) a :=
  stable h (fun x hx => (bind_read r ds vs x (ok x hx)).symm) (fun _ => rfl) (fun _ => rfl)

theorem later_edge (starts : Starts c f) (next : c.head.toNat+1 = (c.head+1).toNat)
    (slot : f.getSlot? c.head.toNat = some c.src) (ready : c.ready r a)
    (size : r.size = f.numRegs.toNat) (e : Edge) (nz : e.b ≠ 0) :
    edge f (c.apply f) (c.holds f) r a e := by
  intro hf hg xs ds _ hd
  have pos : e.b.toNat ≠ 0 := fun h => nz (UInt16.toNat_inj.mp h)
  obtain ⟨start,ys,hy,avoid⟩ := start_ok starts hf pos
  rw [hd] at hy
  cases hy
  have ready' := bind_ready ready _ (xs.map (rdReg r)) avoid
  have size' := (Dce.size_bind r ds (xs.map (rdReg r))).trans size
  rw [block c f hf hg]
  by_cases eq : e.b.toNat = c.e.b.toNat
  · rw [ite_eq_left eq] at start
    simp only [Lift.moveBlock,beq_iff_eq,pos,↓reduceIte,start]
    rw [ite_eq_left eq]
    exact .skip c.d c.inTok c.v _ slot ready' (wr_same ..) rfl
      ⟨size',pc_ne _,fun _ => ready'⟩
  · rw [ite_eq_right eq] at start
    simp only [Lift.moveBlock,beq_iff_eq,pos,eq,↓reduceIte]
    exact .same rfl ⟨size',by intro e; rw [e] at start; omega,fun _ => ready'⟩

theorem motion_init (starts : Starts c f) (h : c.e.b.toNat < f.blocks.size)
    (nz : c.e.b ≠ 0) (args : (f.getArgs c.e.off c.e.cnt).any (fun xs => !xs.contains c.d) = true)
    (size : r.size = f.numRegs.toNat)
    (ne : c.d ∉ inputs c.v) (hd : c.d.toNat < f.numRegs.toNat)
    (slot : f.getSlot? c.head.toNat = some c.src)
    (jump : (c.apply f).getSlot? c.head.toNat = some c.jump) :
    Rotation f (c.apply f) (c.holds f) c.pc r a c.e c.tok c.d c.v := by
  have k := (info c f).blocks ▸ h
  have pos : c.e.b.toNat ≠ 0 := fun h => nz (UInt16.toNat_inj.mp h)
  obtain ⟨start,ds,hds,avoid⟩ := start_ok starts h pos
  rw [ite_eq_left rfl] at start
  refine ⟨h,k,start,?_,⟨_,slot⟩,jump,?_⟩
  · rw [block c f h k]
    simp [Lift.moveBlock,pos,Lift.head,nz]
  cases eq : f.getArgs c.e.off c.e.cnt with
  | none => rw [eq] at args; contradiction
  | some xs =>
    simp [eq] at args
    simp only [Lift.watch,List.mem_cons,forall_eq_or_imp] at avoid
    refine ⟨xs,ds,rfl,hds,?_,?_⟩
    · exact same_value (fun x hx => bind_read _ _ _ x (avoid.2 x hx)) (fun _ => rfl) (fun _ => rfl)
    · intro z hz
      refine ⟨commute _ _ _ _ _ avoid.1 args,by simp [Dce.size_bind,size],pc_ne _,?_⟩
      intro _
      let u := bindParams r ds (xs.map (rdReg r))
      have bound : c.d.toNat < u.size := by simp [u,Dce.size_bind,size,hd]
      have h' : c.v.eval (wrReg u c.d z) a = c.v.eval r a := by
        apply same_value _ (fun _ => rfl) (fun _ => rfl)
        intro x hx
        rw [← rd_other _ _ _ _ (show x ≠ c.d by rintro rfl; contradiction)]
        exact bind_read _ _ _ _ (avoid.2 x hx)
      rw [Lift.ready,h',hz,rd_set bound]

theorem kept {s : SinterSlot} (starts : Starts c f) (next : c.head.toNat+1 = (c.head+1).toNat)
    (slot : f.getSlot? c.head.toNat = some c.src) (sz : r.size = f.numRegs.toNat)
    (after : c.head.toNat < p.toNat) (ready : c.ready r a)
    (ok : ((targets s).all (fun e => e.b != 0) && avoids (dsts s) c.watch &&
      (!isCall s || match c.v with | .len _ | .word .. => false | _ => true) &&
    (!needsMemory c.v || readOnly s)) = true)
    (inc : (p+1).toNat = p.toNat+1) :
    post f (c.apply f) (c.holds f) p r a s := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨es,ds⟩,call⟩,ro⟩ := ok
  have ne : p+1 ≠ c.head := by intro h; rw [h] at inc; omega
  apply ordinary
  · intro e hp
    exact later_edge starts next slot ready sz e (bne_iff_ne.mp (List.all_eq_true.mp es e (picked_mem hp)))
  · intro _ u b change
    exact ⟨change.1.symm.trans sz,ne,fun _ =>
      stable ready (fun x hx => change.2.1 x (avoids_ok ds x hx)) change.2.2.1 (fun h =>
        change.2.2.2 (by simpa [h] using ro))⟩
  · intro is d z b wd
    have same : ∀ x ∈ c.watch, rdReg r x = rdReg (wrReg r d z) x := by
      intro x hx
      exact rd_other _ _ _ _ (by rintro rfl; exact avoids_ok ds _ hx wd)
    refine ⟨by simp [sz],ne,fun _ => ?_⟩
    have cur := stable ready same (b := a) (fun _ => rfl) (fun _ => rfl)
    unfold Lift.ready at cur ⊢
    cases he : c.v <;> rw [he] at cur <;> first | exact cur | simp [he,is] at call

theorem advance {s : SinterSlot} (h : f.getSlot? p.toNat = some s) :
    (p+1).toNat = p.toNat + 1 := by
  unfold SinterFunc.getSlot? at h
  split at h <;> try contradiction
  next g =>
    have ht : f.numOps.toNat < 2^32 := f.numOps.toNat_lt
    rw [UInt32.toNat_add,show (1 : UInt32).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]

theorem sound (h : c.enabled f = true) : correct f (c.apply f) := by
  simp only [Lift.enabled,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,any_slot,
    decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nz,bound⟩,hp,next⟩,start,_⟩,_⟩,br⟩,slot⟩,avoid,hd⟩,args⟩,bs⟩,ops⟩ := h
  have starts : Starts c f := fun i hi => List.all_eq_true.mp bs i (List.mem_range.mpr hi)
  have ne : c.pc ≠ c.head := Ne.symm (pc_ne _)
  refine ⟨c.holds f,⟨info c f,?_,?_⟩⟩
  · intro he r a sz
    rw [getElem!_pos f.blocks 0 he] at start
    exact ⟨sz,fun e => by rw [e] at start; omega,fun h => by omega⟩
  intro p r a inv
  obtain ⟨sz,no,ready⟩ := inv
  rw [get_rot br slot ne,ite_eq_right no]
  by_cases eq : p = c.pc
  · subst p
    rw [ite_eq_left rfl,br]
    exact Rule.rotate (motion_init starts bound nz args sz (by simpa using avoid) hd slot
      (by rw [get_rot br slot ne,ite_eq_left rfl]))
  rw [ite_eq_right eq]
  cases hs : f.getSlot? p.toNat with
  | none => exact .bad
  | some s =>
    have ok := atOp ops hs
    have inc := advance hs
    apply Rule.keep
    by_cases early : p.toNat < c.pc.toNat
    · simp only [Lift.after,early,↓reduceIte,List.isEmpty_iff] at ok
      have plain (u : Words) (b : Mem) (size : u.size = r.size) : c.holds f (p+1) u b :=
        ⟨size.trans sz,fun e => eq (pc_inc.mp e),fun _ => by omega⟩
      apply ordinary
      · intro e h
        have := picked_mem h
        simp [ok] at this
      · exact fun _ _ _ h => plain _ _ h.1.symm
      · exact fun _ _ _ _ _ => plain _ _ (Dce.size_wr ..)
    · have lt : c.head.toNat < p.toNat := by
        have np := mt UInt32.toNat_inj.mp eq
        have nq := mt UInt32.toNat_inj.mp no
        omega
      simp only [Lift.after,early,lt,↓reduceIte] at ok
      exact kept starts next slot sz lt (ready lt) ok inc

theorem scalar_apply (h : c.enabled f = true) (low : scalar f = true) : scalar (c.apply f) = true := by
  simp only [Lift.enabled,Bool.and_eq_true,any_slot] at h
  obtain ⟨⟨⟨⟨⟨⟨_,br⟩,slot⟩,_⟩,_⟩,_⟩,_⟩ := h
  unfold scalar at low ⊢
  rw [allOps_eq_slow] at low ⊢
  unfold allOpsSlow at low ⊢
  change (List.range f.numOps.toNat).all _ = true
  rw [List.all_eq_true]
  intro i hi
  have id : i.toUInt32.toNat = i :=
    Nat.mod_eq_of_lt (Nat.lt_trans (List.mem_range.mp hi) f.numOps.toNat_lt)
  have get := get_rot br slot (Ne.symm (pc_ne _)) i.toUInt32
  rw [id] at get
  rw [get]
  by_cases he : i.toUInt32 = c.head <;> simp only [he,↓reduceIte]
  · rfl
  by_cases hp : i.toUInt32 = c.pc <;> simp only [hp,↓reduceIte]
  · cases c.v <;> rfl
  · exact List.all_eq_true.mp low i hi

-- Only an unconditional dedicated preheader can discharge the first-use
-- obligation of viewLen. In particular an exit which bypasses the header
-- must not turn a missing arena into a trap.
def pick (f : SinterFunc) (h : Nat) : Option Lift := do
  let pre ← f.blocks[0]?
  let header ← f.blocks[h]?
  if pre.endOp != header.startOp || pre.endOp.toNat - pre.startOp.toNat >= 2048 then none else
  let pc := pre.endOp - 1
  let .br b o n tok ← f.slotReader pc.toNat | none
  if b.toNat != h then none else
  let (d,v) ← read (← f.slotReader header.startOp.toNat)
  let ops ← AeGraph.splitBlockSlices f
  let env ← blockLocalNonTokDefsSlice f pre (← ops[0]?)
  if ! (inputs v).all env.contains || env.contains d then none else
    return ⟨pc,⟨b,o,n⟩,tok,d,v,header.tokParam⟩

end Motion

/-- Semantic sequencing is erased. No trace or replay of the output is built. -/
inductive Sequence : SinterFunc → SinterFunc → Prop
  | refl (f : SinterFunc) : Sequence f f
  | cons {x y z : SinterFunc} (h : correct x y) (sc : scalar x = true → scalar y = true)
      (t : Sequence y z) : Sequence x z

end Sinter.Opt.LoopOpt
