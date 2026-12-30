/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionPass

/-! Schedules act on machine regions. The checker only accepts a schedule
with a proof for arbitrary modules, caches, states and fuel. A counted
kernel maps a chain of word operations over a bounded in-place slice. -/
set_option autoImplicit false
namespace Sinter.Foundry.ExoSchedule
open Sinter.Core Sinter.Core.Counted Sinter.Ir Sinter.Isa.FloatSimd

abbrev Schedule := SRegion → Option SRegion
def Sound (p : Schedule) := ∀ {s t}, p s = some t → ∀ m ρ, evalRegion m ρ t = evalRegion m ρ s

structure Morphism where
  run : Schedule
  sound : Sound run

instance : CoeFun Morphism (fun _ => Schedule) := ⟨Morphism.run⟩

def Morphism.thenDo (p q : Morphism) : Morphism where
  run := p.run >=> q.run
  sound := by
    intro s t h m ρ
    obtain ⟨u,hp,hq⟩ := Option.bind_eq_some_iff.mp h
    exact (q.sound hq m ρ).trans (p.sound hp m ρ)

theorem schedule_sound (p : Morphism) {s t} (h : p s = some t) (m : SinterModule) (ρ : Cache) :
    evalRegion m ρ t = evalRegion m ρ s := p.sound h m ρ

/-- Lift local schedules to arbitrary subregions via the existing proved traversal. -/
def Morphism.everywhere (p : Morphism) : RegionPass trivialAnalysis where
  rule _ := p.run
  sound := by
    intro f ρ s r t h _ m n
    exact congrFun (congrFun (p.sound h m ρ) n) s

private theorem pack (lo hi : UInt64) : packV128 lo hi = hi.toBitVec ++ lo.toBitVec := by
  unfold packV128
  rw [BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  rfl

private theorem unpack (lo hi : UInt64) : unpackV128 (packV128 lo hi) = (lo,hi) := by
  rw [pack]
  exact Prod.ext (congrArg UInt64.ofBitVec BitVec.extractLsb'_append_eq_right)
    (congrArg UInt64.ofBitVec BitVec.extractLsb'_append_eq_left)

/-- Reduce the actual SSA opcode evaluator, including the high bank. -/
theorem packed_op (op : Op) (x y k : UInt64) :
    evalFpSimdCode op.vector.code x y k k 0 0 0 = some (op.scalar x k,op.scalar y k) := by
  cases op
  · change some (unpackV128 (packV128 x y ^^^ packV128 k k)) = some (x ^^^ k,y ^^^ k)
    rw [← unpack (x ^^^ k) (y ^^^ k),pack,pack,pack,BitVec.xor_append]
    rfl
  · change some (unpackV128 (packV128 x y &&& packV128 k k)) = some (x &&& k,y &&& k)
    rw [← unpack (x &&& k) (y &&& k),pack,pack,pack,BitVec.and_append]
    rfl
  · change some (unpackV128 (packV128 x y ||| packV128 k k)) = some (x ||| k,y ||| k)
    rw [← unpack (x ||| k) (y ||| k),pack,pack,pack,BitVec.or_append]
    rfl

theorem lanes (op : Op) (ks : Slice) (x y : UInt64) :
    vector op ks x y = (scalar op ks x,scalar op ks y) := by
  unfold vector scalar
  simp only [← Array.foldl_toList]
  simp only [packed_op,Option.getD_some]
  induction ks.toList generalizing x y with
  | nil => rfl
  | cons k ks ih => simp only [List.foldl_cons,ih]

private theorem plus {α : Type} (f : α → α) (a b : Nat) (x : α) :
    times f b (times f a x) = times f (a+b) x := by
  induction a generalizing x with
  | zero => simp [times]
  | succ a ih => rw [Nat.succ_add,times,times,ih]

private theorem mul {α : Type} (f : α → α) (a b : Nat) (x : α) :
    times (times f a) b x = times f (a*b) x := by
  induction b generalizing x with
  | zero => simp [times]
  | succ b ih => rw [times,ih,plus,Nat.mul_succ,Nat.add_comm a]

def legal (l : Loop) : Prop := l.packed = true → l.width % 2 = 0

theorem tile_ok (l : Loop) (h : legal l) (src : ByteArray) (keys : Slice) :
    tile l src keys = times (one l.op src keys) l.width := by
  unfold tile
  split
  next hp =>
    have eq : pair l.op src keys = times (one l.op src keys) 2 := by
      funext s
      simp only [times,pair,one,lanes]
    funext s
    have := h hp
    rw [eq,mul,show 2 * (l.width / 2) = l.width by omega]
  · rfl

theorem map_ok (l : Loop) (h : legal l) (rs : Array UInt64) (v : ArenaView) :
    mapView l rs v = {v with bytes := (times (one l.op v.bytes (l.operands.map (rdReg rs)))
      (min (rdReg rs l.count).toNat (v.bytes.size / 8)) (0,v.bytes)).2} := by
  have he : Counted.main l v.bytes rs =
      times (one l.op v.bytes (l.operands.map (rdReg rs))) l.width := by
    unfold Counted.main
    split <;> simp only [tile_ok l h]
  simp only [mapView,he,mul,plus,Nat.div_add_mod]

private theorem schedule_loop (l : Loop) (w : Nat) (p b : Bool) (h : legal l)
    (ok : p = true → w % 2 = 0) (m : SinterModule) (ρ : Cache) :
    evalRegion m ρ (.counted {l with width := w, packed := p, hoisted := b}) =
      evalRegion m ρ (.counted l) := by
  let t := {l with width := w, packed := p, hoisted := b}
  have eq (rs : Array UInt64) : mapView t rs = mapView l rs := by
    funext v
    rw [map_ok t ok,map_ok l h]
  change evalRegion m ρ (.counted t) = _
  funext n s
  simp only [evalRegion,Counted.run,update,eq]
  rfl

def splitTileLoop (k : Nat) : Morphism where
  run
    | .counted l => if (k = 2 ∨ k = 4 ∨ k = 8) ∧ l.width = 1 ∧ l.packed = false then
        some (.counted {l with width := k}) else none
    | _ => none
  sound := by
    intro s t e m ρ
    cases s <;> simp only at e <;> try contradiction
    next l =>
      split at e <;> try contradiction
      next h =>
        cases e
        exact schedule_loop l k l.packed l.hoisted (by simp [legal,h.2.2]) (by simp [h.2.2]) m ρ

def packSimdV128 : Morphism where
  run
    | .counted l => if l.width > 0 ∧ l.width % 2 = 0 ∧ l.packed = false then
        some (.counted {l with packed := true}) else none
    | _ => none
  sound := by
    intro s t e m ρ
    cases s <;> simp only at e <;> try contradiction
    next l =>
      split at e <;> try contradiction
      next h =>
        cases e
        exact schedule_loop l l.width true l.hoisted (fun _ => h.2.1) (fun _ => h.2.1) m ρ

def hoistScratchSlice : Morphism where
  run
    | .counted l => if l.hoisted = false ∧ (l.packed = true → l.width % 2 = 0) then
        some (.counted {l with hoisted := true}) else none
    | _ => none
  sound := by
    intro s t e m ρ
    cases s <;> simp only at e <;> try contradiction
    next l =>
      split at e <;> try contradiction
      next h =>
        cases e
        exact schedule_loop l l.width l.packed true h.2 h.2 m ρ

private theorem different {α : Type} (xs : Array α) (f g : α → α) {a b : Nat} (ne : a ≠ b) :
    (xs.modify a f).modify b g = (xs.modify b g).modify a f := by
  apply Array.ext
  · simp
  intro i _ _
  by_cases ha : a = i
  · subst i; simp [Array.getElem_modify,Ne.symm ne]
  · simp [Array.getElem_modify,ha]

private theorem commute (a b : Loop) (ne : a.view.toNat ≠ b.view.toNat) (s : ExecState) :
    update b (update a s) = update a (update b s) := by
  unfold update
  congr 1
  exact different s.arenas _ _ ne

private theorem swap (a b : Loop) (hne : a.view.toNat ≠ b.view.toNat) (m : SinterModule) (ρ : Cache) :
    evalRegion m ρ (.seq (.counted b) (.counted a)) =
      evalRegion m ρ (.seq (.counted a) (.counted b)) := by
  funext n s
  have unchanged (u v : Loop) : cost u (update v s) = cost u s := rfl
  simp only [evalRegion,Counted.run]
  by_cases hb : cost b s ≤ n <;> by_cases ha : cost a s ≤ n <;>
    simp only [hb,ha,↓reduceIte,thenRun,Counted.run,unchanged,commute a b hne]
  all_goals repeat' first | rfl | omega | split
  all_goals rw [show n - cost b s - cost a s = n - cost a s - cost b s by omega]

def reorderIndependentLoops : Morphism where
  run
    | .seq (.counted a) (.counted b) => if a.view.toNat ≠ b.view.toNat then
        some (.seq (.counted b) (.counted a)) else none
    | _ => none
  sound := by
    intro s t e m ρ
    dsimp only at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    cases e
    exact swap _ _ (by assumption) m ρ

def simd := (splitTileLoop 2).thenDo packSimdV128
end Sinter.Foundry.ExoSchedule
