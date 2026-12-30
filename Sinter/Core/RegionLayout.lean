/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionLift

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sinter.Core
open Sinter.Ir

/-- Unique normal exit of a tail, if statically known. -/
def port : SRegion → Option UInt16
  | .step (.edge e) => some e.target
  | .seq _ b => port b
  | .branch _ a b _ => if port a == port b then port a else none
  | _ => none

theorem port_ok {r : SRegion} {i : UInt16} {m : SinterModule} {ρ : Cache}
    {n k : Nat} {s t : ExecState} (h : port r = some i)
    (run : evalRegion m ρ r n s = some (k,.next t)) : t.blkId = i := by
  induction r using port.induct generalizing n s with
  | case1 e =>
    simp only [port,Option.some.injEq] at h
    cases n <;> simp only [evalRegion,atomRun] at run <;> cases run
    exact h
  | case2 a b ih =>
    simp only [evalRegion,thenRun] at run
    split at run
    · exact ih h run
    · exact False.elim (by apply_assumption; exact run)
  | case3 c a b os _ ia ib =>
    rw [port] at h
    split at h <;> try contradiction
    rename_i eq
    simp only [evalRegion] at run
    split at run
    · exact ia h run
    · exact ib ((beq_iff_eq.mp eq).symm.trans h) run
  | case4 _ _ _ _ he => simp [port,he] at h
  | case5 => rw [port] at h <;> first | contradiction | assumption

abbrev goTo (i : UInt16) (b : Run) : Run :=
  fun j t => if t.blkId == i then b j t else some (j,.next t)

theorem through {r : SRegion} {i : UInt16} (h : port r = some i)
    (m : SinterModule) (ρ : Cache) (n : Nat) (s : ExecState) (j : UInt16) (b : Run) :
    thenRun (evalRegion m ρ r n s) (goTo j b) =
      if i == j then thenRun (evalRegion m ρ r n s) b else evalRegion m ρ r n s := by
  cases e : evalRegion m ρ r n s with
  | none => simp [thenRun]
  | some p =>
    rcases p with ⟨k, o⟩
    cases o with
    | next t => simp [thenRun,goTo,port_ok h e]
    | _ => simp [thenRun]

/-- Sink a continuation into the unique arm that needs it. A shared
continuation stays outside the branch. This never duplicates a subtree. -/
def connect (i : UInt16) (b : SRegion) : SRegion → SRegion
  | .seq x y => .seq x (connect i b y)
  | .branch c x y os =>
    match port x, port y with
    | some u, some v =>
      if u == i && v == i then .seq (.branch c x y os) b
      else if u == i then .branch c (.seq x b) y os
      else if v == i then .branch c x (.seq y b) os
      else .branch c x y os
    | some u, none => if u == i then .join i (.branch c x y os) b
      else .branch c x (connect i b y) os
    | none, some v => if v == i then .join i (.branch c x y os) b
      else .branch c (connect i b x) y os
    | _,_ => .join i (.branch c x y os) b
  | a => match port a with
    | some u => if u == i then .seq a b else a
    | none => .join i a b

theorem connect_eq (m : SinterModule) (ρ : Cache) (i : UInt16) (b a : SRegion) :
    evalRegion m ρ (connect i b a) = evalRegion m ρ (.join i a b) := by
  induction a using connect.induct i <;> funext n s
  case case1 x y ih =>
    simp only [connect,evalRegion,ih]
    cases e : evalRegion m ρ x n s with
    | none => rfl
    | some p => rcases p with ⟨_,o⟩; cases o <;> rfl
  case case10 c x y os n1 n2 n3 =>
    cases hx : port x <;> cases hy : port y <;>
      first | simp only [connect,hx,hy] | contradiction
    all_goals first | exact (n1 _ _ hx hy).elim | exact (n2 _ hx hy).elim | exact (n3 _ hx hy).elim
  case case11 a na nb u hu he =>
    rw [connect.eq_3 i b a na nb,hu]
    simp only [he,↓reduceIte,evalRegion]
    simpa only [he,Bool.false_eq_true,↓reduceIte] using (through hu m ρ n s i (evalRegion m ρ b)).symm
  case case12 a na nb u hu he =>
    rw [connect.eq_3 i b a na nb,hu]
    simp only [he,Bool.false_eq_true,↓reduceIte,evalRegion]
    simpa only [he,Bool.false_eq_true,↓reduceIte] using (through hu m ρ n s i (evalRegion m ρ b)).symm
  case case13 a na nb hu => rw [connect.eq_3 i b a na nb,hu]
  case case2 c x y os u v hy hx h =>
    obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp h
    simp only [connect,hx,hy,h,↓reduceIte,evalRegion]
    split
    · simpa only [a,Bool.false_eq_true,↓reduceIte] using (through hx m ρ n s i (evalRegion m ρ b)).symm
    · simpa only [d,Bool.false_eq_true,↓reduceIte] using (through hy m ρ n s i (evalRegion m ρ b)).symm
  case case3 c x y os u v hy hx h hu =>
    have hv : ¬(v == i) = true := fun hv => h (Bool.and_eq_true_iff.mpr ⟨hu,hv⟩)
    simp only [connect,hx,hy,h,hu,hv,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte,evalRegion]
    split
    · simpa only [hu,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte] using (through hx m ρ n s i (evalRegion m ρ b)).symm
    · simpa only [hv,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte] using (through hy m ρ n s i (evalRegion m ρ b)).symm
  case case4 c x y os u v hy hx h hu hv | case5 c x y os u v hy hx h hu hv =>
    simp only [connect,hx,hy,h,hu,hv,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte,evalRegion]
    split
    · simpa only [hu,Bool.false_eq_true,↓reduceIte] using (through hx m ρ n s i (evalRegion m ρ b)).symm
    · simpa only [hv,Bool.false_eq_true,↓reduceIte] using (through hy m ρ n s i (evalRegion m ρ b)).symm
  case case7 c x y os u hy hx hu ih =>
    simp only [connect,hx,hy,hu,Bool.false_eq_true,↓reduceIte,ih,evalRegion]
    split
    · simpa only [hu,Bool.false_eq_true,↓reduceIte] using (through hx m ρ n s i (evalRegion m ρ b)).symm
    · rfl
  case case9 c x y os v hy hx hv ih =>
    simp only [connect,hx,hy,hv,Bool.false_eq_true,↓reduceIte,ih,evalRegion]
    split
    · rfl
    · simpa only [hv,Bool.false_eq_true,↓reduceIte] using (through hy m ρ n s i (evalRegion m ρ b)).symm
  all_goals simp_all only [connect,↓reduceIte]

/-- Reverse postorder places forward predecessors before their target.
The order and predecessor hints affect sharing, never the simulation. -/
private def successors (f : SinterFunc) (xs : List SinterSlot) : List Nat :=
  match xs.getLast? with
  | some (.br d ..) => [d.toNat]
  | some (.brCond _ y _ _ z ..) => [y.toNat,z.toNat]
  | some (.brTable _ off n d _) => f.tableEdges off n d
  | _ => []

private def order (f : SinterFunc) (blocks : Array (List SinterSlot)) :
    Nat → List (Nat × Bool) → Array Bool → List Nat → List Nat
  | 0, _, _, acc | _, [], _, acc => acc
  | k+1, (i,done)::todo, seen, acc =>
    if done then order f blocks k todo seen (i::acc)
    else if seen[i]?.getD true then order f blocks k todo seen acc
    else
      let more := (successors f blocks[i]!).map (·,false)
      order f blocks k (more ++ (i,true)::todo) (seen.set! i true) acc

structure Piece (f : SinterFunc) where
  root : UInt16
  firstPred : Nat
  region : SRegion
  sound : Starts f root region

private def absorb {f : SinterFunc} (rank : Nat) (p : Piece f) :
    List (Piece f) → Piece f × List (Piece f)
  | [] => (p,[])
  | q::qs =>
    if q.firstPred < rank then (p,q::qs)
    else
      let r := connect q.root q.region p.region
      have ok : Starts f p.root r := by
        intro m s h e id n ρ
        unfold r
        rw [connect_eq]
        exact (Starts.join p.sound q.sound) h e id n ρ
      absorb rank {p with region := r, sound := ok} qs

private def addPiece (f : SinterFunc) (preds : Array (List Nat)) (ranks : Array Nat)
    (id : Nat) (stack : List (Piece f)) : List (Piece f) :=
  let b := id.toUInt16
  let rank := ranks[id]!
  let parents := preds[id]!.map fun i => ranks[i]!
  let first := parents.foldl min rank
  let (p,rest) := absorb rank ⟨b,first,block f b,block_ok f b⟩ stack
  if parents.any (· ≥ rank) then
    let params := ((f.blocks[id]?).bind fun x =>
      f.getArgs x.paramsOff x.paramsCnt).getD []
    -- Incoming parallel copies already initialize these names.
    let ps := params.toArray
    ⟨p.root,p.firstPred,.loop p.root ps ps p.region #[],Starts.loop p.sound ps ps #[]⟩ :: rest
  else p :: rest

/-- Limit the size of a single materialized tree. The Wasm backend
handles cross-entry SCCs and oversize functions with the CFG dispatcher. -/
def layout (f : SinterFunc) (blocks : Array (List SinterSlot)) : SRegion :=
  if blocks.size != f.blocks.size || blocks.size > 4096 then .cfg else
  let ids := order f blocks (3*blocks.size + f.argsSlab.size + 1) [(0,false)]
    (Array.replicate blocks.size false) []
  let ranks := ids.zipIdx.foldl (fun a (i,k) => a.set! i k) (Array.replicate blocks.size 0)
  let preds := blockPredsFromSlices f blocks.size blocks
  match ids.foldr (addPiece f preds ranks) [] with
  | [p] => if p.root == 0 then p.region else .cfg
  | _ => .cfg

theorem layout_ok (f : SinterFunc) (blocks : Array (List SinterSlot)) :
    Starts f 0 (layout f blocks) := by
  unfold layout
  intro m s h e id n ρ
  split <;> try exact cfg_ok ..
  dsimp only
  split <;> try exact cfg_ok ..
  rename_i p _
  split <;> try exact cfg_ok ..
  rename_i z
  exact p.sound h e (id.trans (beq_iff_eq.mp z).symm) n ρ

def liftFunc (f : SinterFunc) : SRegion := (f.blockSlices.map (layout f)).getD .cfg

theorem lift_ok (f : SinterFunc) : Starts f 0 (liftFunc f) := by
  unfold liftFunc
  cases f.blockSlices with
  | none => intros m s h e id n ρ; exact cfg_ok ..
  | some bs => exact layout_ok f bs

end Sinter.Core
