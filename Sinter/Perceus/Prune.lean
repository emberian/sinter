-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Inline
import Sinter.Perceus.PrivateSlots
import Sinter.Frontend.UnitLower

/-! Reachability is proposed by the inliner's DFS. The certificate below
checks every root and every outgoing reference against the inverse map.
PAP targets are observable as ordinary data in the pure interpreter. -/
set_option autoImplicit false
namespace Sinter.Perceus
namespace Prune
open CallArity

structure Plan where
  ids : Array Nat
  slots : Array Nat

def Plan.slot (p : Plan) (i : Nat) := p.slots[i]?.getD p.ids.size
def Plan.has (p : Plan) (i : Nat) := p.ids[p.slot i]? == some i

open Relocate

def valid (p : Plan) : AnfRhs → Bool
  | .directCall f _ => p.has f
  | .mkPap f .. => p.has f && p.slot f == f
  | .applyN .. | .dispatch .. | .papData .. => false
  | _ => true

mutual
def closed (p : Plan) : AnfExp → Bool
  | .letVal _ r b _ => valid p r && closed p b
  | .ifScalar _ l h | .jp _ _ l h => closed p l && closed p h
  | .cases _ as d => closedArms p as && (match d with
    | none => true | some b => closed p b)
  | .tailCall f _ => p.has f
  | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => closed p b
  | _ => true
def closedArms (p : Plan) : List AnfAlt → Bool
  | [] => true
  | .mk _ _ _ b :: as => closed p b && closedArms p as
end

def table (p : Plan) (ds : Table) : Table :=
  let a := ds.toArray
  p.ids.toList.map fun i =>
    let d := a[i]!
    {d with body := edit p.slot d.body}

def check (p : Plan) (ds : Table) :=
  let a := ds.toArray
  p.ids.toList.all fun i => a[i]?.any fun d => closed p d.body

variable {p : Plan} {ds : Table} {n : Nat}

private def Exps (p : Plan) (ds : Table) (n : Nat) :=
  ∀ ρ (js : Stack) e, (∀ q ∈ js, closed p q.jpBody = true) → closed p e = true →
    E ds ρ js e n = E (table p ds) ρ
      (js.map fun q => {q with jpBody := edit p.slot q.jpBody}) (edit p.slot e) n

private def Calls (p : Plan) (ds : Table) (n : Nat) :=
  ∀ i vs, p.has i = true → C ds i vs n = C (table p ds) (p.slot i) vs n

private theorem calls (ok : check p ds = true) (ih : Exps p ds n) : Calls p ds n := by
  intro i vs hi
  have get : p.ids.toList[p.slot i]? = some i := by
    simpa [Plan.has] using hi
  have h := List.all_eq_true.mp ok _ (List.mem_of_getElem? get)
  simp only [List.getElem?_toArray] at h
  cases hd : ds[i]? with
  | none => simp [hd] at h
  | some d =>
    have ix := (List.getElem?_eq_some_iff.mp hd).choose
    have atI : ds.toArray[i]! = d := by
      simp [getElem!_pos,ix,(List.getElem?_eq_some_iff.mp hd).choose_spec]
    simp only [C,evalPureModule,table,List.getElem?_map,get,Option.map_some,atI,hd]
    split
    · exact ih _ [] _ (by simp) (by simpa [hd] using h)
    · rfl

private theorem findArm (p : Plan) (v : PureVal) (as : List AnfAlt)
    (h : closedArms p as = true) :
    findMatchingPureAlt v (editArms p.slot as) =
      (findMatchingPureAlt v as).map (fun (ps,vs,b) => (ps,vs,edit p.slot b)) ∧
    ∀ a ∈ findMatchingPureAlt v as, closed p a.2.2 = true := by
  induction as with
  | nil => simp [editArms,findMatchingPureAlt]
  | cons a as ih =>
    cases a with
    | mk t sc ps b =>
      simp only [closedArms,Bool.and_eq_true] at h
      have rest := ih h.2
      cases sc <;> cases v <;> simp only [editArms,findMatchingPureAlt] <;> try exact rest
      all_goals split <;> first | exact rest | simp [h.1]

private def Rights (p : Plan) (ds : Table) (n : Nat) :=
  ∀ ρ r, valid p r = true → R ds ρ r n = R (table p ds) ρ (rhs p.slot r) n

private theorem rights (hc : Calls p ds n) : Rights p ds (n+1) := by
  intro ρ r h
  cases r <;> try rfl
  case directCall f xs =>
    rw [rhs,rDirect,rDirect,eTail,eTail,later,later]
    cases evalPureAtoms ρ xs <;> first | rfl | exact hc _ _ h
  case mkPap =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
    rw [rhs,h.2]; rfl
  all_goals contradiction

set_option maxHeartbeats 1200000 in
private theorem exps (ih : Exps p ds n) (hr : Rights p ds n) (hc : Calls p ds n) :
    Exps p ds (n+1) := by
  intro ρ js e stack h
  cases e <;> rw [closed.eq_def] at h <;> try simp only [Bool.and_eq_true] at h
  case letVal =>
    rw [edit,eLet,eLet,later,later,seqR,seqR,hr _ _ h.1]
    exact congrArg _ (funext fun _ => ih _ _ _ stack h.2)
  case tailCall f xs =>
    rw [edit,eTail,eTail,later,later]
    cases evalPureAtoms ρ xs <;> first | rfl | exact hc _ _ h
  case jp =>
    rw [edit,eJp,eJp,later,later]
    apply ih _ (_ :: js) _ _ h.2
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hm
    · exact h.1
    · exact stack _ hm
  case jmp j xs =>
    simp only [E,edit,evalPureExp.eq_def (n+1),findJp]
    cases hj : js.find? (·.jpId == j) <;> cases evalPureAtoms ρ xs <;> try rfl
    simp only [Option.map_some]
    split <;> first | rfl | exact ih _ _ _ stack (stack _ (List.mem_of_find?_eq_some hj))
  case cases x as d =>
    rw [edit.eq_def]
    simp only [E,evalPureExp.eq_def (n+1)]
    cases ρ.lookup? x with
    | none => rfl
    | some v =>
      obtain ⟨eq,cl⟩ := findArm p v as h.1
      simp only [eq]
      cases hit : findMatchingPureAlt v as with
      | some a => rcases a with ⟨ps,vs,b⟩; exact ih _ _ _ stack (cl _ hit)
      | none => cases d <;> first | rfl | exact ih _ _ _ stack h.2
  case ifScalar =>
    simp only [E,edit,evalPureExp.eq_def (n+1)]
    split <;> try rfl
    split <;> first | exact ih _ _ _ stack h.1 | exact ih _ _ _ stack h.2
  case reset =>
    simp only [E,edit,evalPureExp.eq_def (n+1)]
    split <;> try rfl
    split <;> first | rfl | exact ih _ _ _ stack h
  all_goals first | rfl | rw [edit]; exact ih _ _ _ stack h

theorem sound (ok : check p ds = true) (k : Nat) : Calls p ds k := by
  have sim : Exps p ds k ∧ Rights p ds k := by
    induction k with
    | zero => exact ⟨fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
    | succ k ih => exact ⟨exps ih.1 ih.2 (calls ok ih.1),rights (calls ok ih.1)⟩
  exact calls ok sim.1

/-- Stable order except where a closure can expose its function number. -/
def propose (ds : Table) (roots : List Nat) : Plan := Id.run do
  let a := ds.toArray
  let g := a.map (Inline.edges ·.body)
  let walk := roots.foldl (Inline.dfs g g.size) ⟨Array.replicate g.size false,[]⟩
  let live := (List.range g.size).filter fun i => walk.seen[i]!
  let pinned := live.foldl (init := Array.replicate g.size false) fun pins i =>
    (Inline.refs true a[i]!.body).foldl (fun ps f => if f < ps.size then ps.set! f true else ps) pins
  let mut ids := Array.replicate live.length g.size
  let mut slots := Array.replicate g.size live.length
  let free := ((List.range live.length).filter fun i => !pinned[i]!).toArray
  let mut next := 0
  for i in live do
    let j := if pinned[i]! then i else free[next]?.getD live.length
    if j < ids.size then ids := ids.set! j i
    slots := slots.set! i j
    if !pinned[i]! then next := next + 1
  return ⟨ids,slots⟩

abbrev Names := List (String × Nat)

structure Image (m : AnfModule) (names : Names) where
  funcs : Table
  index : Nat → Nat
  correct : ∀ i ∈ m.entryFunc :: names.map Prod.snd, ∀ args k,
    C m.funcs i args k = C funcs (index i) args k

/-- Dynamic applications require a stronger certificate. Read the map
backwards so that the flow analysis sees only the compact component.
Reject untrusted applies, including calls through a captured parameter. -/
private def back (p : Plan) (i : Nat) := p.ids[i]?.getD p.slots.size

private def restores (p : Plan) (ds os : Table) :=
  let a := os.toArray
  ds.zipIdx.all fun (d,i) =>
    a[back p i]?.any fun orig =>
      (Frontend.UnitLower.sameDecl orig {d with body := edit (back p) d.body}).isSome

private theorem linked {os : Table} (h : restores p ds os = true) :
    PrivateSlots.Linked (back p) ds os := by
  intro f d hd
  have mem : (d,f) ∈ ds.zipIdx :=
    List.mem_of_getElem? (i := f) (by simp [List.getElem?_zipIdx,hd])
  have hit := List.all_eq_true.mp h _ mem
  simp only [List.getElem?_toArray,Option.any_eq_true,Option.isSome_iff_exists] at hit
  obtain ⟨orig,ho,⟨eq⟩,_⟩ := hit
  rw [ho,eq]

private def privateImage (m : AnfModule) (names : Names) (p : Plan) : Option (Image m names) := do
  let ds := table p m.funcs
  let roots := m.entryFunc :: names.map Prod.snd
  let .isTrue ok := (inferInstance : Decidable (restores p ds m.funcs = true)) | none
  let valid := fun i => p.has i &&
    (PrivateSlots.infer (back p) ds (p.slot i) 32 (Array.replicate ds.length [])).isSome
  let .isTrue safe := (inferInstance : Decidable (roots.all valid = true)) | none
  return ⟨ds,p.slot,by
    intro i hi args k
    have good := List.all_eq_true.mp safe i hi
    simp only [valid,Plan.has,Bool.and_eq_true,beq_iff_eq,Option.isSome_iff_exists] at good
    obtain ⟨inv,⟨a,proof⟩,_⟩ := good
    have eq := PrivateSlots.transport (a := a) (root := p.slot i) (linked ok) proof args k
    have undo : back p (p.slot i) = i := by simp [back,inv]
    rw [undo] at eq
    exact eq.symm⟩

def build (m : AnfModule) (names : Names) : Image m names :=
  let roots := m.entryFunc :: names.map Prod.snd
  let p := propose m.funcs roots
  if h : p.ids.size < m.funcs.length ∧ roots.all p.has = true ∧ check p m.funcs = true then
    ⟨table p m.funcs,p.slot,fun i hi args k =>
      sound h.2.2 k i args (List.all_eq_true.mp h.2.1 _ hi)⟩
  else
    let original : Image m names := ⟨m.funcs,id,fun _ _ _ _ => rfl⟩
    if p.ids.size < m.funcs.length && p.ids.toList.all (· < m.funcs.length) then
      (privateImage m names p).getD original
    else original

end Prune

def pruneUnreachableAnf (m : AnfModule) (exports : Prune.Names) : AnfModule × Prune.Names :=
  let out := Prune.build m exports
  (⟨out.funcs,out.index m.entryFunc⟩,exports.map fun (name,i) => (name,out.index i))

theorem pruneUnreachableAnf_sound (m : AnfModule) (exports : Prune.Names) (args : List PureVal) (k : Nat) :
    evalPureModule k m args = evalPureModule k (pruneUnreachableAnf m exports).1 args :=
  (Prune.build m exports).correct _ (by simp) args k

theorem pruneUnreachableAnf_export (m : AnfModule) (xs : Prune.Names) (name : String) (i : Nat)
    (mem : (name,i) ∈ xs) : ∃ j, (name,j) ∈ (pruneUnreachableAnf m xs).2 ∧
      ∀ k args, evalPureModule k {m with entryFunc := i} args =
        evalPureModule k {(pruneUnreachableAnf m xs).1 with entryFunc := j} args :=
  ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,fun k args => (Prune.build m xs).correct i
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,rfl⟩)) args k⟩
end Sinter.Perceus
