-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Inline

/-! Representation changes preserve the logical value at every let.
    A worker may only be entered at the index assigned to its own source.
    This simulation also covers calls through PAPs supplied as arguments. -/
set_option autoImplicit false
namespace Sinter.Perceus.SlotRewrite
open TailModMonoid

structure Rule where
  labels : Nat → List (Nat × Nat) := fun _ => []
  mode : Nat → BorrowMode → BorrowMode := fun _ m => m
  worker : Option ResultShape := none
  consume : Nat → Nat → AnfExp → Bool := fun _ _ _ => false
  next : Nat := 0

structure Plan where
  workers : List Nat := []
  rule : Nat → Bool → Rule

def redirect (p : Plan) (base f : Nat) :=
  if f ∈ p.workers then base + p.workers.idxOf f else f

def returns (x : Nat) : AnfExp → Bool
  | .ret (.var y) => x == y
  | _ => false

def editRhs (p : Plan) (base : Nat) (r : Rule) (x : Nat) (b : AnfExp) : AnfRhs → AnfRhs
  | .mkPap f a xs =>
    let ts := r.labels x
    let tag := (ts.idxOf (f,xs.length)).toUInt16
    -- Validate the actual encoded label, including narrowing to UInt16.
    if ts[tag.toNat]? = some (f,xs.length) then .papData tag ts a xs else .mkPap f a xs
  | .applyN (.var y) xs =>
    if (r.labels y).isEmpty then .applyN (.var y) xs else .dispatch (r.labels y) (.var y) xs
  | .ctorBox t xs =>
    if r.worker.isSome && returns x b then .returnFields t xs else .ctorBox t xs
  | .directCall f xs =>
    if (r.worker.isSome && returns x b) || r.consume x f b then
      .directCall (redirect p base f) xs
    else .directCall f xs
  | a => a

mutual
def edit (p : Plan) (base : Nat) (r : Rule) : AnfExp → AnfExp
  | .letVal x rhs b rep => .letVal x (editRhs p base r x b rhs) (edit p base r b) rep
  | .ifScalar c l h => .ifScalar c (edit p base r l) (edit p base r h)
  | .jp j ps a b => .jp j ps (edit p base r a) (edit p base r b)
  | .cases x as d => .cases x (arms p base r as) (match d with
    | none => none | some b => some (edit p base r b))
  | .tailCall f xs => .tailCall (if r.worker.isSome then redirect p base f else f) xs
  | .dup x b => .dup x (edit p base r b)
  | .drop x b => .drop x (edit p base r b)
  | .reset t x n ps b => .reset t x n ps (edit p base r b)
  | .dropReuse x b => .dropReuse x (edit p base r b)
  | .ret a => .ret a
  | .jmp j xs => .jmp j xs
def arms (p : Plan) (base : Nat) (r : Rule) : List AnfAlt → List AnfAlt
  | [] => []
  | .mk t sc vs b :: as => .mk t sc vs (edit p base r b) :: arms p base r as
end

def decl (p : Plan) (base f : Nat) (copy : Bool) (d : AnfFunDecl) : AnfFunDecl :=
  let r := p.rule f copy
  {d with name := if copy then d.name ++ "$cpr" else d.name
          origin := if copy then d.origin.map (·.child "cpr" 0) else d.origin
          params := d.params.map fun (x,m) => (x,r.mode x m)
          nextFreshId := max d.nextFreshId r.next
          body := edit p base r d.body
          signature := match r.worker with
            | none => d.signature
            | some s => {d.signature with returns := some s, result := s.primary}}

def table (p : Plan) (ds : Table) : Table :=
  let base := ds.length
  ds.zipIdx.map (fun (d,i) => decl p base i false d) ++
    p.workers.map fun i => decl p base i true ds[i]!

def run (p : Plan) (m : AnfModule) : AnfModule := {m with funcs := table p m.funcs}

variable {p : Plan} {ds : Table} {n : Nat}
private abbrev Step (a b : Option PureVal) := ∀ v, a = some v → b = some v
private def Exps (p : Plan) (ds : Table) (n : Nat) :=
  ∀ r ρ js e, Step (evalPureExp n ds ρ js e)
    (evalPureExp n (table p ds) ρ
      (js.map fun j => {j with jpBody := edit p ds.length r j.jpBody}) (edit p ds.length r e))

private def Calls (p : Plan) (ds : Table) (n : Nat) :=
  ∀ f g, (g = f ∨ g = redirect p ds.length f) → ∀ vs,
    Step (invoke ds n f vs) (invoke (table p ds) n g vs)

private theorem calls (ih : Exps p ds n) : Calls p ds n := by
  intro f g link vs v hv
  unfold invoke evalPureModule at *
  cases hd : ds[f]? with
  | none => simp [hd] at hv
  | some d =>
    have hf : f < ds.length := (List.getElem?_eq_some_iff.mp hd).choose
    have lookup : ∃ copy, (table p ds)[g]? = some (decl p ds.length f copy d) := by
      have orig : (table p ds)[f]? = some (decl p ds.length f false d) := by
        rw [table,List.getElem?_append_left (by simpa using hf)]
        simp [List.getElem?_zipIdx,hd]
      rcases link with rfl|rfl
      · exact ⟨_,orig⟩
      unfold redirect
      split
      · next mem =>
        refine ⟨true,?_⟩
        have lt := List.idxOf_lt_length_iff.mpr mem
        have atIdx : p.workers[p.workers.idxOf f]? = some f := by
          rw [List.getElem?_eq_getElem lt,List.getElem_idxOf]
        rw [table,List.getElem?_append_right (by simp)]
        simp [atIdx,getElem!_pos, hf,(List.getElem?_eq_some_iff.mp hd).choose_spec]
      · exact ⟨_,orig⟩
    obtain ⟨copy,hg⟩ := lookup
    simp only [hd] at hv
    split at hv <;> try contradiction
    next len =>
      simp only [hg,decl,List.length_map,len,ite_true,List.map_map]
      exact ih (p.rule f copy) _ [] _ v hv

private def Apps (p : Plan) (ds : Table) (n : Nat) :=
  ∀ w vs, Step (evalPureApply n ds w vs) (evalPureApply n (table p ds) w vs)

private theorem apps (ih : Apps p ds n) (hc : Calls p ds n) : Apps p ds (n+1) := by
  intro w vs
  cases w <;> try exact fun _ h => h
  rename_i f ar cs
  by_cases h : (cs ++ vs).length < ar
  · simp only [evalPureApply,h,ite_true]; exact fun _ h => h
  have step (ts : Table) :
      evalPureApply (n+1) ts (.pap f ar cs) vs =
        (invoke ts n f ((cs ++ vs).take ar)).bind fun w =>
          if ((cs ++ vs).drop ar).isEmpty then some w
          else evalPureApply n ts w ((cs ++ vs).drop ar) := by
    simp only [evalPureApply,h,ite_false,invoke,evalPureModule,List.length_take,
      Nat.min_eq_left (Nat.le_of_not_lt h)]
    cases ts[f]? with
    | none => rfl
    | some d =>
      by_cases he : d.params.length = ar
      · simp only [he,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,ite_true,ite_false]
        cases evalPureExp n ts _ [] d.body <;> rfl
      · simp [he]
  rw [step,step]
  intro v hv
  obtain ⟨x,hx,hv⟩ := Option.bind_eq_some_iff.mp hv
  refine Option.bind_eq_some_iff.mpr ⟨x,hc f f (.inl rfl) _ x hx,?_⟩
  by_cases ht : ((cs ++ vs).drop ar).isEmpty <;> simp only [ht, ↓reduceIte] at hv ⊢ <;> first | exact hv | exact ih _ _ v hv

private def Rights (p : Plan) (ds : Table) (n : Nat) :=
  ∀ r ρ x b rhs, Step (evalPureRhs n ds ρ rhs)
    (evalPureRhs n (table p ds) ρ (editRhs p ds.length r x b rhs))

private theorem rights (ha : Apps p ds n) (hc : Calls p ds n) : Rights p ds (n+1) := by
  intro r ρ x b rhs
  have direct' (f g : Nat) (xs : List AnfAtom) (h : g = f ∨ g = redirect p ds.length f) :
      Step (evalPureRhs (n+1) ds ρ (.directCall f xs))
        (evalPureRhs (n+1) (table p ds) ρ (.directCall g xs)) := by
    rw [direct,direct]
    cases evalPureAtoms ρ xs with
    | none => exact fun _ h => h
    | some vs => exact hc _ _ h vs
  cases rhs <;> try exact fun _ h => h
  case directCall =>
    rw [editRhs]; split
    · exact direct' _ _ _ (.inr rfl)
    · exact direct' _ _ _ (.inl rfl)
  case mkPap f ar xs =>
    simp only [editRhs]
    split
    · rename_i hit
      simp only [evalPureRhs,hit,beq_self_eq_true,↓reduceIte]
      exact fun _ h => h
    · exact fun _ h => h
  case ctorBox => rw [editRhs]; split <;> exact fun _ h => h
  case applyN a xs =>
    cases a
    · rw [editRhs]; split <;> rw [evalPureRhs,evalPureRhs] <;> split <;>
        first | exact ha _ _ | exact fun _ h => h
    · simp only [editRhs,evalPureRhs.eq_def (_+1)]; split <;> first | exact ha _ _ | exact fun _ h => h
  case dispatch =>
    simp only [editRhs,evalPureRhs.eq_def (_+1)]
    split <;> first | exact ha _ _ | exact fun _ h => h

private theorem findArm (r : Rule) (v : PureVal) (as : List AnfAlt) :
    findMatchingPureAlt v (arms p n r as) =
      (findMatchingPureAlt v as).map fun (ps,vs,b) => (ps,vs,edit p n r b) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | mk t sc ps b =>
      cases sc <;> cases v <;> simp only [arms,findMatchingPureAlt,ih] <;> try rfl
      all_goals split <;> rfl

private theorem findJp (r : Rule) (js : List PureJp) (j : Nat) :
    (js.map fun q => {q with jpBody := edit p n r q.jpBody}).find? (·.jpId == j) =
      (js.find? (·.jpId == j)).map fun q => {q with jpBody := edit p n r q.jpBody} := by
  induction js with
  | nil => rfl
  | cons q js ih =>
    simp only [List.map_cons,List.find?]
    split <;> simp [ih]

set_option maxHeartbeats 1200000 in
private theorem exps (ih : Exps p ds n) (hr : Rights p ds n) (hc : Calls p ds n) :
    Exps p ds (n+1) := by
  intro r ρ js e
  cases e
  case letVal x rhs b rep =>
    rw [edit,Inline.letEq,Inline.letEq]
    intro v hv
    obtain ⟨a,ha,hv⟩ := Option.bind_eq_some_iff.mp hv
    exact Option.bind_eq_some_iff.mpr ⟨a,hr _ _ _ _ _ _ ha,ih _ _ _ _ _ hv⟩
  case tailCall f xs =>
    rw [edit,tail,tail,direct,direct]
    cases evalPureAtoms ρ xs with
    | none => exact fun _ h => h
    | some vs =>
      apply hc _ _ _ vs
      split <;> simp
  case jp =>
    rw [edit,evalPureExp,evalPureExp]
    exact ih r ρ (_ :: js) _
  case jmp j xs =>
    rw [edit,evalPureExp,evalPureExp,findJp]
    cases js.find? (·.jpId == j) <;> cases evalPureAtoms ρ xs <;> simp only [Option.map] <;>
      first | exact fun _ h => h | split <;> first | exact ih _ _ _ _ | exact fun _ h => h
  case cases x as d =>
    rw [edit.eq_def]
    simp only [evalPureExp.eq_def (n+1)]
    cases ρ.lookup? x with
    | none => exact fun _ h => h
    | some v =>
      simp only [findArm]
      cases findMatchingPureAlt v as with
      | some a => rcases a with ⟨ps,vs,b⟩; exact ih _ _ _ _
      | none => cases d <;> first | exact ih _ _ _ _ | exact fun _ h => h
  case ifScalar =>
    rw [edit,evalPureExp,evalPureExp]
    split <;> first | exact fun _ h => h | split <;> exact ih _ _ _ _
  case reset =>
    rw [edit,evalPureExp,evalPureExp]
    split <;> first | exact fun _ h => h | split <;> first | exact ih _ _ _ _ | exact fun _ h => h
  all_goals rw [edit,evalPureExp,evalPureExp]; first | exact ih _ _ _ _ | exact fun _ h => h

theorem sound (p : Plan) (m : AnfModule) (n : Nat) (args : List PureVal) (v : PureVal)
    (ok : evalPureModule n m args = some v) : evalPureModule n (run p m) args = some v := by
  have sim (i : Nat) : Exps p m.funcs i ∧ Rights p m.funcs i ∧ Apps p m.funcs i := by
    induction i with
    | zero => exact ⟨fun _ _ _ _ _ h => h,fun _ _ _ _ _ _ h => h,fun _ _ _ h => h⟩
    | succ i ih =>
      have h := calls ih.1
      exact ⟨exps ih.1 ih.2.1 h,rights ih.2.2 h,apps ih.2.2 h⟩
  exact calls (sim n).1 m.entryFunc _ (.inl rfl) args v ok

end Sinter.Perceus.SlotRewrite
