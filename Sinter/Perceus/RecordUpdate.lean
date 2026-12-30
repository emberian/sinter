/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.RcSound
import Sinter.Perceus.AnfRegion

/-!
Turn a sequence of projections into a single boxed match. The frontend
supplies the complete physical layout, including unprojected fields.
Inferring width from a later allocation could leak references or read past
the end of a constructor.
-/
namespace Sinter.Perceus.RecordUpdate

private abbrev Targets := List (Nat × List Bool)

private def variables (xs : List AnfAtom) : List AnfVar :=
  xs.filterMap fun | .var x => some x | _ => none

private def without (xs binders : List AnfVar) :=
  xs.filter fun x => !binders.contains x

mutual
/-- Propagate demand backwards through aliases and actual arguments.
    A loop may permute its parameters. Each strict iteration adds at
    least one demanded formal, so the arity bounds the fixed point. -/
private def follows (calls : Bool) : AnfExp → Targets → List AnfVar
  | .letVal v rhs b _ => fun js =>
    let uses := follows calls b js
    let rest := uses.filter (· != v)
    match rhs with
    | .arraySetCow a .. | .arrayPushCow a .. | .arraySwapCow a .. => a :: rest
    | .runtimeCall (.flat _ op) (.var a :: _) =>
      if op.consumes then a :: rest else rest
    | .runtimeCall (.bytes op) (.var a :: _) =>
      if op.consumes then a :: rest else rest
    | .directCall _ args => if calls then variables args ++ rest else rest
    | .atom (.var x) => if uses.contains v then x :: rest else rest
    | _ => rest
  | .tailCall _ args => fun _ => if calls then variables args else []
  | .ifScalar _ t f => fun js => follows calls t js ++ follows calls f js
  | .cases _ as d => fun js => followsArms calls as js ++ (match d with
    | some b => follows calls b js | none => [])
  | .jmp j args => fun js =>
    variables (((js.lookup j).getD []).zip args |>.filterMap fun (used,a) => if used then some a else none)
  | .jp j ps jb b => fun js => Id.run do
    let mut mask := ps.map fun _ => false
    let mut used := follows calls jb ((j,mask)::js)
    for _ in [:ps.length] do
      let next := ps.map used.contains
      if next == mask then break
      mask := next
      used := follows calls jb ((j,mask)::js)
    return without used ps ++ follows calls b ((j,mask)::js)
  | _ => fun _ => []

private def followsArms (calls : Bool) : List AnfAlt → Targets → List AnfVar
  | [] => fun _ => []
  | .mk _ _ ps b :: rest => fun js =>
    without (follows calls b js) ps ++ followsArms calls rest js
end

def mutates (dst : AnfVar) (e : AnfExp) : Bool := (follows false e []).contains dst

mutual
private def constructs : AnfExp → Bool
  | .letVal _ (.ctorBox ..) .. => true
  | .letVal _ _ b _ => constructs b
  | .jp _ _ t f | .ifScalar _ t f => constructs t || constructs f
  | .cases _ as d => constructsArms as || (match d with | some b => constructs b | none => false)
  | _ => false

private def constructsArms : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: rest => constructs b || constructsArms rest
end

/-- A call can consume a projected buffer while the parent is still
    needed for sibling reads. Only consider such calls when those reads
    exist. The whole-record escape check runs after redirection. -/
def candidate (obj dst : AnfVar) (e : AnfExp) : Bool :=
  constructs e || (follows (expMentionsVar obj e) e []).contains dst

private def fieldRhs (obj slot saved : Nat) : AnfRhs → AnfRhs
  | r@(.projField p i) => if p == obj && i == slot then .atom (.var saved) else r
  | r => r

/-- Replace repeated reads of the same immutable field by the dominating
    projection. Stop at a rebinding of either name or a control split. -/
private def reuseField (obj slot saved : Nat) : AnfExp → AnfExp
  | .letVal v rhs b rep =>
    .letVal v (fieldRhs obj slot saved rhs)
      (if v == obj || v == saved then b else reuseField obj slot saved b) rep
  | e => e

/-- Both branches open the record, but a later read of a sibling field
    can keep the entire parent shared across the update. Capture the
    previously read field instead, only if this removes the record from
    the continuation altogether. This runs before ownership inference. -/
def shareJoinField (obj slot saved : Nat) : AnfExp → AnfExp
  | .letVal v r b rep =>
    .letVal v r (if v == obj || v == saved then b else shareJoinField obj slot saved b) rep
  | e@(.jp j ps jb b@(.ifScalar _ (.cases p _ _) (.cases q _ _))) =>
    if p != obj || q != obj || ps.contains obj || ps.contains saved then e else
    let rest := reuseField obj slot saved jb
    if expMentionsVar obj rest then e else .jp j ps rest b
  | e => e

private theorem field_rhs (ds : List AnfFunDecl) (env : PureEnv) (obj slot saved : Nat)
    (rhs : AnfRhs) (fuel : Nat) (tag : UInt16) (xs : List PureVal)
    (ho : env.lookup? obj = some (.ctor tag xs)) (hv : env.lookup? saved = xs[slot]?) :
    evalPureRhs fuel ds env (fieldRhs obj slot saved rhs) = evalPureRhs fuel ds env rhs := by
  cases rhs <;> try rfl
  case projField p i =>
    rw [fieldRhs]
    split
    · next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl,rfl⟩ := h
      cases fuel <;> simp [evalPureRhs, evalPureAtom, ho, hv]
    · rfl

/-- Reusing a dominating projection preserves the entire continuation
    for arbitrary fields, fuel, callees and outer join environments.
    The same-name binder may read the old value on its right-hand side. -/
theorem reuseField_eval (ds : List AnfFunDecl) (js : List PureJp)
    (obj slot saved : Nat) (tag : UInt16) (xs : List PureVal)
    (fuel : Nat) (env : PureEnv) (e : AnfExp)
    (ho : env.lookup? obj = some (.ctor tag xs)) (hv : env.lookup? saved = xs[slot]?) :
    evalPureExp fuel ds env js (reuseField obj slot saved e) = evalPureExp fuel ds env js e := by
  induction fuel generalizing e env with
  | zero => rfl
  | succ n ih =>
    cases e <;> try rfl
    case letVal v rhs b rep =>
      simp only [reuseField, evalPureExp, field_rhs ds env obj slot saved rhs n tag xs ho hv]
      cases evalPureRhs n ds env rhs with
      | none => rfl
      | some a =>
        by_cases h : (v == obj || v == saved) = true
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
          apply ih
          · simpa [PureEnv.bind, PureEnv.lookup?, List.find?, h.1] using ho
          · simpa [PureEnv.bind, PureEnv.lookup?, List.find?, h.2] using hv

/-- #tooth. A dominating sibling can replace both reads in the join.
    A shadowing formal, a different field or a whole-record use must
    keep the old capture. -/
theorem tooth_shareJoinField :
    let arm := AnfExp.cases 0 [.mk 0 false [4,5] (.jmp 7 [.var 4])] none
    let join := fun ps b => AnfExp.jp 7 ps b (.ifScalar (.var 1) arm arm)
    let twice := fun rhs => AnfExp.letVal 6 rhs (.letVal 7 rhs (.ret (.var 7)))
    let read := twice (.projField 0 1)
    shareJoinField 0 1 1 (join [2] read) = join [2] (twice (.atom (.var 1))) ∧
    shareJoinField 0 1 1 (join [1] read) = join [1] read ∧
    shareJoinField 0 0 1 (join [2] read) = join [2] read ∧
    shareJoinField 0 1 1 (join [2] (.ret (.var 0))) = join [2] (.ret (.var 0)) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- CPS builds the inner update first. If it already opened this same
    record, move its match to the first update, keeping its globally fresh
    binders and physical layout. Only a single exhaustive arm qualifies. -/
def existing (obj : AnfVar) (tag : UInt16) (width : Nat) : AnfExp → Option (List AnfVar)
  | .letVal v _ b _ => if v == obj then none else existing obj tag width b
  | .cases p [.mk t false fs _] none =>
    if p == obj && t == tag && fs.length == width then some fs else none
  | _ => none

private def shadow (obj : AnfVar) (fields ps : List AnfVar) : Bool :=
  ps.contains obj || ps.any fields.contains

private def project (obj : AnfVar) (fields : List AnfVar) : AnfRhs → AnfRhs
  | r@(.projField p i) =>
    if p == obj then (fields[i]?.map fun f => AnfRhs.atom (.var f)).getD r else r
  | r => r

private def aliases : List AnfVar → List AnfVar → AnfExp → AnfExp
  | x :: xs, y :: ys, b => .letVal x (.atom (.var y)) (aliases xs ys b)
  | _, _, b => b

/-- Only collapse an exhaustive boxed arm of the physical width.
    Identical binders need no moves. Disjoint binders can be assigned
    sequentially without overwriting a source. -/
private def mergeCase (obj : AnfVar) (tag : UInt16) (fields : List AnfVar)
    (sc : AnfVar) (arms : List AnfAlt) (d : Option AnfExp) : AnfExp :=
  let orig := AnfExp.cases sc arms d
  match arms, d with
  | [.mk t false fs b], none =>
    if sc == obj && t == tag && fs.length == fields.length then
      if fs == fields then b else
      if fs.any fields.contains then orig else aliases fs fields b
    else orig
  | _, _ => orig

mutual
/-- Redirect immutable field reads under their dominating record match.
    The right-hand side of a shadowing let still sees the old binding.
    A join's formals are in scope only in its own body. -/
def redirect (obj : AnfVar) (tag : UInt16) (fields : List AnfVar) : AnfExp → AnfExp
  | .letVal v rhs b rep =>
    .letVal v (project obj fields rhs)
      (if shadow obj fields [v] then b else redirect obj tag fields b) rep
  | .ifScalar c t f => .ifScalar c (redirect obj tag fields t) (redirect obj tag fields f)
  | .jp j ps jb b => .jp j ps
      (if shadow obj fields ps then jb else redirect obj tag fields jb)
      (redirect obj tag fields b)
  | .cases sc arms d => mergeCase obj tag fields sc (redirectArms obj tag fields arms)
      (match d with | none => none | some b => some (redirect obj tag fields b))
  | b => b

private def redirectArms (obj : AnfVar) (tag : UInt16) (fields : List AnfVar) :
    List AnfAlt → List AnfAlt
  | [] => []
  | .mk t scalar ps b :: rest =>
    .mk t scalar ps (if shadow obj fields ps then b else redirect obj tag fields b) ::
      redirectArms obj tag fields rest
end

/-- Any surviving whole-record use vetoes opening. Perceus separately
    checks ownership and enclosing join captures before resetting. -/
def openRecord (obj : AnfVar) (tag : UInt16) (fields : List AnfVar) (e : AnfExp) : AnfExp :=
  let b := redirect obj tag fields e
  if expMentionsVar obj b then e else .cases obj [.mk tag false fields b] none

/-- The guard applies to the entire remaining expression, including
    calls, case alternatives, jumps and captures. -/
theorem live_record_unchanged (x : AnfVar) (tag : UInt16) (fs : List AnfVar) (e : AnfExp)
    (h : expMentionsVar x (redirect x tag fs e) = true) : openRecord x tag fs e = e :=
  ite_eq_left h

/-- Exact buffer count at the reset boundary, for any live siblings,
    array length and multiplicity. A unique parent transfers its edges.
    A shared parent keeps them, so every occurrence adds a reference.
    In particular even one saved field prevents an in-place update. -/
theorem reset_array_count {h : RcHeap} {p a r n : Nat} {tag : UInt16}
    {fs xs : List RcVal} (parent : h.getCell p = .live (r+1) (.ctor tag fs))
    (buffer : h.getCell a = .live n (.array xs))
    (live : ∀ q, .ptr q ∈ fs → ∃ c pl, c ≥ 1 ∧ h.getCell q = .live c pl) :
    ∃ t h', h.resetCtor (.ptr p) fs.length = .ok (t,fs,h') ∧
      h'.getCell a = .live (if r = 0 then n else n + listPtrRefs a fs) (.array xs) := by
  have ne : p ≠ a := by
    intro eq
    subst a
    rw [parent] at buffer
    simp at buffer
  cases r with
  | zero =>
    refine ⟨.hole p fs.length, h.setCell p (.reuseHole fs.length), ?_, ?_⟩
    · simp [RcHeap.resetCtor, parent]
    · exact (getCell_setCell_ne h ne _).trans buffer
  | succ r =>
    let g := h.setCell p (.live (r+1) (.ctor tag fs))
    have good : ∀ q, .ptr q ∈ fs → ∃ c pl, c ≥ 1 ∧ g.getCell q = .live c pl := by
      intro q hq
      by_cases e : p = q
      · subst q
        exact ⟨_,_,Nat.succ_pos r,getCell_setCell_self h (live_implies_lt_size h parent) _⟩
      · unfold g
        rw [getCell_setCell_ne h e]
        exact live q hq
    obtain ⟨h',dup,_,_,_,counts⟩ := dupVals_sound fs good
    refine ⟨.none, h', ?_, ?_⟩
    · unfold g at dup
      simp [RcHeap.resetCtor, parent, dup]
    · have before : g.getCell a = .live n (.array xs) := (getCell_setCell_ne h ne _).trans buffer
      specialize counts a
      rw [before] at counts
      exact counts

private def update (n : UInt64) : AnfExp :=
  .letVal 1 (.projField 0 0) <|
  .letVal 2 (.arraySetCow 1 (.scalar 0) (.scalar n)) <|
  .letVal 3 (.projField 0 1) <|
  .letVal 4 (.ctorBox 0 [.var 2,.var 3]) (.ret (.var 4))

private def compiled (n : UInt64) : AnfExp :=
  (perceusElabExp 32 [] [0] 7 (openRecord 0 0 [5,6] (update n))).1

set_option maxRecDepth 16384 in
/-- The original and RC-elaborated update agree on arbitrary pure
    arrays, including the out-of-bounds case, and arbitrary siblings. -/
theorem update_pure (xs : List PureVal) (sibling : PureVal) (n : UInt64) :
    let env := [(0, PureVal.ctor 0 [.array xs, sibling])]
    evalPureExp 32 [] env [] (compiled n) = evalPureExp 32 [] env [] (update n) := by
  cases xs <;> rfl

private def run (parentRC arrayRC : Nat) (old new : UInt64) :=
  evalRcExp 32 [] { cells := #[.live arrayRC (.array [.scalar old]),
    .live parentRC (.ctor 0 [.ptr 0, .scalar 9])] }
    { owned := [(0,.ptr 1)] } [] (compiled new)

set_option maxRecDepth 16384 in
/-- Same two addresses, both counts one, no allocation. -/
theorem unique_update (a b : UInt64) :
    run 1 1 a b = .ok (.ptr 1, { cells := #[.live 1 (.array [.scalar b]),
      .live 1 (.ctor 0 [.ptr 0,.scalar 9])], reuseHits := 2 }) := by
  rfl

set_option maxRecDepth 16384 in
/-- #tooth. An external owner of the old record forces both copies.
    An external owner of just the array forces only the buffer copy.
    Compare the entire resulting heap, including the old payload and RCs. -/
theorem tooth_persistent_snapshot (a b : UInt64) :
    run 2 1 a b = .ok (.ptr 3, { cells := #[.live 1 (.array [.scalar a]),
      .live 1 (.ctor 0 [.ptr 0,.scalar 9]), .live 1 (.array [.scalar b]),
      .live 1 (.ctor 0 [.ptr 2,.scalar 9])], freshAllocs := 2 }) ∧
    run 1 2 a b = .ok (.ptr 1, { cells := #[.live 1 (.array [.scalar a]),
      .live 1 (.ctor 0 [.ptr 2,.scalar 9]), .live 1 (.array [.scalar b])], freshAllocs := 1, reuseHits := 1 }) := by
  exact ⟨rfl,rfl⟩

/-! Opening adds a match, and merging a nested match can remove one or
    introduce several moves. Compare successful results in both directions
    at all sufficiently large fuels, including jumps back into rewritten
    closures. The only freshness requirement concerns free inputs. -/
open CallArity

mutual
def inputs : AnfExp → Vars
  | .ret a => av a
  | .jmp _ xs | .tailCall _ xs => fv xs
  | .letVal x r b _ => reads r ++ minus (inputs b) [x]
  | .ifScalar a t f => av a ++ (inputs t ++ inputs f)
  | .jp _ ps jb b => minus (inputs jb) ps ++ inputs b
  | .cases x as d => [x] ++ (armInputs as ++ (match d with | none => [] | some b => inputs b))
  | .reset _ x _ ps b => [x] ++ minus (inputs b) ps
  | .dup _ b | .drop _ b | .dropReuse _ b => inputs b

private def armInputs : List AnfAlt → Vars
  | [] => []
  | .mk _ _ ps b :: as => minus (inputs b) ps ++ armInputs as
end

private structure View where
  obj : Nat
  tag : UInt16
  fields : Vars
  vals : List PureVal

private def View.valid (v : View) (on : Bool) (σ : PureEnv) :=
  on = true → σ.lookup? v.obj = some (.ctor v.tag v.vals) ∧
    evalPureAtoms σ (v.fields.map .var) = some v.vals

private def View.edit (v : View) (on : Bool) (e : AnfExp) :=
  if on then redirect v.obj v.tag v.fields e else e

private def View.under (v : View) (on : Bool) (ps : Vars) :=
  on && !shadow v.obj v.fields ps

private def Identical (ρ σ : PureEnv) := ∀ x, ρ.lookup? x = σ.lookup? x

variable {v : View} {on : Bool} {ρ σ τ : PureEnv} {ds : Table} {js ks : Stack} {n : Nat}
  {ps : Vars} {vs : List PureVal}

private theorem map_vars (xs : Vars) : fv (xs.map .var) = xs := by
  induction xs <;> simp_all [fv,av]

private theorem View.valid.more (h : v.valid on σ) (ps : Vars) (vs : List PureVal) :
    v.valid (v.under on ps) (σ.bindMany ps vs) := by
  intro active
  simp [under,shadow] at active
  obtain ⟨obj,fields⟩ := h active.1
  refine ⟨(outside _ _ _ _ active.2.1).trans obj,?_⟩
  refine Eq.trans (Agree.atoms (σ := σ) ?_) fields
  rw [map_vars]
  exact fun x hx => outside _ _ _ _ (fun mem => active.2.2 x mem hx)

private theorem View.valid.ext (h : v.valid on σ) (eq : Identical σ τ) : v.valid on τ := by
  intro a
  exact ⟨(eq _).symm.trans (h a).1,
    (Agree.atoms (ρ := σ) (σ := τ) (as := v.fields.map .var) (fun x _ => eq x)).symm.trans (h a).2⟩

private theorem read_at {xs : Vars} (he : evalPureAtoms σ (xs.map .var) = some vs)
    (i x : Nat) (hx : xs[i]? = some x) : σ.lookup? x = vs[i]? := by
  induction xs generalizing i vs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons,evalPureAtoms,evalPureAtom] at he
    split at he <;> try contradiction
    next w ws hy hs =>
      cases he
      cases i with
      | zero => simp at hx; subst x; exact hy
      | succ i => exact ih hs i hx

private theorem project_ok (ds : Table) (r : AnfRhs) (h : v.valid true σ) :
    R ds σ (project v.obj v.fields r) = R ds σ r := by
  cases r <;> try rfl
  case projField x i =>
    obtain ⟨ho,hs⟩ := h rfl
    rw [project]
    split
    · next eq =>
      subst_vars
      cases hx : v.fields[i]? with
      | none => rfl
      | some y =>
        funext f
        cases f <;> simp [R,evalPureRhs,evalPureAtom,eq_of_beq eq,ho,read_at hs i y hx]
    · rfl

private theorem same_fields {xs : Vars} (he : evalPureAtoms σ (xs.map .var) = some vs) :
    Identical (σ.bindMany xs vs) σ := by
  induction xs generalizing σ vs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    simp only [List.map_cons,evalPureAtoms,evalPureAtom] at he
    split at he <;> try contradiction
    next w ws hx hs =>
      cases he
      have eq : Identical (σ.bind x w) σ := by
        intro y
        rw [lookup]
        split
        · next hy => subst y; exact hx.symm
        · rfl
      have ht := (Agree.atoms (as := xs.map .var) (ρ := σ.bind x w) (σ := σ)
        (fun y _ => eq y)).trans hs
      exact fun y => (ih ht y).trans (eq y)

private theorem aliases_ok {a : Run} {b : AnfExp} {xs : Vars}
    (len : ps.length = xs.length) (sep : ∀ x ∈ ps, x ∉ xs)
    (he : evalPureAtoms σ (xs.map .var) = some vs)
    (ok : Rel n a (E ds (σ.bindMany ps vs) ks b)) :
    Rel n a (E ds σ ks (aliases ps xs b)) := by
  induction ps generalizing σ xs vs with
  | nil => exact ok
  | cons p ps ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp only [List.map_cons,evalPureAtoms,evalPureAtom] at he
      split at he <;> try contradiction
      next w ws hx hs =>
        cases he
        have ht : Agree (fv (xs.map .var)) (σ.bind p w) σ := by
          rw [map_vars]
          intro y hy
          rw [lookup,ite_eq_right]
          intro eq
          subst y
          exact sep p (by simp) (by simp [hy])
        have hh := ih (σ := σ.bind p w) (xs := xs) (vs := ws) (by simpa using len)
          (fun y hy h => sep y (by simp [hy]) (by simp [h])) (ht.atoms.trans hs) ok
        have step : E ds σ ks (aliases (p::ps) (x::xs) b) =
            later (E ds (σ.bind p w) ks (aliases ps xs b)) := by
          funext f
          cases f with
          | zero => rfl
          | succ f => cases f <;> simp [E,aliases,later,evalPureExp,evalPureRhs,evalPureAtom,hx]
        rw [step]
        exact hh.right

private def Matched (a : Run) (ds : Table) (n : Nat) (σ : PureEnv) (ks : Stack)
    (value : PureVal) (as : List AnfAlt) (d : Option AnfExp) : Prop :=
  match findMatchingPureAlt value as with
  | some (ps,vs,b) => ∀ τ, Identical (σ.bindMany ps vs) τ → Rel n a (E ds τ ks b)
  | none => Rel n a (d.elim (now none) (E ds σ ks))

private theorem Matched.run {a : Run} {value : PureVal} {as : List AnfAlt} {d : Option AnfExp}
    (h : Matched a ds n σ ks value as d) : Rel n a (branches ds σ ks value as d) := by
  unfold Matched at h
  unfold branches
  split <;> simp_all only
  exact h _ fun _ => rfl

private theorem merge_ok {a : Run} {as : List AnfAlt} {d : Option AnfExp} {x : Nat}
    (h : v.valid true σ)
    (ok : ∀ z, σ.lookup? x = some z → Matched (a) ds n σ ks z as d)
    (miss : σ.lookup? x = none → Rel n a (now none)) :
    Rel n (later a) (E ds σ ks (mergeCase v.obj v.tag v.fields x as d)) := by
  have keep : Rel n (later a) (E ds σ ks (.cases x as d)) := by
    rw [eCases]
    apply Rel.both
    cases hx : σ.lookup? x with
    | none => exact miss hx
    | some z => exact (ok z hx).run
  unfold mergeCase
  dsimp only
  split <;> try exact keep
  next t fs b =>
    split <;> try exact keep
    next guard =>
      simp only [Bool.and_eq_true,beq_iff_eq] at guard
      obtain ⟨⟨rfl,rfl⟩,len⟩ := guard
      obtain ⟨ho,hs⟩ := h rfl
      have size : fs.length = v.vals.length := len.trans (by simpa using evalLength hs)
      have body := ok _ ho
      simp only [Matched,findMatchingPureAlt,size,beq_self_eq_true,Bool.and_self,ite_true] at body
      split
      · next eq =>
        rw [eq_of_beq eq] at body
        exact (body _ (same_fields hs)).left
      · split <;> try exact keep
        next sep =>
          apply Rel.left
          exact aliases_ok len (by simpa using sep) hs (body _ (fun _ => rfl))

private def Joins (v : View) (js ks : Stack) :=
  ∀ i, Option.Rel (fun p q => p.params = q.params ∧ ∃ active,
    q.jpBody = v.edit active p.jpBody ∧
    ∀ vs : List PureVal, p.params.length = vs.length →
      Agree (inputs p.jpBody) (p.declEnv.bindMany p.params vs) (q.declEnv.bindMany p.params vs) ∧
      v.valid active (q.declEnv.bindMany p.params vs)) (findJ js i) (findJ ks i)

private def Jumps (v : View) (ds : Table) (n : Nat) :=
  ∀ js ks, Joins v js ks → ∀ i vs, Rel n (later (J ds js i vs)) (later (J ds ks i vs))

private theorem sub_edit (v : View) (on : Bool) (ps : Vars) (b : AnfExp) :
    v.edit (v.under on ps) b = (if on then
      if shadow v.obj v.fields ps then b else redirect v.obj v.tag v.fields b
      else b) := by
  cases on <;> simp [View.edit, View.under] <;> split <;> simp_all

private theorem reset_eq (ds : Table) (ρ : PureEnv) (js : Stack) (r x k : Nat) (ps : Vars)
    (e : AnfExp) : E ds ρ js (.reset r x k ps e) = later (match ρ.lookup? x with
      | some (.ctor _ vs) => if vs.length == k && ps.length == k then
          E ds (ρ.bindMany ps vs) js e else now none
      | _ => now none) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [E,evalPureExp.eq_def (i+1),later]
    cases ρ.lookup? x with
    | none => rfl
    | some val => cases val <;> simp [now] <;> split <;> rfl

private def armsEdit (v : View) (on : Bool) (as : List AnfAlt) :=
  if on then redirectArms v.obj v.tag v.fields as else as

set_option maxHeartbeats 1000000 in
mutual
private theorem preserve {on : Bool} {ρ σ : PureEnv} {js ks : Stack} (jump : Jumps v ds n) (e : AnfExp)
    (h : Agree (inputs e) ρ σ) (valid : v.valid on σ) (stack : Joins v js ks) :
    Rel n (E ds ρ js e) (E ds σ ks (v.edit on e)) := by
  cases e <;> try simp only [inputs] at h
  case ret a =>
    rw [show v.edit on (.ret a) = .ret a by cases on <;> rfl,eRet,eRet,h.atom]
    exact (Rel.const _ _).both
  case tailCall f xs =>
    rw [show v.edit on (.tailCall f xs) = .tailCall f xs by cases on <;> rfl,eTail,eTail,h.atoms]
    exact (Rel.option _ ((self ds n).2.1 f)).both
  case jmp i xs =>
    rw [show v.edit on (.jmp i xs) = .jmp i xs by cases on <;> rfl,eJmp,eJmp,h.atoms]
    cases evalPureAtoms σ xs with
    | none => exact (Rel.const _ _).both
    | some vs => exact jump _ _ stack i vs
  case letVal x r b rep =>
    rw [show v.edit on (.letVal x r b rep) = .letVal x
        (if on then project v.obj v.fields r else r) (v.edit (v.under on [x]) b) rep by
          rw [sub_edit]; cases on <;> rfl,eLet,eLet,h.l.rhs ds]
    have eq : R ds σ (if on then project v.obj v.fields r else r) = R ds σ r := by
      cases on with
      | false => rfl
      | true => exact project_ok ds r valid
    rw [eq]
    apply Rel.both
    apply Rel.seq ((self ds n).2.2.1 _ _)
    intro w
    exact preserve jump b (h.r.more (vs := [w]) rfl) (valid.more [x] [w]) stack
  case ifScalar a t f =>
    rw [show v.edit on (.ifScalar a t f) = .ifScalar a (v.edit on t) (v.edit on f) by cases on <;> rfl]
    exact (Rel.test h.l.atom (preserve jump t h.r.l valid stack)
      (preserve jump f h.r.r valid stack)).weaken (Nat.le_succ _)
  case jp j ps jb b =>
    rw [show v.edit on (.jp j ps jb b) =
        .jp j ps (v.edit (v.under on ps) jb) (v.edit on b) by
          rw [sub_edit]; cases on <;> rfl,eJp,eJp]
    apply Rel.both
    apply preserve jump b h.r valid
    intro i
    simp only [findJ,List.find?_cons]
    split
    · exact .some ⟨rfl,_,rfl,fun vs hl => ⟨h.l.more hl,valid.more ps vs⟩⟩
    · exact stack i
  case cases x as d =>
    rw [show inputs (.cases x as d) = [x] ++ (armInputs as ++ (match d with
      | none => [] | some b => inputs b)) by cases d <;> rfl] at h
    have defaultOk : Rel n (d.elim (now none) (E ds ρ js))
        ((d.map (v.edit on)).elim (now none) (E ds σ ks)) := by
      cases d with
      | none => exact Rel.const _ _
      | some b => exact preserve jump b h.r.r valid stack
    have arm := preserveArms jump as h.r.l valid stack defaultOk
    rw [eCases,h.l x (by simp)]
    cases on with
    | false =>
      rw [show v.edit false (.cases x as d) = .cases x as d by rfl,eCases]
      apply Rel.both
      apply Rel.option
      intro z
      simpa only [armsEdit, Bool.false_eq_true, ite_false, show d.map (v.edit false) = d by cases d <;> rfl] using (arm z).run
    | true =>
      rw [show v.edit true (.cases x as d) = mergeCase v.obj v.tag v.fields x
          (armsEdit v true as) (d.map (v.edit true)) by cases d <;> rfl]
      apply merge_ok valid
      · intro z hz; rw [hz]; exact arm z
      · intro hz; rw [hz]; exact Rel.const _ _
  case reset r x k ps b =>
    rw [show v.edit on (.reset r x k ps b) = .reset r x k ps b by cases on <;> rfl,
      reset_eq,reset_eq,h.l x (by simp)]
    apply Rel.both
    split
    · split
      · next hl =>
        simp only [Bool.and_eq_true,beq_iff_eq] at hl
        exact preserve jump b (on := false) (h.r.more (hl.2.trans hl.1.symm)) (by intro; contradiction) stack
      · exact Rel.const _ _
    · exact Rel.const _ _
  case dup x b | drop x b | dropReuse x b =>
    have hb := preserve jump b (on := false) h (by intro; contradiction) stack
    cases on <;> rw [peelE,peelE] <;> exact hb.both

private theorem preserveArms {on : Bool} {ρ σ : PureEnv} {js ks : Stack} (jump : Jumps v ds n) (as : List AnfAlt)
    (h : Agree (armInputs as) ρ σ) (valid : v.valid on σ) (stack : Joins v js ks)
    {d d' : Option AnfExp}
    (fall : Rel n (d.elim (now none) (E ds ρ js)) (d'.elim (now none) (E ds σ ks))) (z : PureVal) :
    Matched (branches ds ρ js z as d) ds n σ ks z (armsEdit v on as) d' := by
  cases as with
  | nil => cases on <;> exact fall
  | cons a as =>
    cases a with
    | mk t sc ps b =>
      rw [armInputs] at h
      have rest := preserveArms jump as h.r valid stack fall z
      have arm (vs : List PureVal) (hl : ps.length = vs.length) (τ : PureEnv)
          (eq : Identical (σ.bindMany ps vs) τ) :=
        preserve jump b (js := js) (ks := ks) (ρ := ρ.bindMany ps vs) (σ := τ)
          (fun x hx => (h.l.more hl x hx).trans (eq x)) ((valid.more ps vs).ext eq) stack
      rw [show armsEdit v on (.mk t sc ps b :: as) =
          .mk t sc ps (v.edit (v.under on ps) b) :: armsEdit v on as by
            rw [sub_edit]; cases on <;> rfl]
      unfold branches Matched at rest ⊢
      cases sc <;> cases z <;> simp only [findMatchingPureAlt] at rest ⊢ <;> try exact rest
      · rename_i tag fs
        by_cases he : (tag == t && ps.length == fs.length) = true
        · simp only [he,ite_true]; exact arm fs (eq_of_beq (Bool.and_eq_true_iff.mp he).2)
        · simp only [he]; exact rest
      · rename_i value
        by_cases he : (value == t.toUInt64 && ps.isEmpty) = true
        · simp only [he,ite_true]
          have hn : ps = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp he).2
          subst ps
          exact arm [] rfl
        · simp only [he]; exact rest
end

private theorem jump_ok (v : View) (ds : Table) (n : Nat) : Jumps v ds n := by
  induction n with
  | zero => exact fun _ _ _ _ _ => Rel.zero ..
  | succ n ih =>
    intro js ks stack i vs
    apply Rel.step
    have rel := stack i
    unfold J
    generalize findJ js i = p at *
    generalize findJ ks i = q at *
    cases rel with
    | none => exact Rel.const _ _
    | @some p q ok =>
      obtain ⟨eq,active,body,env⟩ := ok
      simp only [body,← eq]
      split
      · next hl =>
        obtain ⟨ha,hv⟩ := env vs (eq_of_beq hl)
        exact preserve ih p.jpBody ha hv stack
      · exact Rel.const _ _

private theorem same_stack (v : View) (js : Stack) : Joins v js js := by
  intro i
  cases findJ js i with
  | none => exact .none
  | some p => exact .some ⟨rfl,false,rfl,fun _ _ => ⟨fun _ _ => rfl,by intro; contradiction⟩⟩

/-- Every finite successful evaluation on either side has the same result
    on the other side at all sufficiently large fuels. Includes recursive
    joins, arbitrary callees, open terms, and arbitrary outer join stacks. -/
theorem redirect_eval (ds : Table) (js : Stack) (e : AnfExp) (obj : Nat) (tag : UInt16)
    (fields : Vars) (vals : List PureVal) (ho : ρ.lookup? obj = some (.ctor tag vals))
    (hf : evalPureAtoms ρ (fields.map .var) = some vals) :
    Same (fun f => evalPureExp f ds ρ js e)
      (fun f => evalPureExp f ds ρ js (redirect obj tag fields e)) :=
  fun n => preserve (jump_ok ⟨obj,tag,fields,vals⟩ ds n) e (on := true)
    (fun _ _ => rfl) (fun _ => ⟨ho,hf⟩) (same_stack _ js)

/-- Opening a known single constructor with fresh, distinct physical
    field names preserves exactly the observable pure results. -/
theorem openRecord_eval (ds : Table) (js : Stack) (e : AnfExp) (obj : Nat) (tag : UInt16)
    (fields : Vars) (vals : List PureVal) (ho : ρ.lookup? obj = some (.ctor tag vals))
    (len : fields.length = vals.length) (distinct : fields.Nodup)
    (fresh : ∀ x ∈ inputs e, x ∉ fields) (parent : obj ∉ fields) :
    Same (fun f => evalPureExp f ds ρ js e)
      (fun f => evalPureExp f ds ρ js (openRecord obj tag fields e)) := by
  intro n
  change Rel n (E ds ρ js e) (E ds ρ js (openRecord obj tag fields e))
  unfold openRecord
  dsimp only
  split
  · exact (self ds n).1 _ _ _
  · rw [eCases,ho]
    simp only [Option.elim,branches,findMatchingPureAlt,len,beq_self_eq_true,Bool.and_self,ite_true]
    apply Rel.right
    exact preserve (jump_ok ⟨obj,tag,fields,vals⟩ ds n) e (on := true)
      (fun x hx => (outside ρ fields vals x (fresh x hx)).symm)
      (fun _ => ⟨(outside ρ fields vals obj parent).trans ho,readParams ρ distinct len⟩)
      (same_stack _ js)

/-- #tooth. A diamond captures both fields, including one first read
    after the jump. Preserve the wide result annotation on that read. -/
theorem tooth_diamond :
    let use := fun rhs => AnfExp.letVal 3 rhs
      (.letVal 4 (.ctorBox 0 [.var 2,.var 3]) (.ret (.var 4))) (.rawWord 64)
    let arms := AnfExp.ifScalar (.var 1) (.jmp 7 [.scalar 5]) (.jmp 7 [.scalar 6])
    let before := AnfExp.jp 7 [2] (use (.projField 0 1)) arms
    let after := AnfExp.jp 7 [2] (use (.atom (.var 9))) arms
    candidate 0 1 before = true ∧
    openRecord 0 0 [8,9] before = .cases 0 [.mk 0 false [8,9] after] none := by
  exact ⟨rfl,rfl⟩

/-- #tooth. Retain shadowed reads, rewrite a default and a join entry,
    and bind the fields of an independent match in physical order. -/
theorem tooth_shadow :
    let read := AnfExp.letVal 2 (.projField 0 1) (.ret (.var 2))
    let saved := AnfExp.letVal 2 (.atom (.var 9)) (.ret (.var 2))
    let walk := redirect 0 0 [8,9]
    walk (.letVal 8 (.projField 0 1) read) = .letVal 8 (.atom (.var 9)) read ∧
    walk (.jp 7 [0] read read) = .jp 7 [0] read saved ∧
    walk (.cases 1 [.mk 2 false [9] read] (some read)) =
      .cases 1 [.mk 2 false [9] read] (some saved) ∧
    walk (.cases 0 [.mk 0 false [5,6] read] none) =
      .letVal 5 (.atom (.var 8)) (.letVal 6 (.atom (.var 9)) saved) ∧
    walk (.cases 0 [.mk 0 false [9,8] read] none) =
      .cases 0 [.mk 0 false [9,8] read] none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 8192 in
/-- #tooth. Follow an alias through a loop that swaps its parameters.
    Scalar peeks and borrowed reads with a whole-parent use stay closed. -/
theorem tooth_loop :
    let loop := fun op => AnfExp.letVal 2 (.atom (.var 1)) <|
      .jp 7 [3,4] (.ifScalar (.var 5)
        (.letVal 6 op (.ret (.var 6))) (.jmp 7 [.var 4,.var 3])) (.jmp 7 [.var 2,.scalar 0])
    let borrow := AnfExp.letVal 2 (.directCall 3 [.var 1]) (.tailCall 4 [.var 0,.var 2])
    mutates 1 (loop (.arrayPushCow 4 (.scalar 1))) = true ∧
    mutates 1 (loop (.runtimeCall (.bytes .push) [.var 4,.scalar 1])) = true ∧
    mutates 1 (loop (.runtimeCall (.flat 1 .swap) [.var 4,.scalar 0,.scalar 1])) = true ∧
    mutates 1 (loop (.arrayLen 4)) = false ∧
    candidate 0 1 (.jp 2 [] (.letVal 3 (.projField 0 1) (.ret (.var 3)))
      (.tailCall 4 [.var 1])) = true ∧
    candidate 0 1 (.letVal 2 (.arrayLen 1) (.ret (.var 2))) = false ∧
    openRecord 0 0 [8,9] borrow = borrow := by
  refine ⟨?_,?_,?_,?_,?_,?_,rfl⟩ <;> decide +kernel
end Sinter.Perceus.RecordUpdate
