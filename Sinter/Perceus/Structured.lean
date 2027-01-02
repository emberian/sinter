-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.FipModal
import Sinter.Core.FlatStructArray
import Sinter.Core.LoopInvariant
import Sinter.Core.SlottedEgglog
import Sinter.Perceus.ObservationFlow
import Sinter.Perceus.ObservationOrder

set_option autoImplicit false
namespace Sinter.Perceus.Structured
open Sinter.Core CallArity
variable {Γ : FactCtx}

/-! Case of join. Use the arm binders themselves as the unpacked formals. -/
def productJoin (Γ : FactCtx) (j x : Nat) (t : UInt16) (ps : Vars) (b e : AnfExp)
    (as : List AnfAlt) (fb : Option AnfExp) :
    Option (Pass.Edit Γ (.jp j [x] (.cases x (.mk t false ps b :: as) fb) e)) := do
  let arm ← RepIso.isolate [x] b
  let r := RepIso.ctor t ps.length
  r.specialize j x ps _ arm.body e rfl (by
    intro ds ρ ls rs a n
    obtain ⟨vs,hl⟩ := a
    have ht : (ρ.bind x (.ctor t vs)).lookup? x = some (.ctor t vs) := by simp [lookup]
    simp only [r,RepIso.ctor,eCases,ht,Option.elim,branches,findMatchingPureAlt,hl,
      beq_self_eq_true,Bool.and_self,ite_true]
    exact (arm.ok _ _ _ _ _ (RepIso.agreeFields hl.symm ρ _) n).left)
    (RepIso.fields t ps.length) none Γ

def optionJoin (Γ : FactCtx) (j x y : Nat) (l r e : AnfExp) (fb : Option AnfExp) :
    Option (Pass.Edit Γ (.jp j [x]
      (.cases x [.mk 0 true [] l,.mk 1 false [y] r] fb) e)) := do
  let left ← RepIso.isolate [x,y] l
  let right ← RepIso.isolate [x] r
  if ne : x ≠ y then
    RepIso.maybe.specialize j x [x,y] _ (.ifScalar (.var x) right.body left.body) e rfl (by
      intro ds ρ ls rs a n
      cases a with
      | none =>
        change Rel n (E ds (ρ.bind x (.scalar 0)) ls _)
          (E ds ((ρ.bind x (.scalar 0)).bind y (.scalar 0)) rs _)
        rw [RepIso.dispatch ne,eCases]
        simp only [lookup,ite_true]
        apply Rel.both
        apply left.ok
        intro i hi
        rw [lookup _ y i,ite_eq_right (by grind)]; rfl
      | some v =>
        change Rel n (E ds (ρ.bind x (.ctor 1 [v])) ls _)
          (E ds ((ρ.bind x (.scalar 1)).bind y v) rs _)
        rw [RepIso.dispatch ne,eCases]
        simp only [lookup,ite_true]
        apply Rel.both
        apply right.ok
        intro i hi
        change ((ρ.bind x _).bind y v).lookup? i = _
        simp [lookup,show x ≠ i by grind])
      RepIso.optionPack (some ⟨none,rfl,rfl⟩) Γ
  else none

def sumJoin (Γ : FactCtx) (j x y z : Nat) (l r e : AnfExp) (fb : Option AnfExp) :
    Option (Pass.Edit Γ (.jp j [x]
      (.cases x [.mk 0 false [y] l,.mk 1 false [z] r] fb) e)) := do
  let left ← RepIso.isolate [x] l
  let right ← RepIso.isolate [x,y] r
  -- Both arms use y as the payload parameter. A wide word must never
  -- travel through the tagged ABI, even briefly, on its way to z.
  if ne : x ≠ y ∧ y ≠ z ∧ Γ.layout.rep y = Γ.layout.rep z ∧
      Γ.layout.rawReads.contains y = Γ.layout.rawReads.contains z then
    RepIso.either.specialize j x [x,y] _
      (.ifScalar (.var x) (.letVal z (.atom (.var y)) right.body (Γ.layout.rep z)) left.body) e rfl (by
      intro ds ρ ls rs a n
      cases a with
      | error v =>
        change Rel n (E ds (ρ.bind x (.ctor 0 [v])) ls _)
          (E ds ((ρ.bind x (.scalar 0)).bind y v) rs _)
        rw [RepIso.dispatch ne.1,eCases]
        simp only [lookup,ite_true]
        apply Rel.both
        apply left.ok
        intro i hi
        change ((ρ.bind x _).bind y v).lookup? i = _
        simp [lookup,show x ≠ i by grind]
      | ok v =>
        let σ := (ρ.bind x (.scalar 1)).bind y v
        have hv (k) : evalPureRhs (k+1) ds σ (.atom (.var y)) = some v := by
          simp [σ,evalPureRhs,evalPureAtom,lookup]
        change Rel n (E ds (ρ.bind x (.ctor 1 [v])) ls _) (E ds σ rs _)
        rw [RepIso.dispatch ne.1,eCases]
        simp only [lookup,ite_true,show ((1 : UInt64) != 0) = true by decide]
        rw [constantLet hv]
        apply Rel.both
        apply Rel.right
        apply right.ok
        intro i hi
        change ((ρ.bind x _).bind z v).lookup? i = _
        simp [σ,lookup,show x ≠ i by grind,show y ≠ i by grind])
      RepIso.sumPack none Γ
  else none

def joinRule : Pass.Rule
  | Γ, .jp j [x] (.cases u [.mk 0 true [] a,.mk 1 false [y] b] fb) e =>
    if h : u = x then h.symm ▸ optionJoin Γ j x y a b e fb else none
  | Γ, .jp j [x] (.cases u [.mk 0 false [y] a,.mk 1 false [z] b] fb) e =>
    if h : u = x then h.symm ▸ sumJoin Γ j x y z a b e fb else none
  | Γ, .jp j [x] (.cases y (.mk t false ps b :: as) fb) e =>
    if h : y = x then h.symm ▸ productJoin Γ j x t ps b e as fb else none
  | _, _ => none

export SlottedEgglog (powers reduce identity arithmetic)

def simplify : Pass.Rule
  | Γ, .letVal y (.prim op a (.scalar d)) b rep =>
    (arithmetic Γ a op d).map (fun p => Pass.replace (rep := rep) p y b)
  | Γ,e => Supercompile.select Γ e <|> Supercompile.pap Γ e

/-! Dead pure bindings. The support is collected on the way back up so a
    chain of unused producers disappears in the same pass. -/
def discard (Γ : FactCtx) : ∀ r, Option (PLift (Pass.Total Γ r))
  | .mkPap f ar as =>
    if h : (fv as).all (fun x => (Γ.lookup x).isSome) then
      some ⟨by
        intro ds ρ hg
        obtain ⟨vs,hv,_⟩ := available (as := as) (Pass.bound hg h) (fun _ hx => hx)
        exact ⟨.pap f ar vs,by intro; simp [evalPureRhs,hv]⟩⟩
    else none
  | .prim op a b =>
    if h : Γ.scalar a ∧ Γ.scalar b then some ⟨by
      intro ds ρ hg
      obtain ⟨x,hx⟩ := hg.scalar h.1
      obtain ⟨y,hy⟩ := hg.scalar h.2
      exact ⟨.scalar (evalAnfPrim op x y),by intro; simp [evalPureRhs,hx,hy]⟩⟩
    else none
  | .projField y i =>
    match h : Γ.lookup y with
    | some (.knownCtor _ fs) =>
      if hi : i < fs.toList.length then some ⟨by
        intro ds ρ hg
        obtain ⟨_,hy,vs,hv,rfl⟩ := (hg _ _ h).1
        rw [evalLength hv] at hi
        exact ⟨vs[i],by intro; simp [evalPureRhs,hy,hi]⟩⟩
      else none
    | _ => none
  | r => FlatArrayRep.discard Γ r

/-! Fuse a strict constructor producer with its immediate eliminator.
    This includes the success continuation of an inlined Option.bind. -/
def deforest : Pass.Rule
  | Γ, .letVal x (.ctorBox t fs) (.cases y as fb) rep =>
    match ha : UnboxContify.selectArm t fs.length as with
    | some (ps,b) => do
      if h : x = y ∧ ps.length = fs.length ∧ (∀ z ∈ ps, z ∉ fv fs) ∧
          (fv fs).all (fun z => (Γ.lookup z).isSome) = true then
        let arm ← RepIso.isolate [x] b
        return ⟨Pass.copies Γ.layout ps fs arm.body,by
          intro ds ρ js hg n
          obtain ⟨rfl,len,fresh,total⟩ := h
          obtain ⟨vs,hv,hl⟩ := available (as := fs) (Pass.bound hg total) (fun _ hx => hx)
          have hr (i) : evalPureRhs (i+1) ds ρ (.ctorBox t fs) = some (.ctor t vs) := by
            simp [evalPureRhs,hv]
          have hh : (ρ.bind x (.ctor t vs)).lookup? x = some (.ctor t vs) := by simp [lookup]
          rw [hl] at ha
          rw [constantLet hr,Pass.selected hh ha]
          exact ((arm.ok _ _ _ js js (RepIso.agreeFields (len.trans hl) ρ _)).trans
            (Pass.copies_ok Γ.layout len fresh hv) n).left.left⟩
      else none
    | none => none
  | _, _ => none

def rule (Γ : FactCtx) (e : AnfExp) : Option (Pass.Edit Γ e) :=
  joinRule Γ e <|> deforest Γ e <|> simplify Γ e

def basic : VerifiedAnfPass := Pass.build {pre := Pass.repeatRule rule 8, demand := true, discard}

mutual
private def anyRhs (p : AnfRhs → Bool) : AnfExp → Bool
  | .letVal _ r b _ => p r || anyRhs p b
  | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => anyRhs p b
  | .ifScalar _ l r | .jp _ _ l r => anyRhs p l || anyRhs p r
  | .cases _ as d => anyArmRhs p as || (match d with | some b => anyRhs p b | none => false)
  | _ => false
private def anyArmRhs (p : AnfRhs → Bool) : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: as => anyRhs p b || anyArmRhs p as
end

private def hasFlat := anyRhs fun
  | .runtimeCall (.flat ..) _ => true
  | _ => false

/-- Look through helper calls, nested matches and join points. Opening a
producer with scalar exits can duplicate a continuation without removing
any allocation on those exits. Require a constructed value on every return. -/
private def returnsLocal (x : Nat) : AnfRhs → AnfExp → Bool
  | .ctorBox .., .ret (.var y) => x == y
  | _, _ => false

mutual
def constructed : AnfExp → Bool
  | .letVal x r b _ => returnsLocal x r b || constructed b
  | .ifScalar _ a b | .jp _ _ a b => constructed a && constructed b
  | .jmp .. => true
  | .cases _ as d => constructedArms as && d.all constructed
  | _ => false
def constructedArms : List AnfAlt → Bool
  | [] => true
  | .mk _ _ _ e :: as => constructed e && constructedArms as
end

private theorem selected_constructed {as : List AnfAlt} {v : PureVal} {xs vs b}
    (all : constructedArms as = true) (hit : findMatchingPureAlt v as = some (xs,vs,b)) :
    constructed b = true := by
  induction as with
  | nil => contradiction
  | cons a as ih =>
    obtain ⟨t,sc,ps,e⟩ := a
    rw [constructedArms, Bool.and_eq_true] at all
    cases sc <;> cases v <;> simp only [findMatchingPureAlt] at hit <;> try exact ih all.2 hit
    all_goals
      split at hit
      · cases hit; exact all.1
      · exact ih all.2 hit

/-- A jump inherits the property from its actual destination. This also
covers recursive joins at arbitrary fuel, without assuming termination. -/
theorem constructed_result {ds : Table} {e : AnfExp} {ρ : PureEnv} {js : Stack}
    {n : Nat} {v : PureVal}
    (ok : constructed e = true) (stack : ∀ j ∈ js, constructed j.jpBody = true)
    (run : evalPureExp n ds ρ js e = some v) :
    ∃ t xs, v = .ctor t xs := by
  induction n generalizing e ρ js with
  | zero => contradiction
  | succ n ih =>
    cases e <;> simp only [constructed,Bool.false_eq_true,Bool.and_eq_true,Bool.or_eq_true] at ok
    case letVal x r b rep =>
      rw [evalPureExp] at run
      split at run <;> try contradiction
      rcases ok with localRet | later
      · unfold returnsLocal at localRet
        split at localRet <;> try contradiction
        rename_i t xs y hw
        have eq := eq_of_beq localRet
        subst y
        cases n with
        | zero => contradiction
        | succ n =>
          rw [evalPureRhs] at hw
          obtain ⟨fields,_,rfl⟩ := Option.map_eq_some_iff.mp hw
          simp only [evalPureExp,evalPureAtom,lookup,ite_true,Option.some.injEq] at run
          exact ⟨_,_,run.symm⟩
      · exact ih later stack run
    case ifScalar =>
      rw [evalPureExp] at run
      split at run <;> try contradiction
      split at run
      · exact ih ok.1 stack run
      · exact ih ok.2 stack run
    case jp =>
      rw [evalPureExp] at run
      apply ih ok.2 _ run
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ok.1
      · exact stack j hj
    case jmp =>
      rw [evalPureExp] at run
      split at run <;> try contradiction
      rename_i j vs hit _
      split at run <;> try contradiction
      exact ih (stack j (List.mem_of_find?_eq_some hit)) stack run
    case cases =>
      rw [evalPureExp.eq_def] at run
      dsimp only at run
      split at run <;> try contradiction
      split at run
      · rename_i xs vs b hit
        exact ih (selected_constructed ok.1 hit) stack run
      · split at run <;> try contradiction
        exact ih (by simpa using ok.2) stack run

mutual
private def adjacent : AnfExp → List Nat
  | .letVal x (.directCall f _) b _ =>
    match b with
    | .cases y .. | .jp _ _ _ (.cases y ..) =>
      if x == y then f :: adjacent b else adjacent b
    | _ => adjacent b
  | .letVal _ _ b _ => adjacent b
  | .ifScalar _ l r | .jp _ _ l r => adjacent l ++ adjacent r
  | .cases _ as d => adjacentArms as ++ (match d with | none => [] | some b => adjacent b)
  | _ => []
private def adjacentArms : List AnfAlt → List Nat
  | [] => []
  | .mk _ _ _ b :: as => adjacent b ++ adjacentArms as
end

private def applies : AnfExp → Bool
  | .letVal _ (.applyN ..) _ _ => true
  | .letVal _ _ b _ => applies b
  | _ => false

private def factory : AnfExp → Bool
  | .letVal x (.mkPap ..) (.ret (.var y)) _ => x == y
  | .letVal x (.ctorBox ..) (.ret (.var y)) _ => x == y
  | .letVal _ (.ctorBox ..) b _ => factory b
  | .ret (.scalar _) => true
  | _ => false

/-- A record opened for reuse has a single boxed arm in place of its
projection spine. Follow aliases and forget shadowed actuals. -/
private def projectsRecord (xs : Vars) : Nat → AnfExp → Bool
  | n+1, .cases x [.mk _ false ps b] none =>
    xs.contains x || projectsRecord (xs.filter fun y => !ps.contains y) n b
  | n+1, .letVal v r b _ =>
    let rest := xs.erase v
    match r with
    | .projField x _ => xs.contains x || projectsRecord rest n b
    | .atom (.var x) => projectsRecord (if xs.contains x then v :: rest else rest) n b
    | _ => projectsRecord rest n b
  | _, _ => false

/-- A known actual exposes a record projection or a recursive dispatch.
Higher-order consumers can expose a chain of small closure factories. -/
private def consumes (flat : Bool) (g : Nat) (d : AnfFunDecl) (heads : List SpecConstr.Head) : Bool :=
  let known := (d.params.zip heads).filterMap fun
    | ((x,_),.box ..) => some x
    | _ => none
  -- Flat reads can supply all the fields of a nested product. Allow
  -- the aliases until the next simplification substitutes those fields.
  if flat && !known.isEmpty && Inline.depth d.body ≤ 128 && projectsRecord known 16 d.body then
    true
  else match d.body with
  | .cases x .. => known.contains x && (Inline.edges d.body).contains g
  | .letVal _ (.projField x _) _ _ => known.contains x &&
      ((!d.layout.isEmpty && (Inline.edges d.body).isEmpty) ||
       (Inline.size d.body ≤ 16 && applies d.body))
  | _ => false

/-- Look for an immediate call result passed to a loop on both its
    initial and recursive edges. A case on the state can be several
    steps away. The existing spine checker still checks all jumps. -/
private def sent (j : Nat) : Nat → AnfExp → List Nat
  | 0, _ => []
  | _+1, .letVal x (.directCall g _) (.jmp k xs) _ =>
    if j == k && xs.contains (.var x) then [g] else []
  | n+1, .letVal _ _ b _ => sent j n b
  | n+1, .ifScalar _ a b => sent j n a ++ sent j n b
  | n+1, .cases _ as d =>
    as.flatMap (fun (.mk _ _ _ e) => sent j n e) ++ d.toList.flatMap (sent j n)
  | _, _ => []

private def loopProducers : AnfExp → List Nat
  | .jp j (_::_::_) body start =>
    let back := sent j 12 body
    if back.isEmpty then [] else
      let init := sent j 12 start
      if init.isEmpty then [] else back ++ init
  | _ => []

def producers (ds : Table) : List (Nat × Inline.Plan) :=
  let table := ds.toArray
  -- Calls and captures both count as edges. Do not open a cycle just
  -- because an intermediate helper hides the recursive call.
  let graph := table.map (Inline.edges ·.body)
  let recursive := VarBits.ofList <| (Inline.components graph).flatMap fun
    | [f] => if graph[f]!.contains f then [f] else []
    | group => group
  ds.zipIdx.filterMap fun (d,i) =>
    -- The scan below only requests a target distinct from the caller.
    -- Exclude leaves and pure self loops before building argument facts.
    if !(graph[i]!.any (· != i)) then none else
    let loop := loopProducers d.body
    let near := adjacent d.body
    let flat := hasFlat d.body
    let maxSize := if flat then 160 else 72
    -- A case can remove several nested shells, unlike a projection.
    -- Leave the inliner's whole-body bound and growth check in force.
    let caseSize := max maxSize 96
    let sites := (SpecConstr.scan 0 [] d.body).calls
    let active := sites.filterMap fun (g,hs) => do
      let callee ← table[g]?
      let size := Inline.size callee.body
      guard (i != g && size ≤ caseSize)
      let product := (near.contains g || (size ≤ 24 && loop.contains g)) &&
        !recursive.contains g && constructed callee.body
      guard (product || (size ≤ maxSize && consumes flat g callee hs) ||
        (size ≤ 5 && factory callee.body))
      return g
    if active.isEmpty then none else
      -- Recursive dispatch can consume a whole tree of known constructors.
      let dispatch := active.any fun g => match table[g]!.body with
        | .cases .. => true
        | _ => false
      -- Two record consumers can temporarily duplicate all the field
      -- aliases. Charge each known shell once even for wide case trees.
      let growth := if dispatch || flat then
          min (if flat then 190 else 768) (144 + 24 * (Specialize.count ⟨[d],0⟩).box)
        else 144
      let cost := fun g => (if near.contains g then caseSize else maxSize) + 16
      some (i,{cost := fun _ g => if active.contains g then cost g else 0,
               hot := false, growth})

private def limits : Specialize.Limits := {fuseCases := true}

abbrev DeclMap := (AnfFunDecl → AnfFunDecl) → List AnfFunDecl → List AnfFunDecl

private def simplifyWith (map : DeclMap) (m : AnfModule) :=
  {m with funcs := map (Specialize.simplifyDecl m.funcs limits) m.funcs}

private def exposeRound (map : DeclMap) (m : AnfModule) (todo : List (Nat × Inline.Plan)) :=
  let first := simplifyWith map {m with funcs := Inline.sweep m.funcs todo}
  -- The first simplification exposes the constructor at an inner
  -- result join. One more look can flatten the outer loop header.
  let revisit := m.funcs.any fun d => !(loopProducers d.body).isEmpty
  if revisit then simplifyWith map first else first

private theorem round_entry (m : AnfModule) (todo : List (Nat × Inline.Plan)) :
    (exposeRound List.map m todo).entryFunc = m.entryFunc := by
  unfold exposeRound
  dsimp only
  split <;> rfl

private theorem round_calls (m : AnfModule) (todo : List (Nat × Inline.Plan))
    (f : Nat) (args : List PureVal) (v : PureVal) :
    (∃ i, C m.funcs f args i = some v) ↔
    (∃ i, C (exposeRound List.map m todo).funcs f args i = some v) := by
  let ds := Inline.sweep m.funcs todo
  let first := simplifyWith List.map {m with funcs := ds}
  refine (Inline.sweep_sound todo m.funcs f args v).trans ?_
  refine (Specialize.simplify_sound ⟨ds,f⟩ limits args v).trans ?_
  unfold exposeRound
  dsimp only
  split
  · exact Specialize.simplify_sound ⟨first.funcs,f⟩ limits args v
  · rfl

def exposeWith (map : DeclMap) : Nat → AnfModule → AnfModule
  | 0,m => m
  | k+1,m =>
    let todo := producers m.funcs
    if todo.isEmpty then m else
      let next := exposeRound map m todo
      -- A nonempty plan can keep proposing an inlining that the
      -- growth check refuses. Only stop on exact module equality.
      if k > 0 && (ObservationOrder.sameInput m next).isSome then m else exposeWith map k next

/-- If the complete pass (including its optional revisit) is a fixed
    point, every remaining iteration has exactly the same input. -/
private theorem fixed (map : DeclMap) (m : AnfModule)
    (eq : m = exposeRound map m (producers m.funcs)) (k : Nat) :
    exposeWith map k m = m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [exposeWith]
    dsimp only
    rw [← eq]
    split
    · rfl
    · split
      · rfl
      · exact ih

/-- The early exit computes exactly the original recurrence, including
    binder IDs, signatures and origins, for any declaration scheduler. -/
theorem exposeWith_succ (map : DeclMap) (m : AnfModule) (k : Nat) :
    exposeWith map (k+1) m =
      let todo := producers m.funcs
      if todo.isEmpty then m else exposeWith map k (exposeRound map m todo) := by
  rw [exposeWith]
  dsimp only
  split
  · rfl
  · split
    · rename_i stop
      obtain ⟨⟨eq⟩,_⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp stop).2
      rw [← eq,fixed map m eq k]
    · rfl

abbrev expose := exposeWith List.map

theorem expose_calls (k : Nat) (m : AnfModule) (f : Nat) (args : List PureVal) (v : PureVal) :
    (∃ i, C m.funcs f args i = some v) ↔
    (∃ i, C (expose k m).funcs f args i = some v) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [expose,exposeWith_succ]
    dsimp only
    split
    · rfl
    · exact (round_calls m _ f args v).trans (ih _)

private theorem expose_entry (k : Nat) (m : AnfModule) : (expose k m).entryFunc = m.entryFunc := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [expose,exposeWith_succ]
    dsimp only
    split
    · rfl
    · exact (ih _).trans (round_entry m _)

theorem expose_sound (k : Nat) (m : AnfModule) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
    (∃ i, evalPureModule i (expose k m) args = some v) := by
  have h := expose_calls k m m.entryFunc args v
  conv at h => rhs; rw [← expose_entry k m]
  exact h

/-- Preserve the closed producer before CPR replaces its case by saved
lanes. Further specialization operates on the existing procedure table. -/
def prepareWith (map : DeclMap) (m : AnfModule) :=
  exposeWith map 6 (simplifyWith map (LoopInvariant.run m))

def prepare := prepareWith List.map

theorem prepare_sound (m : AnfModule) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
    (∃ i, evalPureModule i (prepare m) args = some v) :=
  (LoopInvariant.sound m args v).trans
    ((Specialize.simplify_sound _ limits args v).trans (expose_sound _ _ _ _))

/-- Call arity can leave a saturated tail call inside a lexical join.
Count occurrences, including PAPs, before choosing any targets. Walk
callees first so a chain is charged at its actual residual size. -/
private def liftedPlan (ds : Table) (roots : List Nat) : List (Nat × Inline.Plan) := Id.run do
  let table := ds.toArray
  let graph := table.map (Inline.edges ·.body)
  let mut uses := Array.replicate table.size 0
  for es in graph do
    for f in es do
      if f < uses.size then uses := uses.modify f (· + 1)
  let groups := Inline.components graph
  let mut targets := Array.replicate table.size false
  for group in groups do
    let [f] := group | continue
    if uses[f]! != 1 || roots.contains f || graph[f]!.contains f then continue
    let d := table[f]!
    if d.name.startsWith "_lam_" && Inline.size d.body + d.params.length ≤ 64 then
      targets := targets.set! f true
  return groups.flatten.filterMap fun i => Id.run do
    let refs := graph[i]!
    unless refs.any (fun f => targets[f]?.getD false) do return none
    let escapes := Inline.refs true table[i]!.body
    let direct := refs.filter fun f => targets[f]?.getD false && !escapes.contains f
    if direct.isEmpty then return none
    return some (i,{cost := fun _ f => if direct.contains f then 64 else 0, hot := false})

/-- Inlining a lifted function with branching exits inserts a fresh return
join. A caller scrutinizing that result would now box values just to take
them apart. Run the same case fusion as producer exposure on exactly the
callers in the plan, before flat-array selection and CPR. -/
private def closeLifted (m : AnfModule) (plan : List (Nat × Inline.Plan)) : AnfModule :=
  match plan with
  | [] => m
  | _ :: _ =>
    let selected := VarBits.ofList (plan.map Prod.fst)
    let ds := Inline.sweep m.funcs plan
    {m with funcs := Specialize.simplifyAt ds limits selected.contains}

private theorem closeLifted_calls (m : AnfModule) (plan : List (Nat × Inline.Plan))
    (f : Nat) (args : List PureVal) (v : PureVal) :
    (∃ i, C m.funcs f args i = some v) ↔
    (∃ i, C (closeLifted m plan).funcs f args i = some v) := by
  cases plan with
  | nil => rfl
  | cons p ps =>
    refine (Inline.sweep_sound (p::ps) m.funcs f args v).trans ?_
    let selected := VarBits.ofList ((p::ps).map Prod.fst)
    have ok := Specialize.simplifyAtCorrect (Inline.sweep m.funcs (p::ps)) limits selected.contains
    exact Inline.equivalent (fun n => (Inline.simulation ok n).2.1 f args) v

/-- Retain the inliner's checked renaming, return join, ordinary depth,
aggregate growth and absolute body limits even for single-use workers. -/
def contifyLifted (m : AnfModule) (exports : List Nat) : AnfModule :=
  let plan := liftedPlan m.funcs (m.entryFunc :: exports)
  FlatArrayRep.transform (closeLifted m plan) exports

theorem contifyLifted_sound (m : AnfModule) (exports : List Nat) (f : Nat)
    (args : List PureVal) (v : PureVal) :
    (∃ i, C m.funcs f args i = some v) ↔
    (∃ i, C (contifyLifted m exports).funcs f args i = some v) :=
  (closeLifted_calls m (liftedPlan m.funcs (m.entryFunc :: exports)) f args v).trans
    (FlatArrayRep.sound (closeLifted m (liftedPlan m.funcs (m.entryFunc :: exports))) exports f args v)

/-- The two passes used together before ownership preserve every callable
ordinal, including exports other than the designated entry. The caller
may supply any pure values and observe any terminating result. -/
theorem prepare_contify_calls (m : AnfModule) (exports : List Nat) (f : Nat)
    (args : List PureVal) (v : PureVal) :
    (∃ i, C m.funcs f args i = some v) ↔
    (∃ i, C (contifyLifted (prepare m) exports).funcs f args i = some v) :=
  (LoopInvariant.sound ⟨m.funcs,f⟩ args v).trans
    ((Specialize.simplify_sound ⟨(LoopInvariant.run m).funcs,f⟩ limits args v).trans
      ((expose_calls 6 (simplifyWith List.map (LoopInvariant.run m)) f args v).trans
        (contifyLifted_sound (prepare m) exports f args v)))

private def makesRecord := anyRhs fun
  | .ctorBox 0 (_::_::_) => true
  | _ => false

/-- Expose small producers and consumers together. A producer on one
    edge can supply a known product to any member of a recursive SCC. -/
private def statePlan (ds : Table) : List (Nat × Inline.Plan) := Id.run do
  let graph := (ds.map (Inline.edges ·.body)).toArray
  let table := ds.toArray
  let mut todo : List (Nat × Inline.Plan) := []
  for group in Inline.components graph do
    if group.length == 1 && !graph[group.head!]!.contains group.head! then continue
    let mut component := []
    let mut candidate := false
    for f in group do
      let d := table[f]!
      if !SpecConstr.eligible d then continue
      let helpers := graph[f]!.eraseDups.filter fun g =>
        !group.contains g && table[g]?.any fun callee =>
          SpecConstr.eligible callee && Inline.size callee.body ≤ 64 &&
          (makesRecord callee.body || projectsRecord (callee.params.map Prod.fst) 12 callee.body)
      if makesRecord d.body || helpers.any (fun g => makesRecord table[g]!.body) then
        candidate := true
      let plan : Inline.Plan := {cost := fun _ i => if helpers.contains i then 72 else 0,
                                 hot := true, growth := 240}
      component := (f,plan) :: component
    if candidate then todo := component ++ todo
  return todo

/-- Arguments supplied by the process ABI are data independent of the
    procedure table. In particular argv cannot refer to a worker slot. -/
def processArgs (xs : List PureVal) := ∀ ds, PrivateSlots.All (ds,#[],id) xs

private def stateWorkers? (ready : AnfModule) (targets : List Nat) :
    Option (Specialize.Hybrid.ScopedBundle ready processArgs) :=
  let table := ready.funcs.toArray
  let pick := fun (key : Specialize.Key) => targets.contains key.fn && table[key.fn]?.any fun d =>
    (d.params.zip key.pattern).any fun
      | ((x,_),.box 0 (_::_::_)) => SpecConstr.scrutinizes x d.body
      | _ => false
  if safe : PrivateSlots.dataSafe ready.funcs then
    match hd : ready.funcs[ready.entryFunc]? with
    | none => none
    | some _ => Specialize.Hybrid.buildFor? ready limits pick processArgs
        (fun extra xs hx => PrivateSlots.independentData safe hd extra xs (hx _))
  else none

/-- Specialize only demanded record formals. The hybrid worker proof checks
    both the existing ABI and recursive worker calls. Escaping values are
    materialized by the specializer. Keep the original on any failed check. -/
def unpackState (m : AnfModule) : Specialize.Hybrid.ScopedBundle m processArgs :=
  let original : Specialize.Hybrid.ScopedBundle m processArgs := ⟨m,[],fun _ _ _ => Iff.rfl⟩
  let todo := statePlan m.funcs
  if todo.isEmpty then original else
  let exposed : AnfModule := ⟨Inline.sweep m.funcs todo, m.entryFunc⟩
  let ready := Specialize.simplify (Specialize.simplify exposed limits) limits
  let targets := todo.map Prod.fst
  match stateWorkers? ready targets with
  | none => original
  | some b =>
    ⟨b.out,b.keys,fun xs hx v =>
      Iff.trans (b := ∃ i, evalPureModule i exposed xs = some v)
        (by simpa only [C,exposed] using (Inline.sweep_sound todo m.funcs m.entryFunc xs v))
        ((Specialize.simplify_sound exposed limits xs v).trans
          ((Specialize.simplify_sound _ limits xs v).trans (b.sound xs hx v)))⟩

def pipeline (share : Bool) : VerifiedAnfPass :=
  basic >>> supercompileJoins >>> virtualizePartialEscape >>> SlottedEgglog.pipeline share >>> basic

private def observes (test : RuntimeOp → Bool) := anyRhs fun
  | .runtimeCall op _ => test op
  | _ => false

inductive Sharing where
  | unrestricted | localOnly | blocked

/-- Materialize this once before handing the pass to the parallel row
    editor. Returning a function here can sink the scans into every row. -/
@[noinline] def sharing (m : AnfModule) : Sharing :=
  if m.funcs.any (observes RuntimeOp.observesOwnership ·.body) then .blocked
  else if m.funcs.any (observes RuntimeOp.observesIdentity ·.body) then .localOnly
  else .unrestricted

/-- In the identity case solve only on demand, after earlier rewrites.
    Keep every return and external call opaque. A rejected graph cannot
    authorize sharing. -/
def Sharing.permit (mode : Sharing) (d : AnfFunDecl) : Option (AnfVar → Bool) :=
  match mode with
  | .blocked => none
  | .localOnly =>
    let check := Thunk.mk fun _ =>
      (ObservationFlow.solve? (ObservationGraph.isolated d)).map (·.shells)
    some fun x => check.get.any fun m => m[x]?.getD false
  | .unrestricted => SlottedEgglog.unrestricted true

/-- Calling a known closure directly bypasses the generic word
    conversions in the dispatcher. A pure ANF equality does not
    certify that these calls use the same physical representation. -/
private def directABI (table : Array AnfFunDecl) (Γ : FactCtx) : AnfExp → Bool
  | .letVal _ (.applyN (.var x) xs) _ result => Id.run do
    let some (.knownPap f _ cs) := Γ.lookup x | return false
    let some d := table[f]? | return false
    if d.signature.returns.isSome || result.wide != d.signature.result.wide then return false
    let args := cs.toList ++ xs
    if args.length != d.params.length then return false
    return (d.params.zip args).all fun ((p,_),arg) =>
      match arg with
      | .var v => (d.signature.rep p).wide == (Γ.layout.rep v).wide
      | .scalar w => (d.signature.rep p).wide || w < 0x8000000000000000
  | _ => true

private def basicWithABI (table : Array AnfFunDecl) : VerifiedAnfPass :=
  let checked : Pass.Rule := fun Γ e => if directABI table Γ e then rule Γ e else none
  Pass.build {pre := Pass.repeatRule checked 8, demand := true, discard}

/-- Binding numbers are local. Equal declaration names deliberately
    intersect permissions, so duplicate worker names can only veto a merge. -/
def shellKey (names : Array String) (b : ObservationGraph.Binding) :=
  (names[b.owner]?.getD "", b.name)

attribute [local instance] lexOrd

abbrev ShellIndex := Std.TreeMap (String × Nat) Bool

/-- Keep the shared index outside the per-declaration editor. -/
@[noinline] def shellIndex (middle : AnfModule) : Thunk (Option ShellIndex) :=
  Thunk.mk fun _ => do
    let s ← ObservationFlow.solve? (ObservationGraph.forSharing middle)
    return s.shellsBy (shellKey (middle.funcs.toArray.map (·.name)))

def shellPolicy (index : Thunk (Option ShellIndex)) (d : AnfFunDecl) :
    Option (AnfVar → Bool) :=
  some fun x => index.get.any fun m => m[(d.name,x)]?.getD false

private def beforeSharing (b : VerifiedAnfPass) :=
  b >>> supercompileJoins >>> virtualizePartialEscape

/-- A closed program with no identity operations needs no flow analysis.
    Open clients can compare returned objects. In that case analyze the
    precise table after specialization, and keep every return public.
    Both native and reference paths use this scheduling decision. -/
@[noinline] def plan (map : DeclMap) (m : AnfModule) (closed : Bool) :
    AnfModule × VerifiedAnfPass :=
  let b := basicWithABI m.funcs.toArray
  let first := beforeSharing b
  let mode := sharing m
  match mode, closed with
  | .blocked, _ | .unrestricted, true =>
    (m, first >>> SlottedEgglog.pipelineWith mode.permit >>> b)
  | _, _ =>
    let middle := {m with funcs := map (fun d => {d with body := first.edit d}) m.funcs}
    (middle, SlottedEgglog.pipelineWith (shellPolicy (shellIndex middle)) >>> b)

def run (m : AnfModule) :=
  let (middle,last) := plan List.map (FlatArrayRep.transform m) false
  last.run middle

theorem sound (m : AnfModule) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
    (∃ i, evalPureModule i (run m) args = some v) := by
  apply (FlatArrayRep.sound m [] m.entryFunc args v).trans
  let ready := FlatArrayRep.transform m
  let first := beforeSharing (basicWithABI ready.funcs.toArray)
  unfold run plan
  dsimp only
  split
  · exact VerifiedAnfPass.sound _ _ _ _
  · exact VerifiedAnfPass.sound _ _ _ _
  · exact (first.sound ready args v).trans (VerifiedAnfPass.sound _ _ _ _)

/-- Native RC insertion can surround a raw load with a redundant parent
retain and release. Restrict cancellation to adjacent operations. -/
def rawLoad : Pass.Rule
  | Γ, .dup a (.letVal x (.projField p i) (.dup y (.drop b k)) rep) =>
    if a == p && a == b && x == y && x != a && Γ.layout.rawReads.contains x then
      some ⟨.letVal x (.projField p i) k rep,by
        intro ds ρ js _ n
        have dup (x : Nat) (ρ : PureEnv) (e : AnfExp) :
            E ds ρ js (.dup x e) = later (E ds ρ js e) := by funext i; cases i <;> rfl
        have drop (x : Nat) (ρ : PureEnv) (e : AnfExp) :
            E ds ρ js (.drop x e) = later (E ds ρ js e) := by funext i; cases i <;> rfl
        rw [dup,eLet,eLet]
        apply Rel.left
        apply Rel.both
        apply Rel.seq ((self ds n).2.2.1 _ _)
        intro v
        rw [dup,drop]
        exact ((Pass.refl ds (ρ.bind x v) js k n).left).left⟩
    else none
  | _,_ => none

def rawLoads : VerifiedAnfPass :=
  let sweep := Pass.build {pre := rawLoad}
  ⟨fun d => if d.layout.rawReads.isEmpty then d.body else sweep.edit d,by
    intro d vs len ds
    dsimp only
    split
    · exact fun n => Pass.refl _ _ _ _ n
    · exact sweep.ok d vs len ds⟩

def finishRC (m : AnfModule) (native : Bool) :=
  if native then rawLoads.run m else m

theorem finishRC_sound (m : AnfModule) (native : Bool) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
    (∃ i, evalPureModule i (finishRC m native) args = some v) := by
  cases native
  · rfl
  · exact rawLoads.sound m args v

/-- The live parent keeps its payload and RC across the cancelled pair.
    The RC model represents an unscanned field by a scalar. -/
theorem cancel_live (h : RcHeap) (a n fuel : Nat) (obj : ObjPayload) (w : UInt64)
    (live : h.getCell a = .live (n+1) obj) :
    (do
      let held ← h.dupVal (.ptr a)
      let next ← held.dupVal (.scalar w)
      next.dropVal (fuel+1) (.ptr a)) = .ok h := by
  have ha : a < h.cells.size := by
    by_cases hbad : a < h.cells.size
    · exact hbad
    simp [RcHeap.getCell,hbad] at live
  have read : h.cells[a] = .live (n+1) obj := by simpa [RcHeap.getCell,ha] using live
  have first : h.dupVal (.ptr a) = .ok (h.setCell a (.live (n+2) obj)) := by
    simp [RcHeap.dupVal,live]
  have second : (h.setCell a (.live (n+2) obj)).getCell a = .live (n+2) obj := by
    simp [RcHeap.getCell,RcHeap.setCell,Array.set!,Array.setIfInBounds,ha]
  rw [first]
  change (h.setCell a (.live (n+2) obj)).dropVal (fuel+1) (.ptr a) = .ok h
  rw [RcHeap.dropVal, second]
  simp [RcHeap.setCell,Array.set!,Array.setIfInBounds,ha,← read]

end Sinter.Perceus.Structured
