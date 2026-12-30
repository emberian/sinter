-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.PassCombinators
import Sinter.Perceus.Inline

/-! Turn a recursive producer loop into a lexical join, then share a
closed case across iterations. The first guard stays before the producer. -/
set_option autoImplicit false
namespace Sinter.Core.LoopInvariant
open Perceus Perceus.CallArity

variable {ds os : Table} {n f j : Nat} {ρ σ : PureEnv} {js ks : Stack}

-- A procedure starts with exactly its parameters. On re-entry these
-- parameters shadow the entire old environment of the new header.
def EqualEnv (ρ σ : PureEnv) := ∀ x, ρ.lookup? x = σ.lookup? x

theorem EqualEnv.more (h : EqualEnv ρ σ) {ps : Vars} {vs : List PureVal}
    (hl : ps.length = vs.length) : EqualEnv (ρ.bindMany ps vs) (σ.bindMany ps vs) := by
  intro i
  exact Agree.more (xs := [i]) (fun x _ => h x) hl i (by simp)

def Back (ds os : Table) (n f : Nat) (ks : Stack) :=
  ∀ vs, Rel n (later (C ds f vs)) (later (J os ks 0 vs))

abbrev Redirect (f : Nat) (e : AnfExp) :=
  {out : AnfExp // ∀ {ds os n ρ σ ks}, Inline.World ds os n → Back ds os n f ks →
    EqualEnv ρ σ → Rel n (E ds ρ [] e) (E os σ ks out)}

structure Arms (f : Nat) (as : List AnfAlt) (d : Option AnfExp) where
  alts : List AnfAlt
  other : Option AnfExp
  ok : ∀ {ds os n ρ σ ks}, Inline.World ds os n → Back ds os n f ks →
    EqualEnv ρ σ → ∀ v, Rel n (branches ds ρ [] v as d) (branches os σ ks v alts other)

def arms (f : Nat) (go : ∀ e, Option (Redirect f e)) : ∀ as d, Option (Arms f as d)
  | [],none => some ⟨[],none,by intro _ _ _ _ _ _ _ _ _ _; exact Rel.const _ _⟩
  | [],some e => do
    let u ← go e
    return ⟨[],some u.val,by intro ds os n ρ σ ks w h a _; exact u.property w h a⟩
  | .mk t sc ps b :: as,d => do
    let u ← go b
    let r ← arms f go as d
    return ⟨.mk t sc ps u.val :: r.alts,r.other,by
      intro ds os n ρ σ ks w h a v
      have rest := r.ok w h a v
      unfold branches at rest ⊢
      cases sc <;> cases v <;> simp only [findMatchingPureAlt] <;> try exact rest
      · rename_i tag vs
        by_cases he : (tag == t && ps.length == vs.length) = true
        · simp only [he,ite_true]
          exact u.property w h (a.more (eq_of_beq (Bool.and_eq_true_iff.mp he).2))
        · simp only [he]; exact rest
      · rename_i tag
        by_cases he : (tag == t.toUInt64 && ps.isEmpty) = true
        · simp only [he,ite_true]; exact u.property w h a
        · simp only [he]; exact rest⟩

def redirect (f : Nat) : Nat → ∀ e, Option (Redirect f e)
  | 0,_ => none
  | _+1,.ret a => some ⟨.ret a,by
      intro ds os n ρ σ ks w h a'
      rw [eRet,eRet,Agree.atom (a := a) (fun x _ => a' x)]
      exact (Rel.const _ _).both⟩
  | _+1,.tailCall g as =>
    if hg : g = f then some ⟨.jmp 0 as,by
      intro ds os n ρ σ ks w h a
      rw [eTail,eJmp,Agree.atoms (as := as) (fun x _ => a x),hg]
      cases evalPureAtoms σ as with
      | none => exact (Rel.const _ _).both
      | some vs => exact h vs⟩
    else some ⟨.tailCall g as,by
      intro ds os n ρ σ ks w h a
      rw [eTail,eTail,Agree.atoms (as := as) (fun x _ => a x)]
      cases evalPureAtoms σ as with
      | none => exact (Rel.const _ _).both
      | some vs => exact w.2 g vs⟩
  | k+1,.letVal x r b rep => do
    let u ← redirect f k b
    return ⟨.letVal x r u.val rep,by
      intro ds os n ρ σ ks w h a
      rw [eLet,eLet,Agree.rhs (r := r) (fun x _ => a x) ds]
      exact ((w.1 _ _).seq (fun v => u.property w h (a.more (ps := [x]) (vs := [v]) rfl))).both⟩
  | k+1,.ifScalar c l r => do
    let u ← redirect f k l
    let v ← redirect f k r
    return ⟨.ifScalar c u.val v.val,by
      intro ds os n ρ σ ks w h a
      exact (Rel.test (Agree.atom (fun x _ => a x)) (u.property w h a)
        (v.property w h a)).weaken (Nat.le_succ _)⟩
  | k+1,.cases x as d => do
    let u ← arms f (redirect f k) as d
    return ⟨.cases x u.alts u.other,by
      intro ds os n ρ σ ks w h a
      rw [eCases,eCases,a x]
      exact (Rel.option _ (u.ok w h a)).both⟩
  | _+1,_ => none

def loop (ps : Vars) (body : AnfExp) := AnfExp.jp 0 ps body (.jmp 0 (ps.map .var))

theorem enter {d : AnfFunDecl} {vs : List PureVal} (hd : ds[f]? = some d)
    (u : Redirect f d.body) (ps : Vars) (hp : d.params.map Prod.fst = ps)
    (nd : ps.Nodup) (len : ps.length = vs.length) (w : Inline.World ds os n) :
    let env := PureEnv.bindMany [] ps vs
    Rel n (E ds env [] d.body) (E os env [] (loop ps u.val)) := by
  intro env
  let dst : Stack := [⟨0,ps,env,u.val⟩]
  have ar : d.params.length = ps.length := by rw [← hp,List.length_map]
  have envEq (ws : List PureVal) (hl : ps.length = ws.length) :
      EqualEnv (PureEnv.bindMany [] ps ws) (env.bindMany ps ws) := by
    intro x
    by_cases hx : x ∈ ps
    · obtain ⟨_,a,b⟩ := inside [] env hl x hx
      exact a.trans b.symm
    simp only [env,outside _ _ _ x hx]
  have back (m : Nat) (le : m ≤ n) : Back ds os m f dst := by
    induction m with
    | zero => exact fun _ => Rel.zero ..
    | succ m ih =>
      intro ws
      apply Rel.step
      unfold C evalPureModule
      simp only [hd,hp,ar,J,findJ,dst,List.find?,beq_self_eq_true]
      by_cases hl : ps.length = ws.length
      · simp only [hl,beq_self_eq_true,ite_true]
        exact u.property (w.down (by omega)) (ih (by omega)) (envEq ws hl)
      · simp [hl]; exact Rel.const _ _
  unfold loop
  rw [eJp,eJmp,readParams _ nd len]
  simp only [Option.elim,J,findJ,List.find?,beq_self_eq_true,len,ite_true]
  exact (u.property w (back n (Nat.le_refl _)) (envEq vs len)).right.right

/-- Only exact self tail calls become back edges. Other recursive calls
still go through the normal procedure table, including dynamic calls. -/
def header (pick : Nat → AnfFunDecl → Bool) (i : Nat) (d : AnfFunDecl) : AnfFunDecl :=
    if pick i d && (d.params.map Prod.fst).Nodup then
      match redirect i (Inline.depth d.body + 1) d.body with
      | some u => {d with body := loop (d.params.map Prod.fst) u.val}
      | none => d
    else d

def headers (ds : Table) (pick : Nat → AnfFunDecl → Bool) : Table :=
  ds.zipIdx.map fun (d,i) => header pick i d

theorem headers_ok (ds : Table) (pick : Nat → AnfFunDecl → Bool) :
    Inline.Correct ds (headers ds pick) := by
  intro n w b f vs
  unfold C evalPureModule
  have atIndex : (headers ds pick)[f]? = ds[f]?.map (header pick f) := by
    simp only [headers,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add]
    cases ds[f]? <;> rfl
  rw [atIndex]
  cases hd : ds[f]? with
  | none => exact Rel.const _ _
  | some d =>
    simp only [Option.map_some,header]
    by_cases h : (pick f d && (d.params.map Prod.fst).Nodup) = true
    · rw [ite_eq_left h]
      cases redirect f (Inline.depth d.body + 1) d.body with
      | none =>
        by_cases len : d.params.length = vs.length
        · simp [len]; exact b _ _ _
        · simp [len]; exact Rel.const _ _
      | some u =>
        by_cases len : d.params.length = vs.length
        · simp [len]
          exact enter hd u _ rfl (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)
            (vs := vs) (by simp [len]) w
        · simp [len]; exact Rel.const _ _
    · rw [ite_eq_right h]
      by_cases len : d.params.length = vs.length
      · simp [len]; exact b _ _ _
      · simp [len]; exact Rel.const _ _

-- Reuse an evaluated RHS. Success at one fuel forces the same value
-- at every successful fuel, and at all sufficiently large fuels.
theorem skipLet {r : AnfRhs} {v : PureVal} {k x : Nat} {e : AnfExp} {rep : SlotRep} {b : Run}
    (hv : R ds ρ r k = some v) (t : Rel n (E ds (ρ.bind x v) js e) b) :
    Rel n (E ds ρ js (.letVal x r e rep)) b := by
  rw [eLet]
  have stable := ((self ds (k+1)).2.2.1 ρ r).1 k (by omega) v hv
  apply Rel.left
  constructor
  · intro m hm y hy
    obtain ⟨z,hz,hb⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨a,ha⟩ := ((self ds n).2.2.1 ρ r).1 m hm z hz
    obtain ⟨l,hl⟩ := stable
    have eq := (ha (max a l) (by omega)).symm.trans (hl _ (by omega))
    cases eq
    exact t.1 m hm y hb
  · intro m hm y hy
    obtain ⟨a,ha⟩ := stable
    obtain ⟨l,hl⟩ := t.2 m hm y hy
    exact ⟨max a l, fun i hi => Option.bind_eq_some_iff.mpr ⟨v,ha _ (by omega),hl _ (by omega)⟩⟩

structure Header where
  c : Nat
  test : AnfRhs
  done : AnfAtom
  b : Nat
  lit : AnfRhs
  p : Nat
  call : AnfRhs
  tag : UInt16
  fields : Vars
  cr : SlotRep
  br : SlotRep
  pr : SlotRep

namespace Header
variable (a : Header) {ps : Vars}

def guardBody (step : AnfExp) :=
  AnfExp.letVal a.c a.test (.ifScalar (.var a.c) (.ret a.done) step) a.cr

def setup (step : AnfExp) :=
  AnfExp.letVal a.b a.lit (.letVal a.p a.call (.cases a.p [.mk a.tag false a.fields step] none) a.pr) a.br

def extra := a.b :: a.p :: a.fields

def safe (ps : Vars) := reads a.lit = [] ∧ (∀ x ∈ reads a.call, x = a.b) ∧
  a.c ∉ ps ∧ a.c ∉ reads a.test ∧ (∀ x ∈ a.extra, x ∉ ps ∧ x ≠ a.c ∧ x ∉ reads a.test ∧ x ∉ av a.done)

instance (ps : Vars) : Decidable (a.safe ps) := by unfold safe; infer_instance

variable {a} {vs ws : List PureVal} {lit : PureVal}

def cache (a : Header) (ρ : PureEnv) (lit : PureVal) (vs : List PureVal) :=
  ((ρ.bind a.b lit).bind a.p (.ctor a.tag vs)).bindMany a.fields vs

theorem cached (h : a.safe ps) (σ : PureEnv) (v t : PureVal) (args : List PureVal)
    (hl : ps.length = ws.length) (len : a.fields.length = vs.length) (lit : PureVal) :
    let saved := a.cache ((σ.bindMany ps args).bind a.c t) lit vs
    let old := σ.bindMany ps ws
    let new := saved.bindMany ps ws
    Agree (reads a.test) old new ∧ Agree (av a.done) (old.bind a.c v) (new.bind a.c v) ∧
    EqualEnv (a.cache (old.bind a.c v) lit vs) (new.bind a.c v) := by
  intro saved old new
  have same (x : Nat) (hx : x ∉ a.extra) (ne : x ≠ a.c) : old.lookup? x = new.lookup? x := by
    by_cases hp : x ∈ ps
    · obtain ⟨_,u,w⟩ := inside σ saved hl x hp
      exact u.trans w.symm
    simp only [extra,List.mem_cons,not_or] at hx
    simp [new,old,saved,cache,outside _ _ _ _ hp,outside _ _ _ _ hx.2.2,
      lookup,Ne.symm hx.1,Ne.symm hx.2.1,Ne.symm ne]
  have ext (x : Nat) (hx : x ∉ a.extra) :
      (old.bind a.c v).lookup? x = (new.bind a.c v).lookup? x := by
    by_cases ne : x = a.c
    · simp [ne,lookup]
    simp [lookup,Ne.symm ne,same x hx ne]
  refine ⟨fun x hx => same x (fun e => (h.2.2.2.2 x e).2.2.1 hx) ?_,
    fun x hx => ext x (fun e => (h.2.2.2.2 x e).2.2.2 hx),?_⟩
  · exact fun eq => h.2.2.2.1 (by subst x; assumption)
  intro x
  by_cases he : x ∈ a.extra
  · obtain ⟨hp,ne,_⟩ := h.2.2.2.2 x he
    rw [lookup,ite_eq_right (Ne.symm ne),show new.lookup? x = saved.lookup? x from outside _ _ _ _ hp]
    unfold saved cache
    by_cases hf : x ∈ a.fields
    · obtain ⟨_,l,r⟩ := inside (((old.bind a.c v).bind a.b lit).bind a.p (.ctor a.tag vs))
        ((((σ.bindMany ps args).bind a.c t).bind a.b lit).bind a.p (.ctor a.tag vs)) len x hf
      exact l.trans r.symm
    simp only [extra,List.mem_cons] at he
    simp only [outside _ _ _ _ hf,lookup]; grind
  · have hx := he
    simp only [extra,List.mem_cons,not_or] at hx
    simp only [cache,outside _ _ _ _ hx.2.2,lookup,ite_eq_right (Ne.symm hx.1),ite_eq_right (Ne.symm hx.2.1)]
    simpa only [lookup] using ext x he

variable {step : AnfExp}

def shared (a : Header) (j : Nat) (ps : Vars) (step : AnfExp) :=
  a.guardBody (a.setup (.jp j ps (a.guardBody step) (.jmp j (ps.map .var))))

theorem resume (h : a.safe ps) (nd : ps.Nodup)
    (u : Piece flat [] 0 step) (he : ∀ i ∈ u.info.edges, i = j) (hx : u.info.exits = [])
    (args : List PureVal) (hl : ps.length = args.length) (len : a.fields.length = vs.length)
    {i k m : Nat}
    (test : R ds (ρ.bindMany ps args) a.test i = some (.scalar 0))
    (first : R ds ((ρ.bindMany ps args).bind a.c (.scalar 0)) a.lit k = some lit)
    (hit : R ds (((ρ.bindMany ps args).bind a.c (.scalar 0)).bind a.b lit) a.call m =
      some (.ctor a.tag vs)) :
    let saved := a.cache ((ρ.bindMany ps args).bind a.c (.scalar 0)) lit vs
    let src := PureJp.mk j ps ρ (a.guardBody (a.setup step)) :: js
    Same (E ds saved src step)
      (E ds saved ks (.jp j ps (a.guardBody u.out) (.jmp j (ps.map .var)))) := by
  intro saved src
  let dst := PureJp.mk j ps saved (a.guardBody u.out) :: ks
  have ready {l : Nat} {τ υ : PureEnv} (eq : EqualEnv τ υ)
      (back : Edges ds l src dst u.info.edges) :
      Rel l (E ds τ src step) (E ds υ dst u.out) :=
    u.ok trivial (by simp [Bound]) ⟨fun x _ => eq x,back,by rw [hx]; trivial⟩
  have edges (l : Nat) : Edges ds l src dst u.info.edges := by
    induction l with
    | zero => exact fun _ _ _ => Rel.zero ..
    | succ l ih =>
      intro q hq ws
      rw [he q hq]
      apply Rel.step
      simp only [J,findJ,src,dst,List.find?,beq_self_eq_true]
      split
      next size =>
        have agree := fun v => cached h ρ v (.scalar 0) args (eq_of_beq size) len lit
        unfold guardBody
        rw [eLet,eLet,← (agree (.scalar 0)).1.rhs ds]
        apply Rel.both
        apply Rel.seq ((self ds l).2.2.1 _ _)
        intro v
        apply Rel.weaken (n := l+1) _ (Nat.le_succ _)
        apply Rel.test (by simp [evalPureAtom,lookup])
        · rw [eRet,eRet,(agree v).2.1.atom]
          exact (Rel.const _ _).both
        · have fl (τ : PureEnv) : R ds τ a.lit k = some lit := by
            rw [Agree.rhs (r := a.lit) (ρ := τ) (σ := ((ρ.bindMany ps args).bind a.c (.scalar 0)))
              (by simp [h.1,Agree]) ds]; exact first
          have ok (τ : PureEnv) : R ds (τ.bind a.b lit) a.call m = some (.ctor a.tag vs) := by
            have eq : Agree (reads a.call) (τ.bind a.b lit)
                (((ρ.bindMany ps args).bind a.c (.scalar 0)).bind a.b lit) :=
              fun x hx => by rw [h.2.1 x hx]; simp [lookup]
            rw [eq.rhs ds]; exact hit
          unfold setup
          apply skipLet (fl _)
          apply skipLet (ok _)
          simp only [eCases,lookup,ite_true,Option.elim,branches,findMatchingPureAlt,len,
            beq_self_eq_true,Bool.and_self]
          exact (ready (agree v).2.2 ih).left
      · exact Rel.const _ _
  have read : evalPureAtoms saved (ps.map .var) = some args := by
    have eq : Agree (fv (ps.map .var)) saved (ρ.bindMany ps args) := by
      rw [fvVars]
      intro x hx
      have he' : x ∉ a.extra := fun e => (h.2.2.2.2 x e).1 hx
      have ne : x ≠ a.c := by grind [safe]
      simp only [extra,List.mem_cons,not_or] at he'
      simp [saved,cache,outside _ _ _ _ he'.2.2,lookup,Ne.symm he'.1,Ne.symm he'.2.1,Ne.symm ne]
    exact eq.atoms.trans (readParams ρ nd hl)
  have agree := cached h ρ (.scalar 0) (.scalar 0) args hl len lit
  intro l
  rw [eJp,eJmp,read]
  simp only [Option.elim,J,findJ,List.find?,beq_self_eq_true,hl,ite_true]
  apply Rel.right
  apply Rel.right
  apply Rel.symm
  unfold guardBody
  apply skipLet ((congrFun (agree.1.rhs ds).symm i).trans test)
  simp only [eIf,evalPureAtom,lookup,ite_true,bne_self_eq_false,Bool.false_eq_true,ite_false]
  exact (ready agree.2.2 (edges l)).symm.left

def lift (Γ : FactCtx) (a : Header) (j : Nat) (ps : Vars) (step : AnfExp) (args : List AnfAtom) :
    Option (Pass.Edit Γ (.jp j ps (a.guardBody (a.setup step)) (.jmp j args))) := do
  let u ← walk (p := flat) {} [] 0 step
  if h : a.safe ps ∧ ps.Nodup ∧ (∀ i ∈ u.info.edges, i = j) ∧ u.info.exits = [] then
    guard (!u.info.edges.isEmpty)
    return ⟨.jp j ps (a.shared j ps u.out) (.jmp j args),by
      intro ds ρ js _
      rw [eJp,eJp,eJmp,eJmp]
      suffices sim : ∀ xs, ps.length = xs.length →
          Same (E ds (ρ.bindMany ps xs) (⟨j,ps,ρ,a.guardBody (a.setup step)⟩::js)
              (a.guardBody (a.setup step)))
            (E ds (ρ.bindMany ps xs) (⟨j,ps,ρ,a.shared j ps u.out⟩::js)
              (a.shared j ps u.out)) by
        intro n
        apply Rel.both
        apply Rel.both
        apply Rel.option
        intro xs
        simp only [J,findJ,List.find?,beq_self_eq_true]
        split
        next len => exact sim xs (eq_of_beq len) n
        · exact Rel.const _ _
      intro xs len
      unfold shared guardBody
      apply Pass.letCongr rfl
      intro i w hw
      rw [eIf,eIf]
      simp only [evalPureAtom,lookup,ite_true]
      cases w <;> try exact fun _ => (Rel.const _ _).both
      rename_i c
      by_cases zero : c = 0
      · subst c
        simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
        suffices proof : Same _ _ from fun n => (proof n).both
        unfold setup
        apply Pass.letCongr rfl
        intro k lit first
        apply Pass.letCongr rfl
        intro m obj hit
        rw [eCases,eCases]
        simp only [lookup,ite_true,Option.elim,branches]
        cases obj <;> simp only [findMatchingPureAlt] <;> try exact fun _ => (Rel.const _ _).both
        rename_i tag vs
        by_cases matchTag : (tag == a.tag && a.fields.length == vs.length) = true
        · simp only [ite_eq_left matchTag]
          obtain ⟨ht,hl⟩ := Bool.and_eq_true_iff.mp matchTag
          cases eq_of_beq ht
          intro n
          exact (resume h.1 h.2.1 u h.2.2.1 h.2.2.2 xs len (eq_of_beq hl) hw first hit n).both
        · simp only [ite_eq_right matchTag]
          exact fun _ => (Rel.const _ _).both
      · simp only [bne_iff_ne.mpr zero,ite_true,eRet]
        exact fun _ => (Rel.const _ _).both.both⟩
  else none

end Header

/-- Sharing object identity requires effect freedom through the complete
call graph. A missing callee, an indirect call or a stateful primitive
stops the transformation. -/
private def pureRegion (table : Array AnfFunDecl) :
    Nat → AnfExp → StateT (List Nat) Option Unit
  | 0,_ => failure
  | n+1,e => do
    let go := pureRegion table n
    let visit := fun (i : Nat) => do
      unless (← get).contains i do
        let some d := table[i]? | failure
        modify (i :: ·)
        go d.body
    match e with
    | .ret .. | .jmp .. => pure ()
    | .tailCall f _ => visit f
    | .jp _ _ l r | .ifScalar _ l r => go l *> go r
    | .cases _ as d =>
      for .mk _ _ _ b in as do go b
      if let some b := d then go b
    | .letVal _ r b _ =>
      match r with
      | .directCall f _ => visit f
      | .runtimeCall (.numeric _) _ | .runtimeCall (.literal _) []
      | .runtimeCall (.bytes .get) _ | .atom .. | .prim .. | .ctorBox ..
      | .projField .. | .arrayLen .. | .arrayGet .. => pure ()
      | _ => failure
      go b
    | _ => failure

private def candidate : AnfExp → Bool
  | .letVal _ (.runtimeCall (.numeric .eq) _)
      (.ifScalar _ (.ret _) (.letVal _ (.runtimeCall (.literal _) [])
        (.letVal _ (.directCall ..) (.cases _ [.mk _ false _ _] none) _) _)) _ => true
  | .jp _ _ b (.jmp ..) => candidate b
  | _ => false

def rule : Pass.Rule
  | Γ,.jp j ps (.letVal c test (.ifScalar (.var y) (.ret done)
      (.letVal b lit (.letVal p call (.cases x [.mk tag false fs step] none) pr) br)) cr)
      (.jmp i args) =>
    if h : c = y ∧ p = x ∧ i = j then by
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact Header.lift Γ ⟨_,test,done,b,lit,_,call,tag,fs,cr,br,pr⟩ _ ps step args
    else none
  | _,_ => none

def eligible (table : Array AnfFunDecl) (d : AnfFunDecl) :=
  candidate d.body && ((pureRegion table 256 d.body).run []).isSome

def hoist (table : Array AnfFunDecl) : VerifiedAnfPass :=
  ⟨fun d => if eligible table d then (Pass.build {pre := rule}).edit d else d.body,by
    intro d vs len ds
    dsimp only
    split
    · exact (Pass.build {pre := rule}).ok d vs len ds
    · exact fun n => Pass.refl _ _ _ _ n⟩

def pick (table : Array AnfFunDecl) : Nat → AnfFunDecl → Bool :=
  fun f d => eligible table d && (Inline.edges d.body).contains f

def run (m : AnfModule) :=
  -- Materialize the declaration index before partially applying the predicate.
  let table := m.funcs.toArray
  (hoist table).run {m with funcs := headers m.funcs (pick table)}

theorem sound (m : AnfModule) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
    (∃ i, evalPureModule i (run m) args = some v) :=
  (Inline.equivalent (fun n => (Inline.simulation (headers_ok m.funcs (pick m.funcs.toArray)) n).2.1
    m.entryFunc args) v).trans ((hoist _).sound _ args v)

end Sinter.Core.LoopInvariant
