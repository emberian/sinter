-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.PassCombinators

set_option autoImplicit false
namespace Sinter.Core
open Perceus Perceus.CallArity

/-- A representation is an isomorphism onto its valid slot vectors.
    Values outside the source shape need not have an encoding. -/
structure RepIso (α : Type) where
  box : α → PureVal
  width : Nat
  pack : α → List PureVal
  unpack : List PureVal → Option α
  size : ∀ x, (pack x).length = width
  cancel : ∀ x, unpack (pack x) = some x

namespace RepIso
variable {α β : Type}

theorem injective (r : RepIso α) {a b : α} (h : r.pack a = r.pack b) : a = b :=
  Option.some.inj (by rw [← r.cancel a,← r.cancel b,h])

def slot : RepIso PureVal :=
  ⟨id,1,fun v => [v],List.head?,fun _ => rfl,fun _ => rfl⟩

def unit : RepIso Unit :=
  ⟨fun _ => .scalar 0,0,fun _ => [],fun _ => some (),fun _ => rfl,fun _ => rfl⟩

def prod (a : RepIso α) (b : RepIso β) : RepIso (α × β) where
  box p := .ctor 0 [a.box p.1,b.box p.2]
  width := a.width + b.width
  pack p := a.pack p.1 ++ b.pack p.2
  unpack ws := do return (← a.unpack (ws.take a.width),← b.unpack (ws.drop a.width))
  size := by intro; simp [a.size,b.size]
  cancel := by
    intro p
    simp only [← a.size p.1,List.take_left,List.drop_left,a.cancel,b.cancel]; rfl

def map (a : RepIso α) (f : α → β) (g : β → α) (inv : ∀ b, f (g b) = b) : RepIso β where
  box x := a.box (g x)
  width := a.width
  pack x := a.pack (g x)
  unpack ws := (a.unpack ws).map f
  size _ := a.size _
  cancel := by intro; simp [a.cancel,inv]

def mprod (a : RepIso α) (b : RepIso β) : RepIso (MProd α β) :=
  (a.prod b).map (fun p => ⟨p.1,p.2⟩) (fun p => (p.fst,p.snd)) (by intro p; cases p; rfl)

def pad (n : Nat) (ws : List PureVal) := ws ++ List.replicate (n-ws.length) (.scalar 0)

def tagged (a : RepIso α) (b : RepIso β) (l : α → PureVal) (r : β → PureVal) :
    RepIso (Sum α β) where
  box := Sum.elim l r
  width := max a.width b.width + 1
  pack
    | .inl x => .scalar 0 :: pad (max a.width b.width) (a.pack x)
    | .inr y => .scalar 1 :: pad (max a.width b.width) (b.pack y)
  unpack
    | .scalar 0 :: ws => (a.unpack (ws.take a.width)).map .inl
    | .scalar 1 :: ws => (b.unpack (ws.take b.width)).map .inr
    | _ => none
  size := by intro x; cases x <;> simp [pad,a.size,b.size] <;> omega
  cancel := by
    intro x
    cases x with
    | inl x => simp [pad,← a.size x,a.cancel]
    | inr y => simp [pad,← b.size y,b.cancel]

def sum (a : RepIso α) (b : RepIso β) :=
  tagged a b (fun x => .ctor 0 [a.box x]) (fun y => .ctor 1 [b.box y])

def option (a : RepIso α) : RepIso (Option α) :=
  (tagged unit a (fun _ => .scalar 0) (fun y => .ctor 1 [a.box y])).map
    (Sum.elim (fun _ => none) some) (fun | none => .inl () | some x => .inr x)
    (by intro x; cases x <;> rfl)

def except (a : RepIso α) (b : RepIso β) : RepIso (Except α β) :=
  (a.sum b).map (Sum.elim .error .ok) (fun | .error x => .inl x | .ok y => .inr y)
    (by intro x; cases x <;> rfl)

def step (a : RepIso α) : RepIso (ForInStep α) :=
  (a.sum a).map (Sum.elim .done .yield) (fun | .done x => .inl x | .yield y => .inr y)
    (by intro x; cases x <;> rfl)

abbrev Fields (n : Nat) := {xs : List PureVal // xs.length = n}
def ctor (t : UInt16) (n : Nat) : RepIso (Fields n) where
  box xs := .ctor t xs.val
  width := n
  pack := Subtype.val
  unpack xs := if h : xs.length = n then some ⟨xs,h⟩ else none
  size xs := xs.property
  cancel := by intro x; simp [x.property]

/-- A protocol relates only reachable calls. Arbitrary malformed target
    jumps are never assumed equivalent to well-formed source jumps. -/
def Protocol (r : RepIso α) (ds : Table) (j : Nat) (js ks : Stack) :=
  ∀ a, Same (J ds js j [r.box a]) (J ds ks j (r.pack a))

/-- The worker can call itself under another suspension. Each such use
    consumes one step of the observer before invoking the induction hypothesis. -/
theorem factorJoin (r : RepIso α) {ds : Table} {j x : Nat} {ps : Vars}
    {ρ : PureEnv} {js : Stack} {b w e u : AnfExp} (width : ps.length = r.width)
    (worker : ∀ n ls rs,
      (∀ a, Rel n (later (J ds ls j [r.box a])) (later (J ds rs j (r.pack a)))) →
      ∀ a, Rel n (E ds (ρ.bind x (r.box a)) ls b)
        (E ds (ρ.bindMany ps (r.pack a)) rs w))
    (entry : ∀ ls rs, r.Protocol ds j ls rs → Same (E ds ρ ls e) (E ds ρ rs u)) :
    Same (E ds ρ js (.jp j [x] b e)) (E ds ρ js (.jp j ps w u)) := by
  let ls := PureJp.mk j [x] ρ b :: js
  let rs := PureJp.mk j ps ρ w :: js
  have calls (n) : ∀ a, Rel n (J ds ls j [r.box a]) (J ds rs j (r.pack a)) := by
    induction n with
    | zero => exact fun _ => Rel.zero ..
    | succ n ih =>
      intro a
      simp only [J,ls,rs,findJ,List.find?,beq_self_eq_true,r.size,width,ite_true,List.length_cons]
      exact worker (n+1) ls rs (fun y => (ih y).step) a
  rw [eJp,eJp]
  exact fun n => (entry ls rs (fun a k => calls k a) n).both

/-- A function worker receives exactly the slots described by the same
    morphism. Source and target tables can differ, e.g. after appending
    workers. The simulation premise is indexed by the original call fuel. -/
theorem factorFunction (r : RepIso α) {ds os : Table} {f g x : Nat} {mode : BorrowMode}
    {d w : AnfFunDecl} (old : ds[f]? = some d) (new : os[g]? = some w)
    (one : d.params = [(x,mode)]) (width : w.params.length = r.width)
    (body : ∀ n, (∀ a, Rel n (later (C ds f [r.box a])) (later (C os g (r.pack a)))) →
      ∀ a, Rel n (E ds (PureEnv.bind [] x (r.box a)) [] d.body)
        (E os (PureEnv.bindMany [] (w.params.map Prod.fst) (r.pack a)) [] w.body)) :
    ∀ a, Same (C ds f [r.box a]) (C os g (r.pack a)) := by
  intro a n
  induction n generalizing a with
  | zero => exact Rel.zero ..
  | succ n ih =>
    unfold C evalPureModule
    simp only [old,new,one,width,r.size,List.length_cons,beq_self_eq_true,ite_true]
    exact body (n+1) (fun y => (ih y).step) a

/-- A successful packing has the same operand failures as construction.
    Producers may prepend a tag, pass fields directly or pad unused slots. -/
structure Packing (r : RepIso α) (t : UInt16) (as : List AnfAtom) where
  args : List AnfAtom
  ok : ∀ ρ, (evalPureAtoms ρ as = none ∧ evalPureAtoms ρ args = none) ∨
    ∃ a, (evalPureAtoms ρ as).map (.ctor t) = some (r.box a) ∧
      evalPureAtoms ρ args = some (r.pack a)

def policy (r : RepIso α) (j : Nat) : Policy :=
  ⟨[],fun ds _ _ ls rs => r.Protocol ds j ls rs,fun h _ => h⟩

/-- Adapt constructor-producing tail positions. The enclosing region
    traversal handles all intervening lets and branches. -/
def producer (r : RepIso α) (j : Nat) (pack : ∀ t as, Option (Packing r t as))
    (zero : Option {a : α // r.box a = .scalar 0 ∧ r.pack a = [.scalar 0,.scalar 0]})
    (s : Vars) (k : Nat) (e : AnfExp) : Option (Piece (r.policy j) s k e) :=
  match e with
  | .letVal y (.ctorBox t as) (.jmp i [.var z]) rep =>
    if h : i = j ∧ z = y then do
      let p ← pack t as
      return ⟨.jmp j p.args,{free := fv as ++ fv p.args,hit := true},by
        intro ds n ρ σ js ks hp _ hr
        obtain ⟨rfl,rfl⟩ := h
        have ha : Agree (fv as ++ fv p.args) ρ σ := hr.1
        rw [eJmp,← ha.r.atoms]
        rcases p.ok ρ with ⟨h1,h2⟩|⟨a,h1,h2⟩
        · have fail : E ds ρ js (.letVal z (.ctorBox t as) (.jmp i [.var z]) rep) = now none := by
            rw [eLet]; funext m; cases m with
            | zero => rfl
            | succ m => cases m <;> simp [later,seqR,R,evalPureRhs,h1,now]
          rw [fail,h2]; exact (Rel.const _ _).right
        · have val (l) : evalPureRhs (l+1) ds ρ (.ctorBox t as) = some (r.box a) := h1
          rw [constantLet val,eJmp,h2]
          simp only [evalPureAtoms,evalPureAtom,lookup,ite_true,Option.elim]
          exact (hp a n).both.left⟩
    else none
  | .jmp i [.scalar 0] =>
    if h : i = j then do
      let a ← zero
      return ⟨.jmp j [.scalar 0,.scalar 0],{hit := true},by
        intro ds n ρ σ js ks hp _ _
        subst i
        rw [eJmp,eJmp]
        have ha := hp a.val n
        rw [a.property.1,a.property.2] at ha
        exact ha.both⟩
    else none
  | _ => none

/-- Region construction computes the worker and its proof together.
    An unconverted edge would violate the calling convention. -/
def specialize (r : RepIso α) (j x : Nat) (ps : Vars) (b w e : AnfExp)
    (width : ps.length = r.width)
    (worker : ∀ ds (ρ : PureEnv) ls rs a, Same (E ds (ρ.bind x (r.box a)) ls b)
      (E ds (ρ.bindMany ps (r.pack a)) rs w))
    (pack : ∀ t as, Option (Packing r t as))
    (zero : Option {a : α // r.box a = .scalar 0 ∧ r.pack a = [.scalar 0,.scalar 0]} := none)
    (Γ : FactCtx := {}) : Option (Pass.Edit Γ (.jp j [x] b e)) := do
  let p ← walk {root := r.producer j pack zero} [] 0 e
  if h : p.info.edges = [] ∧ p.info.exits.isEmpty = true ∧ p.info.hit = true then
    return ⟨.jp j ps w p.out,by
      intro ds ρ js _
      apply r.factorJoin width (fun n ls rs _ a => worker ds ρ ls rs a n)
      intro ls rs hp n
      apply p.ok hp (by simp [Bound])
      refine ⟨fun _ _ => rfl,by simp [Edges,h.1],?_⟩
      rw [List.isEmpty_iff.mp h.2.1]; trivial⟩
  else none

/-- Isolate an arm whose body neither uses a discarded binder nor jumps
    through a possibly changed calling convention. -/
structure Arm (dead : Vars) (e : AnfExp) where
  body : AnfExp
  ok : ∀ ds ρ σ js ks, (∀ y, y ∉ dead → ρ.lookup? y = σ.lookup? y) →
    Same (E ds ρ js e) (E ds σ ks body)

def isolate (dead : Vars) (e : AnfExp) : Option (Arm dead e) := do
  let a ← walk (p := flat) {} [] 0 e
  if h : a.info.edges = [] ∧ a.info.exits.isEmpty = true ∧ ∀ x ∈ a.info.free, x ∉ dead then
    return ⟨a.out,by
      intro ds ρ σ js ks eq n
      apply a.ok trivial (by simp [Bound])
      refine ⟨fun _ hx => eq _ (h.2.2 _ hx),by simp [Edges,h.1],?_⟩
      rw [List.isEmpty_iff.mp h.2.1]; trivial⟩
  else none

theorem agreeFields {x : Nat} {ps : Vars} {vs : List PureVal} (len : ps.length = vs.length)
    (ρ : PureEnv) (v : PureVal) (y : Nat) (hy : y ∉ [x]) :
    ((ρ.bind x v).bindMany ps vs).lookup? y = (ρ.bindMany ps vs).lookup? y := by
  by_cases he : y ∈ ps
  · obtain ⟨_,a,b⟩ := inside (ρ.bind x v) ρ len y he
    exact a.trans b.symm
  rw [outside _ _ _ _ he,outside _ _ _ _ he,lookup,ite_eq_right (by grind)]

def fields (t : UInt16) (n : Nat) (u : UInt16) (as : List AnfAtom) :
    Option (Packing (ctor t n) u as) :=
  if h : u = t ∧ as.length = n then
    some ⟨as,by
      intro ρ
      obtain ⟨rfl,rfl⟩ := h
      cases he : evalPureAtoms ρ as with
      | none => exact .inl ⟨rfl,rfl⟩
      | some vs => exact .inr ⟨⟨vs,(evalLength he).symm⟩,rfl,rfl⟩⟩
  else none

end RepIso
end Sinter.Core

namespace Sinter.Core.RepIso
open Perceus Perceus.CallArity

/-- The unary constructors of small sums share a payload lane. -/
def unaryPack {α : Type} (r : RepIso α) (f : PureVal → α) (t : UInt16) (tag : UInt64)
    (box : ∀ v, r.box (f v) = .ctor t [v]) (slots : ∀ v, r.pack (f v) = [.scalar tag,v])
    (a : AnfAtom) : Packing r t [a] :=
  ⟨[.scalar tag,a],by
    intro ρ
    cases h : evalPureAtom ρ a with
    | none => exact .inl (by simp [evalPureAtoms,h,evalPureAtom.eq_2])
    | some v => exact .inr ⟨f v,by simp [evalPureAtoms,h,box],by
        simp [evalPureAtoms,h,evalPureAtom.eq_2,slots]⟩⟩

abbrev maybe := option slot
abbrev either := except slot slot

def optionPack : ∀ t as, Option (Packing maybe t as)
  | 1, [a] => some (unaryPack maybe some 1 1 (fun _ => rfl) (fun _ => rfl) a)
  | _, _ => none

def sumPack : ∀ t as, Option (Packing either t as)
  | 0, [a] => some (unaryPack either Except.error 0 0 (fun _ => rfl) (fun _ => rfl) a)
  | 1, [a] => some (unaryPack either Except.ok 1 1 (fun _ => rfl) (fun _ => rfl) a)
  | _, _ => none

/-- Both parameter lists have the form [tag,payload]. The worker keeps
    the existing SSA identifiers and introduces no fresh layout entries. -/
theorem dispatch {ds : Table} {x y : Nat} (ne : x ≠ y) (ρ : PureEnv) (js : Stack)
    (tag : UInt64) (v : PureVal) (l r : AnfExp) :
    E ds ((ρ.bind x (.scalar tag)).bind y v) js (.ifScalar (.var x) r l) =
      later (E ds ((ρ.bind x (.scalar tag)).bind y v) js (if tag != 0 then r else l)) := by
  simp [eIf,evalPureAtom,lookup,Ne.symm ne]

end Sinter.Core.RepIso

namespace Sinter.Core.RepIso
open Perceus

/-- EStateM stores the state on *both* arms. Its tag order is the
    opposite of Except's. No intermediate product is present on the heap. -/
def estate {ε σ α : Type} (err : RepIso ε) (state : RepIso σ) (val : RepIso α) :
    RepIso (EStateM.Result ε σ α) :=
  (tagged (val.prod state) (err.prod state)
    (fun p => .ctor 0 [val.box p.1,state.box p.2])
    (fun p => .ctor 1 [err.box p.1,state.box p.2])).map
    (Sum.elim (fun p => .ok p.1 p.2) (fun p => .error p.1 p.2))
    (fun | .ok a s => .inl (a,s) | .error e s => .inr (e,s))
    (by intro r; cases r <;> rfl)

abbrev stateExcept := except slot (prod slot slot)
abbrev stateOption := option (prod slot slot)
abbrev stateResult := estate slot slot slot

theorem state_arms (x s : PureVal) :
    stateResult.pack (.ok x s) = [.scalar 0,x,s] ∧
    stateResult.pack (.error x s) = [.scalar 1,x,s] ∧
    stateExcept.pack (.ok (x,s)) = [.scalar 1,x,s] ∧
    stateExcept.pack (.error x) = [.scalar 0,x,.scalar 0] ∧
    stateOption.pack (some (x,s)) = [.scalar 1,x,s] ∧
    stateOption.pack none = [.scalar 0,.scalar 0,.scalar 0] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Expand a proved constructor representation inside a payload.
    The suffix starts after exactly the inserted fields. -/
def splice {δ : Type} (r : RepIso δ) {β : Type} (before : List β)
    (fields : List β) (after : List β) : Option (List β) :=
  if fields.length == r.width then some (before ++ fields ++ after) else none

theorem splice_cancel {δ : Type} (r : RepIso δ) (xs ys : List PureVal) (a : δ) :
    (r.splice xs (r.pack a) ys).bind (fun vs =>
      r.unpack ((vs.drop xs.length).take r.width)) = some a := by
  simp only [splice,r.size,beq_self_eq_true,ite_true,Option.bind_some,List.append_assoc,
    List.drop_left]
  rw [← r.size a,List.take_left,r.cancel]

end Sinter.Core.RepIso
