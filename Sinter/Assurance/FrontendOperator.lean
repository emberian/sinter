/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendArithmetic

/-! Arithmetic in standalone Lean module files. Match the resolved CIC
term against the actual optimized instruction sequence. An accepted
entry simulates every source event and admits all natural inputs. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 500000
namespace Sinter.Assurance.Arithmetic
open Frontend Perceus Erasure
open CicErasureSim (Term CicVal reduce Related evalCicApp evalCic applyArgs)

private def Productive (c : List AnfAtom) (t : Term) :=
  ∀ xs : List Nat, c.length = xs.length →
    ∃ k n, reduce k (xs.map CicVal.nat) t = some (.nat n)

/-- Match one subtree and return the remaining code. The result must
still be available after executing the other operand. -/
private structure Fragment (c : List AnfAtom) (Γ : Names) (code : AnfExp) (t : Term) where
  scope : Names
  atom : AnfAtom
  rest : AnfExp
  extendsScope : Γ ⊆ scope
  scopedAtom : Syntax.atom scope atom = true
  productive : Productive c t
  simulate : ∀ {p : AnfModule} {ρ σ v k}, reduce k σ t = some v →
    Reads p.funcs Γ ρ (c.zip (σ.map BoundaryValue.core)) →
    ∃ τ w, Extends Γ ρ τ ∧ Related p.funcs v w ∧ evalPureAtom τ atom = some w ∧
      ∀ y, Returns p τ rest y → Returns p ρ code y

variable {c : List AnfAtom} {Γ : Names} {code : AnfExp} {l r : Term}

private def variableAt {i : Nat} {a : AnfAtom}
    (slot : c[i]? = some a) (sc : Syntax.atom Γ a = true) :
    Fragment c Γ code (.var i) where
  scope := Γ
  atom := a
  rest := code
  extendsScope := List.Subset.refl _
  scopedAtom := sc
  productive := by
    intro xs len
    have h := (List.getElem?_eq_some_iff.mp slot).choose
    rw [len] at h
    exact ⟨1,xs[i],by simp [reduce,h]⟩
  simulate := by
    intro p ρ σ v k ev reads
    cases k with
    | zero => contradiction
    | succ =>
      rw [reduce] at ev
      have got := zip_get slot (show (σ.map BoundaryValue.core)[i]? = some (.core v) by simp [ev])
      obtain ⟨_,w,rep,read⟩ := reads _ (List.mem_of_getElem? got)
      cases rep with
      | core rel => exact ⟨ρ,w,fun _ _ => rfl,rel,read,fun _ h => h⟩

private def immediate (n : Nat) (small : n < 2^62) : Fragment c Γ code (.nat n) where
  scope := Γ
  atom := .scalar n.toUInt64
  rest := code
  extendsScope := List.Subset.refl _
  scopedAtom := rfl
  productive := fun _ _ => ⟨1,n,rfl⟩
  simulate := by
    intro p ρ σ v k ev _
    cases k with
    | zero => contradiction
    | succ =>
      cases ev
      exact ⟨ρ,_,fun _ _ => rfl,.nat _,by rw [(small_nat small).1]; rfl,fun _ h => h⟩

private def literal (n d : Nat) (rest : AnfExp) (fresh : d ∉ Γ)
    (eq : code = .letVal d (.runtimeCall (.natLiteral n) []) rest) :
    Fragment c Γ code (.nat n) where
  scope := d :: Γ
  atom := .var d
  rest := rest
  extendsScope := List.subset_cons_of_subset _ (List.Subset.refl _)
  scopedAtom := by simp [Syntax.atom]
  productive := fun _ _ => ⟨1,n,rfl⟩
  simulate := by
    intro p ρ σ v k ev _
    cases k with
    | zero => contradiction
    | succ =>
      cases ev
      refine ⟨_,_,fresh_bind fresh _,.nat _,lookup_bind _ _ _,?_⟩
      rw [eq]
      exact let_cont (k := 1) (rhs := .runtimeCall (.natLiteral n) [])
        (fun m h => by cases m <;> first | omega | rfl) _

private theorem operation {σ : List CicVal} {x y i j : Nat} (op : NatArith)
    (hx : reduce i σ l = some (.nat x)) (hy : reduce j σ r = some (.nat y)) :
    ∃ k, reduce k σ (binaryTerm op l r) = some (.nat (op.compute x y)) := by
  let k := max i j + 1
  have a := CicErasureSim.reduce_mono hx (show i ≤ k by unfold k; omega)
  have b := CicErasureSim.reduce_mono hy (show j ≤ k+1 by unfold k; omega)
  have left : reduce (k+1) σ (.app false (.lam false (.lam false (.natPrim op))) l) =
      some (.closure false (.natPrim op) (.nat x::σ)) := by
    rw [reduce]
    simp only [Bool.false_eq_true,↓reduceIte,a]
    rfl
  refine ⟨k+2,?_⟩
  rw [binaryTerm,reduce,left]
  simp only [Bool.false_eq_true,↓reduceIte,b]
  rfl

private def combine (op : NatArith) (left : Fragment c Γ code l)
    (right : Fragment c left.scope left.rest r) (d : Nat) (tail : AnfExp)
    (fresh : d ∉ right.scope)
    (eq : right.rest = .letVal d (.runtimeCall (.numeric op.numOp) [left.atom,right.atom]) tail) :
    Fragment c Γ code (binaryTerm op l r) where
  scope := d::right.scope
  atom := .var d
  rest := tail
  extendsScope := List.subset_cons_of_subset _ (left.extendsScope.trans right.extendsScope)
  scopedAtom := by simp [Syntax.atom]
  productive := by
    intro xs len
    obtain ⟨_,x,hx⟩ := left.productive xs len
    obtain ⟨_,y,hy⟩ := right.productive xs len
    obtain ⟨k,h⟩ := operation op hx hy
    exact ⟨k,_,h⟩
  simulate := by
    intro p ρ σ v k ev reads
    obtain ⟨x,y,_,_,hx,hy,rfl⟩ := op_inv ev
    obtain ⟨ρ₁,_,ex,rx,ax,kx⟩ := left.simulate (p := p) hx reads
    obtain ⟨ρ₂,_,ey,ry,ay,ky⟩ := right.simulate (p := p) hy (reads.lift left.extendsScope ex)
    cases rx; cases ry
    refine ⟨_,_,(ex.trans left.extendsScope ey).trans
      (left.extendsScope.trans right.extendsScope) (fresh_bind fresh _),.nat _,lookup_bind _ _ _,?_⟩
    intro w hw
    apply kx
    apply ky
    rw [eq]
    refine let_cont (k := 1) ?_ _ _ hw
    intro n hn
    cases n with
    | zero => contradiction
    | succ =>
      rw [evalPureRhs,atoms₂ ((ey _ left.scopedAtom).trans ax) ay]
      exact RuntimeOp.numeric_arithmetic op _ _

/-- A let extends the source substitution, while the compiler can
reuse the existing ANF atom for any number of references to it. -/
private def share (value : Fragment c Γ code l)
    (body : Fragment (value.atom::c) value.scope value.rest r) :
    Fragment c Γ code (.app false (.lam false r) l) where
  scope := body.scope
  atom := body.atom
  rest := body.rest
  extendsScope := value.extendsScope.trans body.extendsScope
  scopedAtom := body.scopedAtom
  productive := by
    intro xs len
    obtain ⟨i,x,hx⟩ := value.productive xs len
    obtain ⟨j,y,hy⟩ := body.productive (x::xs) (by simp [len])
    let k := max i j + 1
    have a := CicErasureSim.reduce_mono hx (show i ≤ k by unfold k; omega)
    have b := CicErasureSim.reduce_mono hy (show j ≤ k by unfold k; omega)
    refine ⟨k+1,y,?_⟩
    rw [reduce]
    simp only [Bool.false_eq_true,↓reduceIte,a]
    exact b
  simulate := by
    intro p ρ σ v k ev reads
    obtain ⟨x,_,hx,hy⟩ := beta_inv ev
    obtain ⟨ρ₁,w,ex,rel,read,first⟩ := value.simulate (p := p) hx reads
    obtain ⟨ρ₂,u,ey,ry,ay,second⟩ := body.simulate (p := p) (ρ := ρ₁) hy (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact ⟨value.scopedAtom,w,.core rel,read⟩
      · exact reads.lift value.extendsScope ex z h)
    exact ⟨ρ₂,u,ex.trans value.extendsScope ey,ry,ay,fun y h => first y (second y h)⟩

private def infer (c : List AnfAtom) (Γ : Names) (code : AnfExp) :
    (t : Term) → Option (Fragment c Γ code t)
  | .var i => do
    match slot : c[i]? with
    | none => none
    | some a =>
      if sc : Syntax.atom Γ a = true then some (variableAt slot sc) else none
  | .nat n => do
    if h : n < 2^62 then return immediate n h
    match eq : code with
    | .letVal d (.runtimeCall (.natLiteral v) []) rest (.scannedPtr 0) =>
      if ok : n = v ∧ d ∉ Γ then
        some (literal n d rest ok.2 (by rw [ok.1,eq]))
      else none
    | _ => none
  | .app false (.lam false b) v => do
    let value ← infer c Γ code v
    let body ← infer (value.atom::c) value.scope value.rest b
    return share value body
  | .app false (.app false (.lam false (.lam false (.natPrim op))) l) r => do
    let left ← infer c Γ code l
    let right ← infer c left.scope left.rest r
    match eq : right.rest with
    | .letVal d (.runtimeCall (.numeric num) [a,b]) tail (.scannedPtr 0) =>
      if ok : op.numOp = num ∧ left.atom = a ∧ right.atom = b ∧ d ∉ right.scope then
        some (combine op left right d tail ok.2.2.2 (by rw [eq,ok.1,ok.2.1,ok.2.2.1]))
      else none
    | _ => none
  | _ => none

private def strip : (n : Nat) → (t : Term) →
    Option {u : Term // t = (List.replicate n false).foldr Term.lam u}
  | 0,t => some ⟨t,rfl⟩
  | n+1,.lam false t => do
    let ⟨u,eq⟩ ← strip n t
    return ⟨u,by rw [List.replicate_succ,List.foldr_cons,eq]⟩
  | _,_ => none

variable {E : KEnv} {entry : KName} {t : Term} {m : AnfModule} {d : AnfFunDecl}

/-- The extended evaluator has no rule for a class projection. Follow
strict bindings to detect one in either the value or the body. -/
private def usesProjection : KExpr → Bool
  | .app (.app (.app ..) _) _ => true
  | .letE _ _ v b | .app (.lam _ _ b) v => usesProjection v || usesProjection b
  | _ => false

private theorem math_plain {ρ b v} (ev : MathEval E ρ b v) :
    usesProjection b = false := by
  induction ev <;> simp_all only [usesProjection,Bool.or_self]


private def overloaded (E : KEnv) (entry : KName) :=
  match E.findDecl? entry with
  | some (.defn _ [] _ body none) =>
    match peel (invokeMask E [] body).length body with
    | some b => usesProjection b
    | _ => false
  | _ => false

private theorem not_math (h : overloaded E entry = true) {ps ty body xs v}
    (decl : E.findDecl? entry = some (.defn entry ps ty body none))
    (call : Invoke E [] body xs v) : False := by
  obtain ⟨b,eq,ev⟩ := invoke_body call
  rw [← call.mask_length []] at eq
  unfold overloaded at h
  rw [decl] at h
  cases ps with
  | cons => contradiction
  | nil =>
    simp only [eq,math_plain ev] at h
    contradiction

private def mono (E : KEnv) (entry : KName) : Bool :=
  match CicErasureSim.lookup E entry with
  | .delta [] .. => true
  | _ => false

private theorem levels (h : mono E entry = true) {us f}
    (dec : CicErasureSim.decode E (.const entry us) = .ok f) : us = [] := by
  cases us with
  | nil => rfl
  | cons =>
    change CicErasureSim.resolveAt E (CicErasureSim.lookup E) (E.decls.length+2) entry _ = _ at dec
    rw [CicErasureSim.resolveAt] at dec
    dsimp only at dec
    unfold mono at h
    split at h
    · rename_i _ _ kind
      rw [kind] at dec
      contradiction
    · contradiction

private def args (d : AnfFunDecl) := d.params.map Prod.fst
private def slots (d : AnfFunDecl) := ((args d).map AnfAtom.var).reverse
private def headFn (n : Nat) (t : Term) : CicErasureSim.Source :=
  let ms := List.replicate n false
  ⟨.delta (ms.foldr Term.lam t),ms⟩

private theorem run (f : Fragment (slots d) (args d) d.body t)
    (last : f.rest = .ret f.atom) (atEntry : m.funcs[m.entryFunc]? = some d)
    (nd : (args d).Nodup) (known : mono E entry = true) (kind : overloaded E entry = true)
    (dec : CicErasureSim.decode E (.const entry []) = .ok (headFn d.params.length t)) :
    ∀ e vs, CicSemantics E entry e → Arguments m.funcs e.args vs →
      ∃ w, Represents m.funcs e.reply w ∧ ∃ k, evalPureModule k m vs = some w := by
  intro e vs ev input
  cases ev with
  | math decl call => exact (not_math kind decl call).elim
  | @kernel fuel xs v us fn found len app =>
    obtain rfl := levels known found
    rw [dec] at found
    cases found
    change (List.replicate d.params.length false).length = xs.length at len
    rw [List.length_replicate] at len
    change Arguments m.funcs (runtimeArgs (List.replicate d.params.length false) xs) vs at input
    rw [runtimeArgs,len,live_eq] at input
    unfold evalCicApp evalCic at app
    rw [dec] at app
    obtain ⟨g,head,tail⟩ := Option.bind_eq_some_iff.mp app
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨j,r⟩ := consume (t := t) (σ := []) (i := fuel) len head tail
      rw [List.append_nil] at r
      have count : (args d).length = (xs.map BoundaryValue.core).length := by simp [args,len]
      have reads := argument_reads (ρ := []) input nd count
      rw [context,reverse_zip (by rw [List.length_map,count]),← List.map_reverse (f := BoundaryValue.core)] at reads
      obtain ⟨_,w,_,rep,read,cont⟩ := f.simulate (p := m) r reads
      rw [last] at cont
      obtain ⟨k,hk⟩ := cont _ (Returns.atom read)
      have arity : d.params.length = vs.length := by simpa [args] using count.trans (argument_length input)
      refine ⟨w,.core rep,k,?_⟩
      rw [evalPureModule,atEntry]
      simpa only [args,arity,beq_self_eq_true,↓reduceIte] using hk k (Nat.le_refl _)

private theorem feed {xs σ : List CicVal} {v : CicVal} {k j : Nat} (le : k ≤ j)
    (ev : reduce (k+1) (xs.reverse ++ σ) t = some v) :
    ((reduce (k+1) σ ((List.replicate xs.length false).foldr Term.lam t)).bind
        fun g => applyArgs (j+1) g xs) = some v := by
  induction xs generalizing σ k with
  | nil =>
    rw [List.reverse_nil,List.nil_append] at ev
    change ((reduce (k+1) σ t).bind fun g => some g) = _
    rw [ev]
    rfl
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,List.foldr_cons]
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at ev
    exact ih (σ := x::σ) (Nat.le_refl j) (CicErasureSim.reduce_mono ev (Nat.succ_le_succ le))

def Total (E : KEnv) (entry : KName) (arity : Nat) : Prop :=
  ∀ xs : List Nat, xs.length = arity →
    ∃ n, CicSemantics E entry ⟨xs.map (fun a => .core (.nat a)),.core (.nat n)⟩

private theorem total (f : Fragment (slots d) (args d) d.body t)
    (dec : CicErasureSim.decode E (.const entry []) = .ok (headFn d.params.length t)) :
    Total E entry d.params.length := by
  intro xs len
  obtain ⟨k,n,h⟩ := f.productive xs.reverse (by simp [slots,args,len])
  have app : evalCicApp (k+2) E entry (xs.map CicVal.nat) [] = some (.nat n) := by
    unfold evalCicApp evalCic
    rw [dec]
    have r := CicErasureSim.reduce_mono h (Nat.le_succ k)
    rw [List.map_reverse] at r
    have run := feed (xs := xs.map CicVal.nat) (σ := []) (t := t) (k := k)
      (Nat.le_succ k) (v := .nat n) (by rw [List.append_nil]; exact r)
    rw [List.length_map,len] at run
    exact run
  have mask : (headFn d.params.length t).mask.length = (xs.map CicVal.nat).length := by
    simp [headFn,len]
  have ev := CicSemantics.kernel dec mask app
  change CicSemantics E entry ⟨runtimeArgs (List.replicate d.params.length false)
    (xs.map CicVal.nat),.core (.nat n)⟩ at ev
  rw [runtimeArgs,show d.params.length = (xs.map CicVal.nat).length by simp [len],
    live_eq,List.map_map] at ev
  exact ⟨n,ev⟩

/-- The checker consumes the compiled body once, left to right. The
same compiler equation pins both the pure module and the RC table. -/
structure Checked (E : KEnv) (entry : KName) (m rc : AnfModule) where
  arity : Nat
  exactArity : (m.funcs[m.entryFunc]?.map fun w => w.params.length) = some arity
  wf : PureWf m
  proof : Realized E entry m rc
  total : Total E entry arity
  ownership : ∀ {xs v k}, evalPureModule k m xs = some v → ∃ r h, Owned rc xs v r h

private def finish {rc : AnfModule}
    (compiled : compileKernelToAnf E entry = .ok (m,rc))
    (atEntry : m.funcs[m.entryFunc]? = some d)
    (known : mono E entry = true) (kind : overloaded E entry = true)
    (dec : CicErasureSim.decode E (.const entry []) = .ok (headFn d.params.length t)) :
    Option (Checked E entry m rc) := do
  let f ← infer (slots d) (args d) d.body t
  match h : f.rest with
  | .ret a =>
    if hit : a = f.atom then
      have last : f.rest = .ret f.atom := by rw [h,hit]
      if ok : bodies m = true ∧ m.funcs.all scalarDecl = true ∧ RcSound.accepted m = true then
        have scope := (scoped_iff compiled).mpr ⟨(List.getElem?_eq_some_iff.mp atEntry).choose,ok.1⟩
        have info := parameters compiled
        return ⟨d.params.length,by rw [atEntry]; rfl,⟨scope,ok.2.1⟩,
          ⟨scope,info.1,run f last atEntry (info.2 d (List.mem_of_getElem? atEntry)) known kind dec⟩,
          total f dec,by rw [info.1]; exact fun ev => owned_of_checked ok.2.2 ev⟩
      else none
    else none
  | _ => none

def check {rc : AnfModule}
    (compiled : compileKernelToAnf E entry = .ok (m,rc)) :
    Option (Checked E entry m rc) := do
  if head : mono E entry = true ∧ overloaded E entry = true then
    match atEntry : m.funcs[m.entryFunc]? with
    | none => none
    | some d =>
      match dec : CicErasureSim.decode E (.const entry []) with
      | .ok ⟨.delta b,ms⟩ => do
        if len : ms = List.replicate d.params.length false then
          let ⟨u,eq⟩ ← strip d.params.length b
          finish (t := u) compiled atEntry head.1 head.2 (by rw [dec,eq,len]; rfl)
        else none
      | _ => none
  else none

end Sinter.Assurance.Arithmetic
