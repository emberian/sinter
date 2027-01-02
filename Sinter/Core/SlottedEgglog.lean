-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.Supercompile

/-! Forward equality saturation of acyclic ANF spines. Each SSA definition
introduces one e-class. Intern normalized children before their parent,
so the congruence table never needs a global rebuild. Guard boundaries
share proven facts but start fresh tables. No operation moves to a
dominator. The byte index may miss or collide without affecting soundness. -/
set_option autoImplicit false
namespace Sinter.Core.SlottedEgglog
open Perceus Perceus.CallArity Ir.Slab

variable {Γ : FactCtx} {ds : Table} {ρ : PureEnv}

structure SlotPerm where
  bytes : ByteArray
  valid : bytes = ⟨#[0,1]⟩ ∨ bytes = ⟨#[1,0]⟩

def SlotPerm.identity : SlotPerm := ⟨⟨#[0,1]⟩,.inl rfl⟩
def SlotPerm.flip : SlotPerm := ⟨⟨#[1,0]⟩,.inr rfl⟩

def SlotPerm.read (p : SlotPerm) (a b : AnfAtom) (i : Nat) :=
  if p.bytes[i]! == 0 then a else b

theorem SlotPerm.bijective (p : SlotPerm) (a b : AnfAtom) :
    (p.read a b 0 = a ∧ p.read a b 1 = b) ∨ (p.read a b 0 = b ∧ p.read a b 1 = a) := by
  obtain ⟨_,h|h⟩ := p <;> subst h
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

def commutes : AnfPrimOp → Bool
  | .add | .mul | .bitOr | .bitAnd | .bitXor | .eq => true
  | _ => false

def slottedLutSafe : AnfRhs → Bool
  | .atom _ | .ctorBox .. | .mkPap .. => true
  | .prim .div .. | .prim .mod .. | .prim (.fp _) .. => false
  | .prim .. => true
  | _ => false

theorem guarded (a b : AnfAtom) (x i : Nat) :
    slottedLutSafe (.prim .div a b) = false ∧ slottedLutSafe (.prim .mod a b) = false ∧
    slottedLutSafe (.projField x i) = false := ⟨rfl,rfl,rfl⟩

def rank : AnfAtom → Nat
  | .var i => i
  | .scalar _ => 2^64

def instantiate (p : SlotPerm) (op : AnfPrimOp) (a b : AnfAtom) :=
  AnfRhs.prim op (p.read a b 0) (p.read a b 1)

def order (op : AnfPrimOp) (a b : AnfAtom) :=
  if commutes op && rank b < rank a then SlotPerm.flip else SlotPerm.identity

theorem swap_ok (op : AnfPrimOp) (h : commutes op) (x y : UInt64) :
    evalAnfPrim op x y = evalAnfPrim op y x := by
  cases op <;> try contradiction
  all_goals simp only [evalAnfPrim]
  · exact UInt64.add_comm ..
  · exact UInt64.mul_comm ..
  · exact UInt64.and_comm ..
  · exact UInt64.or_comm ..
  · exact UInt64.xor_comm ..
  · simp only [beq_iff_eq]; by_cases e : x = y <;> simp [e,Eq.comm]

theorem instantiate_ok (op : AnfPrimOp) (a b : AnfAtom) :
    R ds ρ (.prim op a b) = R ds ρ (instantiate (order op a b) op a b) := by
  unfold order
  split
  next h =>
    change R ds ρ (.prim op a b) = R ds ρ (.prim op b a)
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [R,evalPureRhs]
      cases evalPureAtom ρ a <;> cases evalPureAtom ρ b <;> try rfl
      case none.some v => cases v <;> rfl
      case some.none v => cases v <;> rfl
      case some.some x y =>
        cases x <;> cases y <;> first | rfl | exact congrArg (fun u => some (PureVal.scalar u)) (swap_ok op (Bool.and_eq_true_iff.mp h).1 _ _)
  · rfl

def symbol : AnfAtom → UInt64
  | .var i => i.toUInt64 * 2
  | .scalar x => (x * 2 + 1 : UInt64) ^^^ (x >>> 31)

def atomMask : AnfAtom → UInt32
  | .var _ => 1
  | .scalar _ => 2

private def vectorKey (seed : UInt64) (xs : List AnfAtom) : CamSummary64 × UInt64 :=
  let bits := xs.foldl (fun h a => (h ^^^ symbol a) * 0x100000001b3) seed
  (.pack 2 (xs.length + 1) (xs.foldl (fun m a => m ||| atomMask a) 4),bits)

/-- A fingerprint only proposes a class. Always compare the exact term. -/
def key : AnfRhs → CamSummary64 × UInt64
  | .prim op a b =>
    let tag := op.ctorIdx.toUInt32 + 2
    let cam := CamSummary64.pack 2 3 ((1 <<< tag) ||| atomMask a ||| atomMask b)
    (cam, (symbol a * 0x9e3779b97f4a7c15 + symbol b) ^^^ cam.word)
  | .atom a => (.pack 1 1 (atomMask a),symbol a)
  | .ctorBox t as => vectorKey (t.toUInt64 * 2) as
  | .mkPap f ar as => vectorKey (f.toUInt64 * 257 + ar.toUInt64) as
  | _ => (.pack 0 0 0,0)

structure Node where
  dst : Nat
  term : AnfRhs

/-- 64 direct-mapped buckets. A bucket stores two little-endian words
and a one-byte (one-based) index into at most 64 exact witnesses. -/
structure Graph where
  packed : ByteArray := ByteArray.empty
  nodes : Array Node := #[]

def bucket (finger : UInt64) := ((finger ^^^ (finger >>> 32)) &&& 63).toNat * 17

def Graph.intern (g : Graph) (x : Nat) (r : AnfRhs) : Graph :=
  let (cam,bits) := key r
  let i := bucket bits
  let buf := if g.packed.isEmpty then (⟨Array.replicate (64*17) 0⟩ : ByteArray) else g.packed
  let buf := baWriteU64LE (baWriteU64LE buf i cam.word) (i+8) bits
  ⟨buf.set! (i+16) (g.nodes.size+1).toUInt8,g.nodes.push ⟨x,r⟩⟩

def Graph.probe (g : Graph) (r : AnfRhs) : Option {n // n ∈ g.nodes ∧ n.term = r} := do
  let (cam,bits) := key r
  let i := bucket bits
  guard (i+16 < g.packed.size && baReadU64LE g.packed i == cam.word &&
    baReadU64LE g.packed (i+8) == bits)
  let k := g.packed[i+16]!.toNat
  guard (k != 0)
  if h : k-1 < g.nodes.size then
    if e : g.nodes[k-1].term = r then
      return ⟨g.nodes[k-1],Array.getElem_mem h,e⟩
    else none
  else none

def Graph.Valid (g : Graph) (ds : Table) (ρ : PureEnv) :=
  ∀ n ∈ g.nodes, ∀ i, evalPureRhs (i+1) ds ρ n.term = ρ.lookup? n.dst

theorem nil_valid (ds : Table) (ρ : PureEnv) : Graph.Valid {} ds ρ := by simp [Graph.Valid]

def clean (g : Graph) (x : Nat) := ∀ n ∈ g.nodes, x ≠ n.dst ∧ x ∉ reads n.term

instance (g : Graph) (x : Nat) : Decidable (clean g x) := by unfold clean; infer_instance

def extend (g : Graph) (x : Nat) (r : AnfRhs) : Graph :=
  if g.nodes.size < 64 ∧ clean g x then
    if slottedLutSafe r ∧ x ∉ reads r then g.intern x r else g
  else {}

private theorem stable {r : AnfRhs} (h : slottedLutSafe r) (i j : Nat) :
    evalPureRhs (i+1) ds ρ r = evalPureRhs (j+1) ds ρ r := by
  cases r <;> first | rfl | contradiction

theorem extend_ok {g : Graph} (h : g.Valid ds ρ) {x i : Nat} {r : AnfRhs} {v : PureVal}
    (ev : R ds ρ r i = some v) : (extend g x r).Valid ds (ρ.bind x v) := by
  unfold extend
  split
  next good =>
    have move {s : AnfRhs} (hs : x ∉ reads s) (k : Nat) :
        evalPureRhs (k+1) ds (ρ.bind x v) s = evalPureRhs (k+1) ds ρ s := by
      have a : Agree (reads s) (ρ.bind x v) ρ := by
        intro y hy
        rw [lookup,ite_eq_right (by rintro rfl; contradiction)]
      exact congrFun (a.rhs ds) _
    have keep : g.Valid ds (ρ.bind x v) := by
      intro n hn k
      obtain ⟨ne,hx⟩ := good.2 n hn
      rw [move hx,h _ hn,lookup,ite_eq_right ne]
    split
    next ok =>
      intro n hn k
      simp only [Graph.intern,Array.mem_push] at hn
      rcases hn with hn|rfl
      · exact keep n hn k
      · cases i with
        | zero => contradiction
        | succ i =>
          dsimp only
          rw [move ok.2,stable ok.1 k i,lookup,ite_eq_left rfl]; exact ev
    · exact keep
  · exact nil_valid _ _

/-- Equality is an additional column of the fact lattice. Store a direct
representative for copies, including those discovered by congruence. -/
def representative (g : Graph) (Γ : FactCtx) (a : AnfAtom) :
    {b : AnfAtom // ∀ {ds ρ}, Γ.Holds ρ → g.Valid ds ρ → evalPureAtom ρ a = evalPureAtom ρ b} :=
  match hv : Supercompile.value Γ a with
  | some u => ⟨.scalar u,fun h _ => Supercompile.value_ok h hv⟩
  | none =>
    match a with
    | .scalar v => ⟨.scalar v,fun _ _ => rfl⟩
    | .var x =>
      match h : g.nodes.find? (fun n => n.dst == x) with
      | some n =>
        match he : n.term with
        | .atom b =>
          let compatible := match b with
            | .scalar _ => !(Γ.layout.rep x).wide
            | .var y => Γ.layout.rep x == Γ.layout.rep y
          if compatible then ⟨b,by
            intro ds ρ _ valid
            have mem := Array.mem_of_find?_eq_some h
            have eq := valid n mem 0
            have same : (n.dst == x) = true := Array.find?_some (p := fun m : Node => m.dst == x) h
            have hx := eq_of_beq same
            rw [he,hx] at eq
            exact eq.symm⟩
          else ⟨.var x,fun _ _ => rfl⟩
        | _ => ⟨.var x,fun _ _ => rfl⟩
      | none => ⟨.var x,fun _ _ => rfl⟩

/-! Scalar identities and unsigned strength reduction. A rewrite that
    removes the scalar type test requires a scalar fact about its operand. -/
theorem powers (x d : UInt64) (k : Nat) (hk : k < 64) (hd : d.toNat = 2^k) :
    evalAnfPrim .mul x d = evalAnfPrim .shl x k.toUInt64 ∧
    evalAnfPrim .div x d = evalAnfPrim .lshr x k.toUInt64 ∧
    evalAnfPrim .mod x d = evalAnfPrim .bitAnd x (d-1) := by
  have pos := Nat.two_pow_pos k
  have nz : d ≠ 0 := by rintro rfl; change 0 = _ at hd; omega
  have shift : (k.toUInt64 &&& 63).toNat % 64 = k := by
    rw [UInt64.toNat_and,show (63 : UInt64).toNat = 2^6-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.toUInt64_eq,UInt64.toNat_ofNat']; omega
  simp only [evalAnfPrim,beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,ite_false]
  refine ⟨UInt64.toNat_inj.mp ?_,UInt64.toNat_inj.mp ?_,UInt64.toNat_inj.mp ?_⟩
  · rw [UInt64.toNat_mul,UInt64.toNat_shiftLeft,shift,Nat.shiftLeft_eq,hd]
  · rw [UInt64.toNat_div,UInt64.toNat_shiftRight,shift,Nat.shiftRight_eq_div_pow,hd]
  · rw [UInt64.toNat_mod,UInt64.toNat_and,UInt64.toNat_sub_of_le _ _
      (by change 1 ≤ d.toNat; omega),hd,show (1 : UInt64).toNat = 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]

def reduce (a : AnfAtom) (op : AnfPrimOp) (d : UInt64) (op' : AnfPrimOp) (c : UInt64)
    (eq : ∀ u, evalAnfPrim op u d = evalAnfPrim op' u c) :
    Pass.RhsEdit Γ (.prim op a (.scalar d)) :=
  ⟨.prim op' a (.scalar c),by
    intro ds ρ _
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [R,evalPureRhs,evalPureAtom.eq_2]
      cases evalPureAtom ρ a with
      | none => rfl
      | some w => cases w <;> first | rfl | simp [eq]⟩

def identity (a : AnfAtom) (op : AnfPrimOp) (d : UInt64) (ha : Γ.scalar a)
    (eq : ∀ u, evalAnfPrim op u d = u) : Pass.RhsEdit Γ (.prim op a (.scalar d)) :=
  ⟨.atom a,by
    intro ds ρ h
    obtain ⟨u,hu⟩ := h.scalar ha
    funext i; cases i <;> simp [R,evalPureRhs,hu,evalPureAtom.eq_2,eq]⟩

def arithmetic (Γ : FactCtx) (a : AnfAtom) (op : AnfPrimOp) (d : UInt64) :
    Option (Pass.RhsEdit Γ (.prim op a (.scalar d))) :=
  if h : Γ.scalar a ∧ ((op = .add ∨ op = .bitOr) ∧ d = 0 ∨ op = .mul ∧ d = 1) then
    some (identity a op d h.1 (by
      intro u; rcases h.2 with ⟨(rfl|rfl),rfl⟩|⟨rfl,rfl⟩ <;> simp [evalAnfPrim]))
  else if h : Γ.scalar a ∧ op = .bitAnd ∧ d = 0 then
    some ⟨.atom (.scalar 0),by
      intro ds ρ hg
      obtain ⟨ha,rfl,rfl⟩ := h
      obtain ⟨_,hu⟩ := hg.scalar ha
      funext i; cases i <;> simp [R,evalPureRhs,hu,evalPureAtom.eq_2,evalAnfPrim]⟩
  else if h : (op = .mask8 ∨ op = .mask16 ∨ op = .mask32) ∧ Γ.scalar a ∧
      GaloisFixpoint.Forward.width (Γ.shape a) ≤ FactCtx.bits op then
    some ⟨.atom a,by
      intro ds ρ hg
      obtain ⟨hop,ha,le⟩ := h
      obtain ⟨v,hv⟩ := hg.scalar ha
      have hv' := hg.abstractAtom a
      rw [hv] at hv'
      unfold FactCtx.shape at le
      rw [GaloisFixpoint.Forward.flow_ok] at le
      have bound : v.toNat < 2^(FactCtx.bits op).toNat :=
        Nat.lt_of_lt_of_le (GaloisFixpoint.Forward.width_ok hv')
          (Nat.pow_le_pow_right (by decide) le)
      have eq : evalAnfPrim op v d = v := by
        apply UInt64.toNat_inj.mp
        rcases hop with rfl|rfl|rfl <;> rw [evalAnfPrim,UInt64.toNat_and] <;>
          exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt bound)
      funext i; cases i <;> simp [R,evalPureRhs,hv,evalPureAtom.eq_2,eq]⟩
  else if op == .mul || op == .div || op == .mod then
    let k := d.toNat.log2
    if h : k < 64 ∧ d.toNat = 2^k then
      let eq := fun u => powers u d k h.1 h.2
      match op with
      | .mul => some (reduce a .mul d .shl k.toUInt64 (fun u => (eq u).1))
      | .div => some (reduce a .div d .lshr k.toUInt64 (fun u => (eq u).2.1))
      | .mod => some (reduce a .mod d .bitAnd (d-1) (fun u => (eq u).2.2))
      | _ => none
    else none
  else none

/-- Each edge proves equality for *every* fuel, including strict failure.
The proof is erased with the subtype. -/
abbrev Merge (g : Graph) (Γ : FactCtx) (r : AnfRhs) :=
  {s : AnfRhs // ∀ {ds ρ}, Γ.Holds ρ → g.Valid ds ρ → R ds ρ r = R ds ρ s}

def unchanged (g : Graph) (Γ : FactCtx) (r : AnfRhs) : Merge g Γ r := ⟨r,fun _ _ => rfl⟩

/-- Preserve the physical lane of each captured variable. A scalar fact
alone cannot describe the storage layout of a raw field. -/
def operands (g : Graph) (Γ : FactCtx) : ∀ as,
    {bs : List AnfAtom // ∀ {ds ρ}, Γ.Holds ρ → g.Valid ds ρ →
        evalPureAtoms ρ as = evalPureAtoms ρ bs}
  | [] => ⟨[],fun _ _ => rfl⟩
  | a::as =>
    let b := representative g Γ a
    let bs := operands g Γ as
    let keep := match a,b.val with
      | .var x,.var y => Γ.layout.rep x == Γ.layout.rep y
      | _,_ => false
    ⟨(if keep then b.val else a)::bs.val,by
      intro ds ρ h hg
      have ha : evalPureAtom ρ a = evalPureAtom ρ (if keep then b.val else a) := by
        split
        · exact b.property h hg
        · rfl
      simp only [evalPureAtoms,bs.property h hg,ha]⟩

def congruence (g : Graph) (Γ : FactCtx) : ∀ r, Merge g Γ r
  | .ctorBox t as =>
    let bs := operands g Γ as
    ⟨.ctorBox t bs.val,by
      intro ds ρ h hg
      funext i; cases i <;> simp only [R,evalPureRhs,bs.property h hg]⟩
  | .mkPap f ar as =>
    let bs := operands g Γ as
    ⟨.mkPap f ar bs.val,by
      intro ds ρ h hg
      funext i; cases i <;> simp only [R,evalPureRhs,bs.property h hg]⟩
  | .prim op a b =>
    let l := representative g Γ a
    let r := representative g Γ b
    ⟨instantiate (order op l.val r.val) op l.val r.val,by
      intro ds ρ h hg
      rw [← instantiate_ok]
      funext i; cases i <;> simp only [R,evalPureRhs,l.property h hg,r.property h hg]⟩
  | .atom a =>
    let u := representative g Γ a
    ⟨.atom u.val,by
      intro ds ρ h hg
      funext i; cases i <;> first | rfl | exact u.property h hg⟩
  | r => unchanged g Γ r

def selfRule (Γ : FactCtx) (op : AnfPrimOp) (a b : AnfAtom) :
    Option (Pass.RhsEdit Γ (.prim op a b)) :=
  if h : a = b ∧ Γ.scalar a ∧ (op = .eq ∨ op = .bitXor ∨ op = .sub64) then
    some ⟨.atom (.scalar (if op = .eq then 1 else 0)),by
      intro ds ρ hg
      obtain ⟨rfl,ha,op⟩ := h
      obtain ⟨v,hv⟩ := hg.scalar ha
      funext i
      rcases op with rfl|rfl|rfl <;> cases i <;> simp [R,evalPureRhs,evalPureAtom.eq_2,hv,evalAnfPrim]⟩
  else none

def algebra (Γ : FactCtx) : ∀ r, Option (Pass.RhsEdit Γ r)
  | .prim op a b =>
    Supercompile.foldPrim Γ op a b <|> selfRule Γ op a b <|>
      match b with
      | .scalar d => arithmetic Γ a op d
      | _ => none
  | _ => none

def saturate (g : Graph) (Γ : FactCtx) : Nat → ∀ r, Merge g Γ r
  | 0,r => unchanged g Γ r
  | n+1,r =>
    let u := congruence g Γ r
    match algebra Γ u.val with
    | some a =>
      let v := saturate g Γ n a.val
      ⟨v.val,fun h hg => (u.property h hg).trans ((a.property h).trans (v.property h hg))⟩
    | none =>
      -- Congruent dictionaries may have collided while interning their
      -- many children. The bounded witness array can recover a missed hit.
      let prior := g.probe u.val <|> (do
        match u.val with
        | .ctorBox .. | .mkPap .. =>
          match he : g.nodes.find? (fun n => decide (n.term = u.val)) with
          | none => none
          | some n => some ⟨n,Array.mem_of_find?_eq_some he,
              of_decide_eq_true (Array.find?_some (p := fun m : Node => decide (m.term = u.val)) he)⟩
        | _ => none)
      match prior with
      | some hit => ⟨.atom (.var hit.val.dst),by
          intro ds ρ h hg
          rw [u.property h hg]
          apply (congrArg (R ds ρ) hit.property.2.symm).trans
          funext i
          cases i with
          | zero => rfl
          | succ i => exact hg _ hit.property.1 i⟩
      | none => u

def extract (g : Graph) (Γ : FactCtx) (r : AnfRhs) : Merge g Γ r :=
  if slottedLutSafe r then saturate g Γ 3 r else unchanged g Γ r

abbrev Region (g : Graph) (Γ : FactCtx) (e : AnfExp) :=
  {b : AnfExp // ∀ {ds ρ js}, Γ.Holds ρ → g.Valid ds ρ → Same (E ds ρ js e) (E ds ρ js b)}

def forget (Γ : FactCtx) (e : AnfExp) (r : Region {} Γ e) : Pass.Tree Γ e :=
  ⟨r.val,none,by
    intro ds ρ σ js h a
    change ρ = σ at a
    subst σ; exact r.property h (nil_valid _ _)⟩

/-- Propagate equality and bit width along a spine. At a fork use
FactCtx's arm refinement and discard the congruence table. -/
def visitWith (share : Option (AnfVar → Bool)) : Nat → ∀ g Γ e, Region g Γ e
  | 0,_,_,e => ⟨e,fun _ _ => Pass.refl _ _ _ _⟩
  | k+1,g,Γ,e =>
    match e with
    | .letVal x r b rep =>
      let aggregate := match r with | .ctorBox .. | .mkPap .. => true | _ => false
      let candidate := if !aggregate || (share.isSome && rep == SlotRep.scannedPtr 0) then
        extract g Γ r else unchanged g Γ r
      -- Pure equality alone cannot authorize a copy across physical ABIs.
      let u := match candidate.val with
        | .atom (.var y) =>
          if Γ.layout.rep y == rep && (!aggregate || share.any fun (allow : AnfVar → Bool) => allow x && allow y)
          then candidate else unchanged g Γ r
        | _ => candidate
      let w := visitWith share k (extend g x u.val) (Γ.bind x (Γ.infer u.val)) b
      ⟨.letVal x u.val w.val rep,by
        intro ds ρ js h hg
        have eq : R ds ρ r = R ds ρ u.val := u.property h hg
        have a : Same (E ds ρ js (.letVal x r b rep)) (E ds ρ js (.letVal x u.val b rep)) := by
          rw [eLet,eLet,eq]
          intro n
          exact (((self ds n).2.2.1 _ _).seq (fun _ => (self ds n).1 _ _ _)).both
        apply a.trans
        apply Pass.letCongr rfl
        intro i v hv
        exact w.property (h.bind _ (h.infer hv)) (extend_ok hg hv)⟩
    | other =>
      let t := Pass.descend {} (fun Δ b => forget Δ b (visitWith share k {} Δ b)) Γ other
      ⟨t.out,fun h _ => t.ok h (Pass.fitsSelf ..)⟩

def unrestricted (share : Bool) : Option (AnfVar → Bool) :=
  if share then some (fun _ => true) else none

def visit (share : Bool) := visitWith (unrestricted share)

def spinesWith (policy : AnfFunDecl → Option (AnfVar → Bool)) : VerifiedAnfPass :=
  ⟨fun d => (visitWith (policy d) (Inline.depth d.body+1) {}
    (({layout := d.layout} : FactCtx).params (d.params.map Prod.fst)) d.body).val,by
      intro d vs hl ds
      exact (visitWith (policy d) _ _ _ _).property ((FactCtx.empty [] d.layout).params
        (ps := d.params.map Prod.fst) (vs := vs) (by simp [hl])) (nil_valid _ _)⟩

def spines (share : Bool) : VerifiedAnfPass := spinesWith (fun _ => unrestricted share)

def pipelineWith (policy : AnfFunDecl → Option (AnfVar → Bool)) : VerifiedAnfPass :=
  spinesWith policy >>> Pass.build {pre := Supercompile.select}

def pipeline (share := false) : VerifiedAnfPass :=
  pipelineWith (fun _ => unrestricted share)

end Sinter.Core.SlottedEgglog
