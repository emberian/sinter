-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.Supercompile

/-! Modal demand, slab credits and delayed allocation. The demand tables
follow Aurora.Core.ModesAndGrades. Credit is a separate physical resource:
a borrow never entitles its holder to recycle the borrowed cell. -/
set_option autoImplicit false
namespace Sinter.Core
open Perceus Perceus.CallArity

namespace FIPGrade

def mul : FIPGrade → FIPGrade → FIPGrade
  | .zero,_ | _,.zero => .zero
  | .lin,x | .linExact,x | .uniq,x => x
  | .omega,.lin | .omega,.omega => .omega
  | _,_ => .bot

instance : Add FIPGrade := ⟨add⟩
instance : Mul FIPGrade := ⟨mul⟩

def supplies (s d : FIPGrade) := s == d || match s,d with
  | .uniq,.bot => false
  | .uniq,_ | .omega,.lin | .omega,.zero | .linExact,.lin => true
  | _,_ => false

def skewLe (a b : FIPGrade) := a == .bot || supplies a b

theorem add_assoc (a b c : FIPGrade) : a + b + c = a + (b + c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem add_comm (a b : FIPGrade) : a + b = b + a := by cases a <;> cases b <;> rfl

theorem units (a : FIPGrade) : zero + a = a ∧ a + zero = a ∧ lin * a = a ∧
    skewLe a (a * lin) ∧ zero * a = zero ∧ a * zero = zero := by cases a <;> decide

theorem mul_skew_assoc (a b c : FIPGrade) : skewLe (a * b * c) (a * (b * c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_not_assoc : omega * uniq * omega ≠ omega * (uniq * omega) := by decide

theorem skew_distrib (a b c : FIPGrade) :
    skewLe ((a+b)*c) (a*c+b*c) ∧ skewLe (a*(b+c)) (a*b+a*c) := by
  cases a <;> cases b <;> cases c <;> exact ⟨rfl,rfl⟩

theorem uniqueness_linearity_opposite :
    supplies omega lin ∧ supplies uniq omega ∧ ¬ supplies omega uniq ∧ ¬ supplies omega linExact := by
  decide

theorem closure_lock (q : FIPGrade) : q * uniq = bot ↔ q = omega ∨ q = bot := by cases q <;> decide
theorem exact_closure_lock (q : FIPGrade) : q * linExact = bot ↔ q = omega ∨ q = bot := by
  cases q <;> decide
end FIPGrade

inductive AuroraMode where
  | L | K | M0 | G
  deriving DecidableEq, BEq

namespace AuroraMode
def rank : AuroraMode → Nat
  | .L | .K => 0
  | .M0 => 1
  | .G => 2

def modeLe (a b : AuroraMode) := decide (a.rank ≤ b.rank)
def CanFlowRuntime (a b : AuroraMode) := a != .G || b == .G

theorem adjoints : modeLe .L .K ∧ modeLe .K .L := by decide
theorem trans {a b c : AuroraMode} (h : modeLe a b) (g : modeLe b c) : modeLe a c :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true h) (of_decide_eq_true g))
theorem ghost_no_downward_flow (m : AuroraMode) (h : m ≠ .G) : CanFlowRuntime .G m = false := by
  cases m <;> first | rfl | contradiction
end AuroraMode

inductive SysDPolarity where
  | pos | neg | need | coneed
  deriving DecidableEq

def SysDPolarity.calDual : SysDPolarity → SysDPolarity
  | .pos => .neg
  | .neg => .pos
  | .need => .coneed
  | .coneed => .need

theorem SysDPolarity.calDual_involutive (p : SysDPolarity) : p.calDual.calDual = p := by
  cases p <;> rfl

abbrev SlabClass := Fin 9
def slabBytes (c : SlabClass) := 16 * 2 ^ c.val

/-- Eight-byte header followed by the payload words. Oversize objects use
a separate allocation path and cannot consume a 4096-byte credit. -/
def slabClass (fields : Nat) : Option SlabClass :=
  let i := fields.log2
  if h : i < 9 then some ⟨i,h⟩ else none

theorem slab_fits {n : Nat} {c : SlabClass} (h : slabClass n = some c) :
    8 * (n+1) ≤ slabBytes c := by
  simp only [slabClass] at h
  split at h <;> try contradiction
  cases h
  have b := Nat.lt_log2_self (n := n)
  simp only [slabBytes,Nat.pow_succ] at *
  omega

/-- A packed lane per size class. Refuse saturation instead of silently
wrapping or issuing a spurious credit. -/
structure CreditVec where
  data : ByteArray
  size : data.size = 9

namespace CreditVec
def empty : CreditVec := ⟨⟨Array.replicate 9 0⟩,rfl⟩
def get (v : CreditVec) (c : SlabClass) := v.data[c.val]!.toNat
def put (v : CreditVec) (c : SlabClass) (n : Nat) : CreditVec :=
  ⟨v.data.set! c.val n.toUInt8,by simp [v.size]⟩

theorem get_empty (c : SlabClass) : empty.get c = 0 := by
  obtain ⟨i,h⟩ := c
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem get_put (v : CreditVec) (c i : SlabClass) (n : Nat) (h : n < 256) :
    (v.put c n).get i = if i = c then n else v.get i := by
  simp only [get,put,ByteArray.getElem!_set! _ _ _ _ (by rw [v.size]; exact c.isLt)]
  split
  next he =>
    have : i = c := Fin.ext (by omega)
    simp [this,Nat.mod_eq_of_lt h]
  next he =>
    rw [ite_eq_right (by rintro rfl; contradiction)]

def meet (a b : CreditVec) : CreditVec :=
  (List.finRange 9).foldl (fun v i => v.put i (min (a.get i) (b.get i))) a

theorem get_meet (a b : CreditVec) (c : SlabClass) :
    (a.meet b).get c = min (a.get c) (b.get c) := by
  have fold (is : List SlabClass) (s : CreditVec) :
      (is.foldl (fun v i => v.put i (min (a.get i) (b.get i))) s).get c =
        if c ∈ is then min (a.get c) (b.get c) else s.get c := by
    induction is generalizing s with
    | nil => simp
    | cons i is ih =>
      have h : min (a.get i) (b.get i) < 256 :=
        Nat.lt_of_le_of_lt (Nat.min_le_left ..) (UInt8.toNat_lt _)
      rw [List.foldl_cons,ih,get_put _ _ _ _ h]
      simp only [List.mem_cons]; grind
  simp [meet,fold]
end CreditVec

structure Resource where
  grade : FIPGrade
  credits : CreditVec

def Resource.release (s : Resource) (c : SlabClass) : Option CreditVec :=
  if s.grade = .uniq ∧ s.credits.get c < 255 then
    some (s.credits.put c (s.credits.get c + 1))
  else none

theorem Resource.release_unique {s : Resource} {c : SlabClass} {v : CreditVec}
    (h : s.release c = some v) : s.grade = .uniq ∧ v.get c = s.credits.get c + 1 := by
  unfold release at h
  split at h <;> try contradiction
  next ok =>
    cases h
    exact ⟨ok.1,by rw [CreditVec.get_put _ _ _ _ (by omega),ite_eq_left rfl]⟩

inductive FipBlame where
  | closureCapture (var : Nat)
  | creditDeficit (sizeClass : SlabClass) (branchTag : Option UInt16)
  | oversized (fields : Nat)
  | unknownCost (dst : Nat)
  | overflow (sizeClass : SlabClass)
  deriving DecidableEq, Repr

structure FipCertificate where
  credits : CreditVec
  blame : Option FipBlame := none

def FipCertificate.isFip (a : FipCertificate) := a.blame.isNone

namespace FipModal

/-- Branches are tails. Each loop body is an independent obligation
at zero balance, so no prefix credit can pay on every iteration. -/
inductive Cost where
  | done
  | reject (why : FipBlame)
  | release (q : FIPGrade) (c : SlabClass) (k : Cost)
  | spend (c : SlabClass) (tag : Option UInt16) (k : Cost)
  | choice (l r : Cost)
  | header (body entry : Cost)

def scan (s : CreditVec) : Cost → FipCertificate
  | .done => ⟨s,none⟩
  | .reject why => ⟨s,some why⟩
  | .release q c k =>
    match (Resource.mk q s).release c with
    | some v => scan v k
    | none => ⟨s,some (.overflow c)⟩
  | .spend c t k =>
    if s.get c = 0 then ⟨s,some (.creditDeficit c t)⟩
    else scan (s.put c (s.get c - 1)) k
  | .choice a b =>
    let l := scan s a
    let r := scan s b
    ⟨l.credits.meet r.credits,l.blame <|> r.blame⟩
  | .header a b =>
    let l := scan .empty a
    let r := scan s b
    ⟨.empty,r.blame <|> l.blame⟩

/-- Reference accounting with unbounded naturals, independent of the
storage format. A deficit at any prefix violates the judgment. -/
def Funded (s : SlabClass → Nat) : Cost → Prop
  | .done => True
  | .reject _ => False
  | .release q c k => q = .uniq ∧ Funded (fun i => if i = c then s c + 1 else s i) k
  | .spend c _ k => 0 < s c ∧ Funded (fun i => if i = c then s c - 1 else s i) k
  | .choice a b => Funded s a ∧ Funded s b
  | .header a b => Funded (fun _ => 0) a ∧ Funded s b

theorem funded (p : Cost) (s : CreditVec) (h : (scan s p).isFip) : Funded s.get p := by
  simp only [FipCertificate.isFip,Option.isNone_iff_eq_none] at h
  induction p generalizing s with
  | done => trivial
  | reject => contradiction
  | release q c k ih =>
    by_cases ok : q = .uniq ∧ s.get c < 255 <;> simp only [scan,Resource.release,ok,ite_false] at h <;> try contradiction
    · obtain ⟨rfl,lt⟩ := ok
      rw [Funded]
      refine ⟨rfl,?_⟩
      have eq : (s.put c (s.get c + 1)).get =
          fun i => if i = c then s.get c + 1 else s.get i :=
        funext fun i => CreditVec.get_put _ _ _ _ (by omega)
      rw [← eq]; exact ih _ h
  | spend c t k ih =>
    rw [scan] at h
    split at h <;> try contradiction
    next ne =>
      rw [Funded]
      refine ⟨Nat.pos_of_ne_zero ne,?_⟩
      have lt : s.get c < 256 := UInt8.toNat_lt _
      have eq : (s.put c (s.get c - 1)).get =
          fun i => if i = c then s.get c - 1 else s.get i :=
        funext fun i => CreditVec.get_put _ _ _ _ (by omega)
      rw [← eq]; exact ih _ h
  | choice a b l r =>
    simp [scan] at h
    exact ⟨l _ h.1,r _ h.2⟩
  | header a b l r =>
    simp [scan] at h
    rw [Funded,← show CreditVec.empty.get = fun _ => 0 from funext CreditVec.get_empty]
    exact ⟨l _ h.2,r _ h.1⟩

/-- Count releases and allocations of one class on a finite prefix.
A header may be entered any number of times. Even a prefix that stops
inside a branch or part way through a loop must be paid for. -/
inductive Prefix (i : SlabClass) : Cost → Nat → Nat → Prop
  | stop {p} : Prefix i p 0 0
  | release {q c k r a} : Prefix i k r a →
      Prefix i (.release q c k) (r + if i = c then 1 else 0) a
  | spend {c t k r a} : Prefix i k r a →
      Prefix i (.spend c t k) r (a + if i = c then 1 else 0)
  | left {l b r a} : Prefix i l r a → Prefix i (.choice l b) r a
  | right {l b r a} : Prefix i b r a → Prefix i (.choice l b) r a
  | enter {b e r a} : Prefix i e r a → Prefix i (.header b e) r a
  | again {b e r a u v} : Prefix i (.header b e) r a → Prefix i b u v →
      Prefix i (.header b e) (r + u) (a + v)

theorem Prefix.bound {i : SlabClass} {p : Cost} {r a : Nat} (path : Prefix i p r a)
    {s : SlabClass → Nat} (ok : Funded s p) : a ≤ s i + r := by
  induction path generalizing s with
  | stop => omega
  | release _ ih =>
    rw [Funded] at ok
    have := ih ok.2
    split <;> simp_all <;> omega
  | spend _ ih =>
    rw [Funded] at ok
    have := ih ok.2
    split <;> simp_all <;> omega
  | left _ ih => exact ih ok.1
  | right _ ih | enter _ ih => exact ih ok.2
  | again _ _ ih loop =>
    have := ih ok
    have free := loop ok.1
    omega

abbrev Tag := Option UInt16

def allocate (n : Nat) (t : Tag) (k : Cost) : Cost :=
  match slabClass n with
  | none => .reject (.oversized n)
  | some c => .spend c t k

def locked (supply : FIPGrade) := FIPGrade.omega * supply == .bot

theorem locked_iff (q : FIPGrade) :
    locked q = true ↔ q = .uniq ∨ q = .linExact ∨ q = .bot := by cases q <;> decide

/-- Only supplied unique names are eligible. Reading a name for an
alias, argument, or stored field consumes eligibility conservatively. -/
def step (us : Vars) (t : Tag) (x : Nat) (r : AnfRhs) (k : Cost) : Cost :=
  match r with
  | .ctorBox _ fs | .reuseCtor _ _ fs => allocate fs.length t k
  | .mkPap _ _ cap =>
    match (fv cap).find? (fun i => locked (if us.contains i then .uniq else .omega)) with
    | some i => .reject (.closureCapture i)
    | none => allocate (cap.length + 1) t k
  -- Legalized CPR returns and saved-lane reads have no aggregate shell.
  | .returnFields .. | .readResult .. | .atom _ | .prim .. | .projField ..
  | .arrayLen _ | .arrayGet .. => k
  | _ => .reject (.unknownCost x)

def credit (eligible : Bool) (n : Nat) (k : Cost) :=
  match eligible,slabClass n with
  | true,some c => Cost.release .uniq c k
  | _,_ => k

mutual
def costs (us : Vars) (t : Tag) : AnfExp → Cost
  | .ret _ | .jmp .. => .done
  | .tailCall i _ => .reject (.unknownCost i)
  | .letVal x r b _ => step us t x r (costs (minus us (x :: reads r)) t b)
  | .ifScalar a l r =>
    let u := minus us (av a)
    .choice (costs u (some 1) l) (costs u (some 0) r)
  | .cases x as d => alternatives us x as (match d with | none => none | some e => some (costs (us.erase x) t e))
  | .jp _ _ b e =>
    -- A captured cell is still live when the entry jumps to the header.
    let free := us.filter fun x => !expMentionsVar x b
    .header (costs [] t b) (costs free t e)
  | .reset tok x n ys b =>
    credit (us.contains x && !expMentionsVar x b && n == ys.length) n
      (costs (minus us (tok::x::ys)) t b)
  | .dup x b | .drop x b | .dropReuse x b => costs (us.erase x) t b

def alternatives (us : Vars) (x : Nat) : List AnfAlt → Option Cost → Cost
  | [],none => .done
  | [],some e => e
  | .mk tag sc ps b :: rest,d =>
    let a := credit (!sc && us.contains x && !expMentionsVar x b) ps.length
      (costs (minus us (x :: ps)) (some tag) b)
    if rest.isEmpty && d.isNone then a else .choice a (alternatives us x rest d)
end

/-- Counterfactual FIP contract: each owned formal is supplied unique.
Borrowed arguments are never a source of credit. -/
def owned (d : AnfFunDecl) := d.params.filterMap fun (x,m) =>
  if m = .owned then some x else none

end FipModal

open FipModal
def analyzeFip (d : AnfFunDecl) : FipCertificate :=
  scan .empty (costs (owned d) none d.body)

theorem analyzeFip_sound (d : AnfFunDecl) (h : (analyzeFip d).isFip) :
    Funded (fun _ => 0) (costs (owned d) none d.body) := by
  rw [← show CreditVec.empty.get = fun _ => 0 from funext CreditVec.get_empty]
  exact funded _ _ h

theorem analyzeFip_zero_net (d : AnfFunDecl) (h : (analyzeFip d).isFip)
    {i : SlabClass} {released allocated : Nat}
    (path : Prefix i (costs (owned d) none d.body) released allocated) :
    allocated ≤ released := by
  simpa using path.bound (analyzeFip_sound d h)

/-- A traced allocation supplies no release credit in any slab class.
    In particular, a repeated projection never makes an owned reset
    available, even when all the fields are immediate. -/
theorem traced_no_credit {s : VarBits} {x : AnfVar} {tag : UInt16}
    {fs : List AnfAtom} {b : AnfExp}
    (ok : LowerM.Trace.eligible s x (.ctorBox tag fs) b = true)
    (balance : CreditVec) (c : SlabClass) :
    LowerM.Trace.grade x b = .omega ∧
    (Resource.mk (LowerM.Trace.grade x b) balance).release c = none := by
  simp only [LowerM.Trace.eligible, Bool.and_eq_true] at ok
  have g := ok.2
  cases h : LowerM.Trace.grade x b <;> rw [h] at g <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- The ANF gate never accepts an unknown child, even as one field
    among several known scalars. -/
theorem traced_fields {s : VarBits} {x : AnfVar} {tag : UInt16}
    {fs : List AnfAtom} {b : AnfExp}
    (ok : LowerM.Trace.eligible s x (.ctorBox tag fs) b = true)
    {y : AnfVar} (field : AnfAtom.var y ∈ fs) : s.contains y = true := by
  simp only [LowerM.Trace.eligible, Bool.and_eq_true, List.all_eq_true] at ok
  exact ok.1.2 _ field

/-- A reset in either arm, a counted child, a captured pointer, or a
    reentrant call with a live continuation must veto the fast path. -/
theorem traced_eligibility_checks :
    let box := AnfRhs.ctorBox 3 [.scalar 5]
    let read := AnfExp.letVal 2 (.projField 1 0) (.drop 1 (.ret (.var 2)))
    let test := LowerM.Trace.eligible {} 1
    test box (.dup 1 (.drop 1 read)) = true ∧
    test box (.ifScalar (.var 0) read (.reset 3 1 1 [2] (.ret (.var 2)))) = false ∧
    test (.ctorBox 3 [.scalar 5,.var 4]) read = false ∧
    test box (.dup 1 (.drop 1 (.ret (.var 1)))) = false ∧
    test box (.letVal 3 (.directCall 4 []) read) = false ∧
    test box (.dup 1 (.letVal 2 (.projField 1 0)
      (.letVal 3 (.directCall 4 []) (.drop 1 (.ret (.var 2)))))) = true ∧
    test (.reuseCtor 2 3 [.scalar 5]) read = false := by decide +kernel

namespace PartialEscape
open GaloisFixpoint.Demand

structure Box where
  x : Nat
  rhs : AnfRhs
  rep : SlotRep

/-- The optimized environment carries the operands instead of the object.
This relation is also used at join declaration environments. -/
structure Virtual (o : Box) (ρ σ : PureEnv) : Prop where
  fields : ∃ w, (∀ ds i, evalPureRhs (i+1) ds σ o.rhs = some w) ∧ ρ.lookup? o.x = some w
  other : ∀ y, o.x ≠ y → ρ.lookup? y = σ.lookup? y

variable {o : Box} {ρ σ : PureEnv} {ps : Vars} {e : AnfExp}

def safe (o : Box) (ps : Vars) :=
  o.x ∉ ps ∧ ∀ z ∈ reads o.rhs, z ∉ ps

instance (o : Box) (ps : Vars) : Decidable (safe o ps) := by unfold safe; infer_instance

theorem Virtual.agree (v : Virtual o ρ σ) {xs : Vars} (h : o.x ∉ xs) : Agree xs ρ σ :=
  fun y hy => v.other y (by rintro rfl; contradiction)

theorem Virtual.more (v : Virtual o ρ σ) (h : safe o ps) {vs : List PureVal}
    (hl : ps.length = vs.length) : Virtual o (ρ.bindMany ps vs) (σ.bindMany ps vs) := by
  have a : Agree (reads o.rhs) (σ.bindMany ps vs) σ :=
    fun i hi => outside _ _ _ _ (h.2 i hi)
  obtain ⟨w,hw,hx⟩ := v.fields
  refine ⟨⟨w,fun ds i => (congrFun (a.rhs ds) (i+1)).trans (hw ds i),by rw [outside _ _ _ _ h.1,hx]⟩,?_⟩
  intro i hi
  by_cases hp : i ∈ ps
  · obtain ⟨_,l,r⟩ := inside ρ σ hl i hp
    exact l.trans r.symm
  rw [outside _ _ _ _ hp,outside _ _ _ _ hp,v.other i hi]

structure Lowered (o : Box) (e : AnfExp) where
  out : AnfExp
  saved : Bool
  terminal : Bool
  ok : ∀ {ds ρ σ js}, Virtual o ρ σ → Same (E ds ρ js e) (E ds σ js out)

/-- Materialize at the first opaque use. For a dead path the support
proof permits removing the binding altogether, including across jumps. -/
def escape (o : Box) (e : AnfExp) : Option (Lowered o e) :=
  let p := Pass.walk {demand := true} (Inline.depth e + 1) {} e
  match hu : p.uses with
  | none => none
  | some a =>
    if dead : get a.1 o.x = .absent then
      some ⟨p.out,true,true,by
        intro ds ρ σ js v
        apply p.ok (FactCtx.empty ρ)
        rw [hu]
        exact fun i hi => v.other i (by rintro rfl; exact hi dead)⟩
    else
      let terminal := match e with | .ret _ | .tailCall .. => true | _ => false
      some ⟨.letVal o.x o.rhs p.out o.rep,false,terminal,by
        intro ds ρ σ js v n
        obtain ⟨w,hw,hx⟩ := v.fields
        rw [constantLet (hw ds)]
        apply Rel.right
        apply p.ok (FactCtx.empty ρ)
        rw [hu]
        intro i _
        rw [lookup]
        split
        · subst i; exact hx
        next ne => exact v.other i ne⟩

structure Arms (o : Box) (as : List AnfAlt) (d : Option AnfExp) where
  alts : List AnfAlt
  other : Option AnfExp
  saved : Bool
  terminal : Bool
  ok : ∀ {ds ρ σ js}, Virtual o ρ σ → ∀ v,
    Same (branches ds ρ js v as d) (branches ds σ js v alts other)

def arms (o : Box) (go : ∀ e, Option (Lowered o e)) : ∀ as d, Option (Arms o as d)
  | [],none => some ⟨[],none,false,true,by intro _ _ _ _ _ _ n; exact Rel.const _ _⟩
  | [],some e => do
    let u ← go e
    return ⟨[],some u.out,u.saved,u.terminal,by intro ds ρ σ js h _; exact u.ok h⟩
  | .mk t sc ps b :: as,d =>
    if hp : safe o ps then do
      let u ← go b
      let r ← arms o go as d
      return ⟨.mk t sc ps u.out :: r.alts,r.other,u.saved || r.saved,u.terminal && r.terminal,by
        intro ds ρ σ js h v
        have rest := r.ok (ds := ds) (js := js) h v
        unfold branches at rest ⊢
        cases sc <;> cases v <;> simp only [findMatchingPureAlt] <;> try exact rest
        · rename_i tag vs
          by_cases he : (tag == t && ps.length == vs.length) = true
          · simp only [he,ite_true]
            exact u.ok (h.more hp (eq_of_beq (Bool.and_eq_true_iff.mp he).2))
          · simp only [he]; exact rest
        · rename_i n
          by_cases he : (n == t.toUInt64 && ps.isEmpty) = true
          · simp only [he,ite_true]; exact u.ok h
          · simp only [he]; exact rest⟩
    else none

/-- Projections and known cases have already been reduced. Delay each
remaining object through independent operations. Inside a re-entrant
join only materialize a captured object on terminal exits. -/
def sink (o : Box) : Nat → ∀ e, Option (Lowered o e)
  | 0,_ => none
  | k+1,.letVal y r b rep =>
    if h : o.x ∉ reads r ∧ safe o [y] then do
      let u ← sink o k b
      return ⟨.letVal y r u.out rep,u.saved,u.terminal,by
        intro ds ρ σ js v
        apply Pass.letCongr ((v.agree h.1).rhs ds)
        intro _ w _
        exact u.ok (v.more h.2 (vs := [w]) rfl)⟩
    else escape o _
  | k+1,.ifScalar a l r =>
    if ha : o.x ∉ av a then do
      let u ← sink o k l
      let w ← sink o k r
      return ⟨.ifScalar a u.out w.out,u.saved || w.saved,u.terminal && w.terminal,by
        intro ds ρ σ js v n
        exact (Rel.test (v.agree ha).atom (u.ok v n) (w.ok v n)).weaken (Nat.le_succ _)⟩
    else escape o _
  | k+1,.cases y as d =>
    if ne : o.x ≠ y then do
      let u ← arms o (sink o k) as d
      return ⟨.cases y u.alts u.other,u.saved,u.terminal,by
        intro ds ρ σ js v n
        rw [eCases,eCases,v.other y ne]
        exact (Rel.option _ (fun w => u.ok v w n)).both⟩
    else escape o _
  | k+1,.jp j ps b e =>
    if hp : safe o ps then do
      let l ← sink o k b
      guard l.terminal
      let r ← sink o k e
      return ⟨.jp j ps l.out r.out,r.saved,r.terminal,by
        intro ds ρ σ js h
        exact Pass.jpCongr (fun _ hl _ => l.ok (h.more hp hl)) (fun _ => r.ok h)⟩
    else escape o _
  | _+1,e => escape o e

def delay (Γ : FactCtx) (x : Nat) (r : AnfRhs) (b : AnfExp) (rep : SlotRep)
    (total : ∀ ρ, Γ.Holds ρ → ∃ w, ∀ ds i, evalPureRhs (i+1) ds ρ r = some w) :
    Option (Pass.Edit Γ (.letVal x r b rep)) := do
  let u ← sink ⟨x,r,rep⟩ (Inline.depth b + 1) b
  guard u.saved
  return ⟨u.out,by
    intro ds ρ js hg n
    obtain ⟨w,hw⟩ := total ρ hg
    rw [constantLet (hw ds)]
    apply Rel.left
    apply u.ok
    exact ⟨⟨w,hw,by simp [lookup]⟩,fun y ne => by rw [lookup,ite_eq_right ne]⟩⟩

def rule : Pass.Rule
  | Γ,.letVal x (.ctorBox t fs) b rep =>
    if h : (fv fs).all (fun i => (Γ.lookup i).isSome) = true then
      delay Γ x _ b rep (by
        intro ρ hg
        obtain ⟨vs,hv,_⟩ := available (as := fs) (Pass.bound hg h) (fun _ h => h)
        exact ⟨.ctor t vs,by intro ds i; simp [evalPureRhs,hv]⟩)
    else none
  | Γ,.letVal x (.atom (.var y)) b rep =>
    match he : Γ.lookup y with
    | some (.knownCtor ..) =>
      delay Γ x _ b rep (by
        intro ρ hg
        obtain ⟨v,hv,_⟩ := (hg _ _ he).1
        exact ⟨v,fun _ _ => hv⟩)
    | _ => none
  | _,_ => none

end PartialEscape

def virtualizePartialEscape : VerifiedAnfPass :=
  Pass.build {pre := Supercompile.select} >>> Pass.build {post := some PartialEscape.rule}

end Sinter.Core
