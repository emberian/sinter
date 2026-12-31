/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.TmcAndLayout

set_option autoImplicit false
namespace Sinter.Perceus

/-- Upper bound along one execution path, with saturation at two uses. -/
inductive ParamDemand where
  | absent | usedOnce | usedMany
  deriving DecidableEq, Repr, Inhabited

namespace ParamDemand

def plus : ParamDemand → ParamDemand → ParamDemand
  | .absent, b => b
  | a, .absent => a
  | _, _ => .usedMany

def join : ParamDemand → ParamDemand → ParamDemand
  | .usedMany, _ | _, .usedMany => .usedMany
  | .absent, b => b
  | a, _ => a

end ParamDemand

namespace Demand

open ParamDemand
abbrev Row := List ParamDemand
abbrev Table := List Row
abbrev Uses := AnfVar → ParamDemand

def head : Row → ParamDemand
  | [] => .usedMany
  | d::_ => d

def row (t : Table) (f : Nat) : Row := t[f]?.getD []

def atom (k : ParamDemand) (a : AnfAtom) : Uses :=
  fun x => if atomTouchesVar x a then k else .absent

def args : Row → List AnfAtom → Uses
  | _, [] => fun _ => .absent
  | ds, a::as => fun x => (atom (head ds) a x).plus (args ds.tail as x)

def single : List AnfAtom → Uses
  | [] => fun _ => .absent
  | a::as => fun x => (atom .usedOnce a x).plus (single as x)

/-- Unknown code, escaping captures and replicated elements can use an
    argument arbitrarily often. Ordinary stores transfer one reference. -/
def rhs (t : Nat → Row) : AnfRhs → Uses
  | .directCall f as => args (t f) as
  | .atom a | .arrayReserve a => atom .usedOnce a
  | .prim _ a b => single [a,b]
  | .returnFields _ as | .ctorBox _ as | .reuseCtor _ _ as | .mkArray as => single as
  | .readResult v .. | .projField v _ | .arrayLen v => atom .usedOnce (.var v)
  | .arrayGet v i _ | .arrayPushCow v i => single [.var v,i]
  | .arraySetCow v i a | .arraySwapCow v i a => single [.var v,i,a]
  | .dispatch _ a as | .applyN a as => args [] (a::as)
  | .papData _ _ _ as | .mkPap _ _ as | .runtimeCall _ as => args [] as
  | .arrayReplicate n a => args [.usedOnce,.usedMany] [n,a]

def hide (vs : List Nat) (u : Uses) : Uses :=
  fun x => if vs.contains x then .absent else u x

def many : ParamDemand → ParamDemand
  | .absent => .absent
  | _ => .usedMany

mutual
def uses (t : Nat → Row) : AnfExp → Uses
  | .ret a => atom .usedOnce a
  | .tailCall f as => args (t f) as
  | .letVal v r b _ => fun x => (rhs t r x).plus (hide [v] (uses t b) x)
  | .ifScalar a l r => fun x => (atom .usedOnce a x).plus ((uses t l x).join (uses t r x))
  | .cases v as d => fun x => (atom .usedOnce (.var v) x).plus ((arms t as x).join
      (match d with | none => .absent | some b => uses t b x))
  | .reset _ v _ vs b => fun x => (atom .usedOnce (.var v) x).plus (hide vs (uses t b) x)
  | .dup v b | .drop v b | .dropReuse v b =>
    fun x => (atom .usedOnce (.var v) x).plus (uses t b x)
  | .jmp _ as => args [] as
  | .jp _ ps j b => fun x => (many (hide ps (uses t j) x)).plus (uses t b x)

def arms (t : Nat → Row) : List AnfAlt → Uses
  | [] => fun _ => .absent
  | .mk _ _ vs b :: rest => fun x => (hide vs (uses t b) x).join (arms t rest x)
end

def indexed (rows : Array Row) (f : Nat) : Row := rows[f]?.getD []

theorem indexed_eq (t : Table) : indexed t.toArray = row t := by
  funext f
  simp [indexed, row]

/- The two masks record nonzero and repeated demand. Bound the shift
independently of the global fresh-name counter. A sparse formal outside
the window gets its own window, preserving arbitrary ANF variable IDs. -/
namespace Masks

structure Facts where
  seen : Nat := 0
  repeated : Nat := 0

def get (a : Facts) (i : Nat) : ParamDemand :=
  if a.repeated.testBit i then .usedMany else if a.seen.testBit i then .usedOnce else .absent

def seq (a b : Facts) : Facts :=
  ⟨a.seen ||| b.seen, a.repeated ||| b.repeated ||| (a.seen &&& b.seen)⟩

def choice (a b : Facts) : Facts :=
  ⟨a.seen ||| b.seen, a.repeated ||| b.repeated⟩

def repeatUse (a : Facts) : Facts := ⟨a.seen, a.seen ||| a.repeated⟩

def inside (base x : Nat) := base ≤ x ∧ x < base + 256

instance (base x : Nat) : Decidable (inside base x) := by unfold inside; infer_instance

def bit (base x : Nat) := if inside base x then 1 <<< (x-base) else 0

def clear (base : Nat) (vs : List Nat) (a : Facts) : Facts :=
  let mask := vs.foldl (fun m v => m ||| bit base v) 0
  ⟨a.seen ^^^ (a.seen &&& mask), a.repeated ^^^ (a.repeated &&& mask)⟩

def one (base : Nat) (k : ParamDemand) : AnfAtom → Facts
  | .scalar _ => {}
  | .var x =>
    let b := bit base x
    match k with
    | .absent => {}
    | .usedOnce => ⟨b,0⟩
    | .usedMany => ⟨b,b⟩

def actuals (base : Nat) : Row → List AnfAtom → Facts
  | _, [] => {}
  | ds, a::as => seq (one base (head ds) a) (actuals base ds.tail as)

def singles (base : Nat) : List AnfAtom → Facts
  | [] => {}
  | a::as => seq (one base .usedOnce a) (singles base as)

def readRhs (base : Nat) (t : Nat → Row) : AnfRhs → Facts
  | .directCall f as => actuals base (t f) as
  | .atom a | .arrayReserve a => one base .usedOnce a
  | .prim _ a b => singles base [a,b]
  | .returnFields _ as | .ctorBox _ as | .reuseCtor _ _ as | .mkArray as => singles base as
  | .readResult v .. | .projField v _ | .arrayLen v => one base .usedOnce (.var v)
  | .arrayGet v i _ | .arrayPushCow v i => singles base [.var v,i]
  | .arraySetCow v i a | .arraySwapCow v i a => singles base [.var v,i,a]
  | .dispatch _ a as | .applyN a as => actuals base [] (a::as)
  | .papData _ _ _ as | .mkPap _ _ as | .runtimeCall _ as => actuals base [] as
  | .arrayReplicate n a => actuals base [.usedOnce,.usedMany] [n,a]

mutual
def scan (base : Nat) (t : Nat → Row) : AnfExp → Facts
  | .ret a => one base .usedOnce a
  | .tailCall f as => actuals base (t f) as
  | .letVal v r b _ => seq (readRhs base t r) (clear base [v] (scan base t b))
  | .ifScalar a l r => seq (one base .usedOnce a) (choice (scan base t l) (scan base t r))
  | .cases v as d => seq (one base .usedOnce (.var v)) (choice (scanArms base t as)
      (match d with | none => {} | some b => scan base t b))
  | .reset _ v _ vs b => seq (one base .usedOnce (.var v)) (clear base vs (scan base t b))
  | .dup v b | .drop v b | .dropReuse v b => seq (one base .usedOnce (.var v)) (scan base t b)
  | .jmp _ as => actuals base [] as
  | .jp _ ps j b => seq (repeatUse (clear base ps (scan base t j))) (scan base t b)

def scanArms (base : Nat) (t : Nat → Row) : List AnfAlt → Facts
  | [] => {}
  | .mk _ _ vs b :: rest => choice (clear base vs (scan base t b)) (scanArms base t rest)
end

private theorem seq_eq (a b : Facts) (i : Nat) :
    get (seq a b) i = (get a i).plus (get b i) := by
  simp only [get,seq,Nat.testBit_or,Nat.testBit_and]
  cases a.repeated.testBit i <;> cases b.repeated.testBit i <;>
    cases a.seen.testBit i <;> cases b.seen.testBit i <;> rfl

private theorem choice_eq (a b : Facts) (i : Nat) :
    get (choice a b) i = (get a i).join (get b i) := by
  simp only [get,choice,Nat.testBit_or]
  cases a.repeated.testBit i <;> cases b.repeated.testBit i <;>
    cases a.seen.testBit i <;> cases b.seen.testBit i <;> rfl

private theorem repeat_eq (a : Facts) (i : Nat) :
    get (repeatUse a) i = many (get a i) := by
  simp only [get,repeatUse,Nat.testBit_or]
  by_cases h : a.repeated.testBit i <;> by_cases g : a.seen.testBit i <;> simp_all [many]

variable {base x : Nat}

private theorem bit_eq (h : inside base x) (y : Nat) :
    (bit base y).testBit (x-base) = (x == y) := by
  unfold bit
  split
  next hy =>
    have eq : y - base = x - base ↔ x = y := by unfold inside at *; omega
    apply Bool.eq_iff_iff.mpr
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,eq]
  next hy =>
    have ne : x ≠ y := by rintro rfl; contradiction
    simp [ne]

private theorem clear_eq (h : inside base x) (vs : List Nat) (a : Facts) :
    get (clear base vs a) (x-base) = if vs.contains x then .absent else get a (x-base) := by
  have aux (m : Nat) : (vs.foldl (fun m v => m ||| bit base v) m).testBit (x-base) =
      (m.testBit (x-base) || vs.contains x) := by
    induction vs generalizing m with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons,ih,Nat.testBit_or,bit_eq h,List.contains_cons,Bool.or_assoc] <;>
        simp [show (x == y) = (y == x) by apply Bool.eq_iff_iff.mpr; simp [eq_comm]]
  simp only [clear,get,Nat.testBit_xor,Nat.testBit_and,aux]
  cases vs.contains x <;> simp

private theorem one_eq (h : inside base x) (k : ParamDemand) (a : AnfAtom) :
    get (one base k a) (x-base) = atom k a x := by
  cases a <;> cases k <;> simp [one,get,bit_eq h,atom,atomTouchesVar] <;> split <;> simp_all

private theorem singles_eq (h : inside base x) (as : List AnfAtom) :
    get (singles base as) (x-base) = single as x := by
  induction as with
  | nil => simp [get,singles,single,actuals,args,scanArms,arms]
  | cons a as ih => rw [singles,seq_eq,one_eq h,ih,single]

private theorem actuals_eq (h : inside base x) (ds : Row) (as : List AnfAtom) :
    get (actuals base ds as) (x-base) = args ds as x := by
  induction as generalizing ds with
  | nil => simp [get,singles,single,actuals,args,scanArms,arms]
  | cons a as ih => rw [actuals,seq_eq,one_eq h,ih,args]

private theorem readRhs_eq (h : inside base x) (t : Nat → Row) (r : AnfRhs) :
    get (readRhs base t r) (x-base) = rhs t r x := by
  cases r <;> simp only [readRhs,rhs,one_eq h,actuals_eq h,singles_eq h]

mutual
theorem scan_eq (h : inside base x) (t : Nat → Row) (e : AnfExp) :
    get (scan base t e) (x-base) = uses t e x := by
  cases e with
  | ret a => exact one_eq h _ _
  | tailCall | jmp => exact actuals_eq h _ _
  | letVal v r b =>
    rw [scan,seq_eq,readRhs_eq h,clear_eq h,scan_eq h t b,uses] <;> simp only [hide]
  | ifScalar a l r =>
    rw [scan,seq_eq,one_eq h,choice_eq,scan_eq h t l,scan_eq h t r,uses]
  | cases v as d =>
    cases d with
    | none =>
      rw [scan,seq_eq,one_eq h,choice_eq,scanArms_eq h t as,uses]
      simp [get]
    | some b => rw [scan,seq_eq,one_eq h,choice_eq,scanArms_eq h t as,scan_eq h t b,uses]
  | reset _ v _ vs b =>
    rw [scan,seq_eq,one_eq h,clear_eq h,scan_eq h t b,uses] <;> simp only [hide]
  | dup _ b | drop _ b | dropReuse _ b => rw [scan,seq_eq,one_eq h,scan_eq h t b,uses]
  | jp _ ps j b => rw [scan,seq_eq,repeat_eq,clear_eq h,scan_eq h t j,scan_eq h t b,uses] <;> simp only [hide]

theorem scanArms_eq (h : inside base x) (t : Nat → Row) (as : List AnfAlt) :
    get (scanArms base t as) (x-base) = arms t as x := by
  cases as with
  | nil => simp [get,singles,single,actuals,args,scanArms,arms]
  | cons a as =>
    cases a with
    | mk _ _ vs b => rw [scanArms,choice_eq,clear_eq h,scan_eq h t b,scanArms_eq h t as,arms] <;> simp only [hide]
end

def summarize (t : Nat → Row) (d : AnfFunDecl) : Row :=
  let base := d.params.foldl (fun m p => min m p.1) (d.params.headD (0,.owned)).1
  let facts := scan base t d.body
  d.params.map fun (x,_) =>
    if inside base x then get facts (x-base) else get (scan x t d.body) 0

theorem summarize_eq (t : Nat → Row) (d : AnfFunDecl) :
    summarize t d = d.params.map (fun p => uses t d.body p.1) := by
  unfold summarize
  apply List.map_congr_left
  rintro ⟨x,m⟩ _
  dsimp only
  split
  next h => exact scan_eq h t _
  · simpa only [Nat.sub_self] using scan_eq (base := x) (x := x) (by unfold inside; omega) t d.body

end Masks

def equations (ds : List AnfFunDecl) (t : Table) : Table :=
  ds.map (Masks.summarize (indexed t.toArray))

theorem equations_eq (ds : List AnfFunDecl) (t : Table) :
    equations ds t = ds.map (fun d => d.params.map fun p => uses (row t) d.body p.1) := by
  simp only [equations,indexed_eq,show Masks.summarize (row t) = _ from funext (Masks.summarize_eq (row t))]

/-- Pointwise inflation on the fixed set of formal slots. -/
def raiseWith {α : Type} (f : α → α → α) : List α → List α → List α
  | x::xs, y::ys => f x y :: raiseWith f xs ys
  | xs, _ => xs

def credit : ParamDemand → Nat
  | .absent => 2
  | .usedOnce => 1
  | .usedMany => 0

def total {α : Type} (c : α → Nat) (xs : List α) := (xs.map c).sum

def round (ds : List AnfFunDecl) (t : Table) :=
  raiseWith (raiseWith join) t (equations ds t)

def solve (ds : List AnfFunDecl) : Nat → Table → Table
  | 0, t => t
  | n+1, t =>
    let u := round ds t
    if t = u then t else solve ds n u

/- A round only reads demand at direct and tail calls. Save those indices
once, then reuse the bitset result whenever the indexed inputs agree.
Every read in one round observes the same immutable table. -/
namespace Cache

private def refs : AnfRhs → List Nat
  | .directCall f _ => [f]
  | _ => []

mutual
private def deps : AnfExp → List Nat
  | .ret .. | .jmp .. => []
  | .tailCall f _ => [f]
  | .letVal _ r b _ => refs r ++ deps b
  | .ifScalar _ l r | .jp _ _ l r => deps l ++ deps r
  | .cases _ as d => altDeps as ++ (match d with | none => [] | some b => deps b)
  | .reset _ _ _ _ b | .dup _ b | .drop _ b | .dropReuse _ b => deps b

private def altDeps : List AnfAlt → List Nat
  | [] => []
  | .mk _ _ _ b :: tl => deps b ++ altDeps tl
end

private def AgreeOn (t u : Nat → Row) (fs : List Nat) := ∀ f ∈ fs, t f = u f

private theorem left {t u : Nat → Row} {fs gs : List Nat} (h : AgreeOn t u (fs ++ gs)) :
    AgreeOn t u fs := fun f hf => h f (List.mem_append_left _ hf)

private theorem right {t u : Nat → Row} {fs gs : List Nat} (h : AgreeOn t u (fs ++ gs)) :
    AgreeOn t u gs := fun f hf => h f (List.mem_append_right _ hf)

private theorem rhs_eq {t u : Nat → Row} (r : AnfRhs) (h : AgreeOn t u (refs r)) :
    rhs t r = rhs u r := by
  cases r <;> try rfl
  rename_i f as
  rw [rhs,rhs,h f (by simp [refs])]

mutual
private theorem uses_eq {t u : Nat → Row} (e : AnfExp) (h : AgreeOn t u (deps e)) :
    uses t e = uses u e := by
  cases e <;> try simp only [deps] at h
  case ret | jmp => rfl
  case tailCall f as => rw [uses,uses,h f (by simp)]
  case letVal v r b rep => simp only [uses,rhs_eq r (left h),uses_eq b (right h)]
  case ifScalar a l r => simp only [uses,uses_eq l (left h),uses_eq r (right h)]
  case jp j ps l r => simp only [uses,uses_eq l (left h),uses_eq r (right h)]
  case cases v as d =>
    cases d with
    | none => simp only [uses,arms_eq as (left h)]
    | some b => simp only [uses,arms_eq as (left h),uses_eq b (right h)]
  case reset _ _ _ _ b | dup _ b | drop _ b | dropReuse _ b =>
    simp only [uses,uses_eq b h]

private theorem arms_eq {t u : Nat → Row} (as : List AnfAlt) (h : AgreeOn t u (altDeps as)) :
    arms t as = arms u as := by
  cases as with
  | nil => rfl
  | cons a tl =>
    cases a with
    | mk _ _ _ b =>
      simp only [altDeps] at h
      simp only [arms,uses_eq b (left h),arms_eq tl (right h)]
end

structure Entry where
  decl : AnfFunDecl
  ids : List Nat
  exactIds : ids = deps decl.body

def prepare (d : AnfFunDecl) : Entry := ⟨d,deps d.body,rfl⟩

structure Memo (read : Nat → Row) where
  entry : Entry
  value : Row
  valid : value = Masks.summarize read entry.decl

def start (read : Nat → Row) (d : AnfFunDecl) : Memo read :=
  ⟨prepare d, Masks.summarize read d, rfl⟩

def refresh (prev read : Nat → Row) (m : Memo prev) : Memo read :=
  if h : m.entry.ids.all (fun f => decide (prev f = read f)) then
    ⟨m.entry, m.value, by
      have ok : AgreeOn prev read (deps m.entry.decl.body) := by
        rw [← m.entry.exactIds]
        exact fun f hf => of_decide_eq_true (List.all_eq_true.mp h f hf)
      rw [m.valid,Masks.summarize_eq,Masks.summarize_eq,uses_eq _ ok]⟩
  else ⟨m.entry, Masks.summarize read m.entry.decl, rfl⟩

def step : Nat → (t : Table) → List (Memo (indexed t.toArray)) → Table
  | 0,t,_ => t
  | n+1,t,ms =>
    let u := raiseWith (raiseWith join) t (ms.map Memo.value)
    if t = u then t else
      step n u (ms.map (refresh (indexed t.toArray) (indexed u.toArray)))

theorem step_eq (n : Nat) (t : Table) (ms : List (Memo (indexed t.toArray))) :
    step n t ms = solve (ms.map (·.entry.decl)) n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have eq : ms.map Memo.value = equations (ms.map (·.entry.decl)) t := by
      simp only [equations,List.map_map]
      exact List.map_congr_left (fun m _ => m.valid)
    rw [step,solve,eq]
    unfold round
    dsimp only
    split
    · rfl
    · rw [ih]
      have e (u : Table) : (ms.map (refresh (indexed t.toArray) (indexed u.toArray))).map
          (·.entry.decl) = ms.map (·.entry.decl) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro m _
        simp only [Function.comp_apply,refresh]
        split <;> rfl
      rw [e]

end Cache

def analyze (ds : List AnfFunDecl) : Table :=
  let t := ds.map fun d => d.params.map fun _ => ParamDemand.absent
  let n := total (total credit) t
  if ds.length ≤ 64 then solve ds n t
  else Cache.step n t (ds.map (Cache.start (indexed t.toArray)))

theorem analyze_eq (ds : List AnfFunDecl) :
    analyze ds = (let t := ds.map fun d => d.params.map fun _ => ParamDemand.absent
                  solve ds (total (total credit) t) t) := by
  simp [analyze,Cache.step_eq,List.map_map,Function.comp_def,Cache.start,Cache.prepare]

private theorem progress {α : Type} (c : α → Nat) (f : α → α → α)
    (h : ∀ x y, x = f x y ∨ c (f x y) < c x) (xs ys : List α) :
    xs = raiseWith f xs ys ∨ total c (raiseWith f xs ys) < total c xs := by
  induction xs generalizing ys with
  | nil => exact .inl rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact .inl rfl
    | cons y ys =>
      simp only [raiseWith,total,List.map_cons,List.sum_cons]
      rcases h x y with a|a <;> rcases ih ys with b|b
      · exact .inl (by rw [← a, ← b])
      · exact .inr (Nat.add_lt_add_of_le_of_lt (by rw [← a]; exact Nat.le_refl _) b)
      · exact .inr (Nat.add_lt_add_of_lt_of_le a (by rw [← b]; exact Nat.le_refl _))
      · exact .inr (Nat.add_lt_add a b)

private theorem solve_fixed (ds : List AnfFunDecl) (n : Nat) (t : Table)
    (bound : total (total credit) t ≤ n) :
    solve ds n t = round ds (solve ds n t) := by
  have step := progress (total credit) (raiseWith join)
    (progress credit join (by intro a b; cases a <;> cases b <;> decide)) t (equations ds t)
  change t = round ds t ∨ total (total credit) (round ds t) < total (total credit) t at step
  induction n generalizing t with
  | zero => exact step.resolve_right (by omega)
  | succ n ih =>
    simp only [solve]
    split
    next h => exact h
    next h =>
      have lt := step.resolve_left h
      apply ih _ (by omega)
      exact progress (total credit) (raiseWith join)
        (progress credit join (by intro a b; cases a <;> cases b <;> decide)) _ _

theorem analyze_fixed (ds : List AnfFunDecl) : analyze ds = round ds (analyze ds) :=
  by rw [analyze_eq]; exact solve_fixed ds _ _ (Nat.le_refl _)

/-- The syntactic scope guard preserves failed lookups even on open ANF.
    The tagged ABI encodes this ANF literal as erasedScalarWord. -/
def eraseOne (bound : List Nat) (ds : Row) : AnfAtom → AnfAtom
  | .var x => if head ds = .absent ∧ x ∈ bound then .scalar 0 else .var x
  | a => a

def eraseArgs (bound : List Nat) : Row → List AnfAtom → List AnfAtom
  | _, [] => []
  | ds, a::as =>
    eraseOne bound ds a :: eraseArgs bound ds.tail as

def eraseRhs (t : Nat → Row) (b : List Nat) : AnfRhs → AnfRhs
  | .directCall f as => .directCall f (eraseArgs b (t f) as)
  | r => r

mutual
def erase (t : Nat → Row) (b : List Nat) : AnfExp → AnfExp
  | .ret a => .ret a
  | .tailCall f as => .tailCall f (eraseArgs b (t f) as)
  | .letVal v r e rep => .letVal v (eraseRhs t b r) (erase t (v::b) e) rep
  | .ifScalar a l r => .ifScalar a (erase t b l) (erase t b r)
  | .cases v as d => .cases v (eraseArms t b as)
      (match d with | none => none | some e => some (erase t b e))
  | .reset r v n vs e => .reset r v n vs (erase t (vs ++ b) e)
  | .dup v e => .dup v (erase t b e)
  | .drop v e => .drop v (erase t b e)
  | .dropReuse v e => .dropReuse v (erase t b e)
  | .jmp j as => .jmp j as
  | .jp j ps l r => .jp j ps (erase t (ps ++ b) l) (erase t b r)

def eraseArms (t : Nat → Row) (b : List Nat) : List AnfAlt → List AnfAlt
  | [] => []
  | .mk tag sc vs e :: rest => .mk tag sc vs (erase t (vs ++ b) e) :: eraseArms t b rest
end

def workerAt (t : Nat → Row) (d : AnfFunDecl) : AnfFunDecl :=
  { d with body := erase t (d.params.map Prod.fst) d.body }

def worker (t : Table) := workerAt (row t)

def workers (ds : List AnfFunDecl) (t : Table) :=
  ds.map (workerAt (indexed t.toArray))

theorem workers_eq (ds : List AnfFunDecl) (t : Table) :
    workers ds t = ds.map (worker t) := by
  rw [workers, indexed_eq]
  rfl

end Demand

def eliminateAbsentParams (m : AnfModule) : AnfModule :=
  let t := Demand.analyze m.funcs
  { m with funcs := Demand.workers m.funcs t }

namespace Demand
open ParamDemand

private def Agree (ρ σ : PureEnv) (u : Uses) :=
  ∀ x, ρ.lookup? x ≠ σ.lookup? x → u x = .absent

private def Scoped (b : List Nat) (ρ σ : PureEnv) :=
  ∀ x, (x ∈ b → ∃ v, ρ.lookup? x = some v) ∧ (x ∉ b → ρ.lookup? x = σ.lookup? x)

private theorem plus_zero (a b : ParamDemand) :
    a.plus b = .absent ↔ a = .absent ∧ b = .absent := by cases a <;> cases b <;> decide

private theorem join_zero (a b : ParamDemand) :
    a.join b = .absent ↔ a = .absent ∧ b = .absent := by cases a <;> cases b <;> decide

private theorem many_zero (a : ParamDemand) : many a = .absent ↔ a = .absent := by
  cases a <;> decide

private theorem seq {ρ σ : PureEnv} {u v : Uses}
    (h : Agree ρ σ (fun x => (u x).plus (v x))) : Agree ρ σ u ∧ Agree ρ σ v :=
  ⟨fun x e => ((plus_zero _ _).mp (h x e)).1, fun x e => ((plus_zero _ _).mp (h x e)).2⟩

private theorem choice {ρ σ : PureEnv} {u v : Uses}
    (h : Agree ρ σ (fun x => (u x).join (v x))) : Agree ρ σ u ∧ Agree ρ σ v :=
  ⟨fun x e => ((join_zero _ _).mp (h x e)).1, fun x e => ((join_zero _ _).mp (h x e)).2⟩

private theorem read {ρ σ : PureEnv} {k : ParamDemand} {a : AnfAtom}
    (h : Agree ρ σ (atom k a)) (hk : k ≠ .absent := by decide) :
    evalPureAtom ρ a = evalPureAtom σ a := by
  cases a with
  | scalar => rfl
  | var x =>
    apply Classical.byContradiction
    intro ne
    exact hk (by simpa [atom,atomTouchesVar] using h x ne)

private theorem reads {ρ σ : PureEnv} {as : List AnfAtom} (h : Agree ρ σ (single as)) :
    evalPureAtoms ρ as = evalPureAtoms σ as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [single] at h
    rw [evalPureAtoms,evalPureAtoms,read (seq h).1,ih (seq h).2]

private theorem unknown {ρ σ : PureEnv} {as : List AnfAtom} (h : Agree ρ σ (args [] as)) :
    evalPureAtoms ρ as = evalPureAtoms σ as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [args] at h
    rw [evalPureAtoms,evalPureAtoms,read (seq h).1,ih (seq h).2]

private theorem lookup_bind (ρ : PureEnv) (x y : Nat) (v : PureVal) :
    (ρ.bind x v).lookup? y = if x = y then some v else ρ.lookup? y := by
  by_cases h : x = y <;> simp [PureEnv.bind,PureEnv.lookup?,List.find?,h]

private theorem scope_bind {b : List Nat} {ρ σ : PureEnv} (h : Scoped b ρ σ)
    (x : Nat) (v w : PureVal) : Scoped (x::b) (ρ.bind x v) (σ.bind x w) := by
  intro y
  by_cases e : x = y
  · subst y; simp [lookup_bind]
  · simpa [lookup_bind,e,Ne.symm e] using h y

private theorem bind_cons (ρ : PureEnv) (x : Nat) (xs : List Nat) (v : PureVal) (vs : List PureVal) :
    ρ.bindMany (x::xs) (v::vs) = (ρ.bind x v).bindMany xs vs := rfl

private theorem scope_many {b : List Nat} {ρ σ : PureEnv} (h : Scoped b ρ σ)
    (xs : List Nat) (vs ws : List PureVal) (l : xs.length = vs.length) (r : xs.length = ws.length) :
    Scoped (xs ++ b) (ρ.bindMany xs vs) (σ.bindMany xs ws) := by
  induction xs generalizing b ρ σ vs ws with
  | nil => cases vs <;> cases ws <;> simp_all [PureEnv.bindMany]
  | cons x xs ih =>
    cases vs <;> cases ws <;> try contradiction
    rename_i v vs w ws
    have hn := ih (scope_bind h x v w) vs ws (Nat.succ.inj l) (Nat.succ.inj r)
    rw [bind_cons,bind_cons]
    intro y
    simpa only [List.mem_append,List.mem_cons,or_left_comm,or_assoc,or_comm] using hn y

private theorem agree_bind {ρ σ : PureEnv} {u : Uses} {x : Nat} (h : Agree ρ σ (hide [x] u))
    (v : PureVal) : Agree (ρ.bind x v) (σ.bind x v) u := by
  intro y ne
  rw [lookup_bind,lookup_bind] at ne
  by_cases he : x = y
  · simp [he] at ne
  · simp [he] at ne
    simpa [hide,he,Ne.symm he] using h y ne

private theorem agree_many {ρ σ : PureEnv} {u : Uses} {xs : List Nat} (h : Agree ρ σ (hide xs u))
    (vs : List PureVal) (l : xs.length = vs.length) :
    Agree (ρ.bindMany xs vs) (σ.bindMany xs vs) u := by
  induction xs generalizing ρ σ vs with
  | nil => simpa [PureEnv.bindMany,hide,Agree] using h
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [bind_cons,bind_cons]
      apply ih _ vs (Nat.succ.inj l)
      apply agree_bind (x := x)
      intro y e
      have hy := h y e
      by_cases z : y = x
      · simp [hide,z]
      · simpa [hide,z,Ne.symm z] using hy

private def Related : Row → List PureVal → List PureVal → Prop
  | _, [], [] => True
  | ds, v::vs, w::ws => (head ds = .absent ∨ v = w) ∧ Related ds.tail vs ws
  | _, _, _ => False

private theorem related_length {ds : Row} {vs ws : List PureVal}
    (h : Related ds vs ws) : vs.length = ws.length := by
  induction vs generalizing ds ws with
  | nil => cases ws <;> simp_all [Related]
  | cons v vs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws => exact congrArg Nat.succ (ih (ds := ds.tail) (show _ ∧ _ from h).2)

private theorem related_refl (ds : Row) (vs : List PureVal) : Related ds vs vs := by
  induction vs generalizing ds with
  | nil => trivial
  | cons v vs ih => exact ⟨.inr rfl,ih ds.tail⟩

private theorem erase_args_ok {b : List Nat} {ρ σ : PureEnv} (s : Scoped b ρ σ)
    (ds : Row) (as : List AnfAtom) (h : Agree ρ σ (args ds as)) :
    Option.Rel (Related ds) (evalPureAtoms ρ as) (evalPureAtoms σ (eraseArgs b ds as)) := by
  induction as generalizing ds with
  | nil => exact .some (by trivial)
  | cons a as ih =>
    rw [args] at h
    have hs := ih ds.tail (seq h).2
    have ha : Option.Rel (fun v w => head ds = .absent ∨ v = w) (evalPureAtom ρ a)
        (evalPureAtom σ (eraseOne b ds a)) := by
      cases a with
      | scalar => exact .some (.inr rfl)
      | var x =>
        rw [eraseOne]
        split
        next e =>
          obtain ⟨v,hv⟩ := (s x).1 e.2
          rw [evalPureAtom,hv]
          exact .some (.inl e.1)
        next e =>
          have eq : evalPureAtom ρ (.var x) = evalPureAtom σ (.var x) := by
            by_cases hx : x ∈ b
            · exact read (seq h).1 (fun k => e ⟨k,hx⟩)
            · exact (s x).2 hx
          rw [eq]
          cases evalPureAtom σ (.var x) with
          | none => exact .none
          | some => exact .some (.inr rfl)
    rw [eraseArgs,evalPureAtoms,evalPureAtoms]
    generalize evalPureAtom ρ a = u at *
    generalize evalPureAtom σ _ = v at *
    generalize evalPureAtoms ρ as = vs at *
    generalize evalPureAtoms σ _ = ws at *
    cases ha <;> cases hs <;> first | exact .none | exact .some ⟨by assumption,by assumption⟩

private theorem fixed_row {α : Type} (f : α → α → α) (k : Nat) {a : α}
    {xs ys : List α} (h : xs = raiseWith f xs ys) (hy : ys[k]? = some a) :
    ∀ v, xs[k]? = some v → v = f v a := by
  induction k generalizing xs ys with
  | zero =>
    intro v hv
    cases xs <;> cases ys <;> try contradiction
    simp only [List.getElem?_cons_zero,Option.some.injEq] at hv hy
    subst v; subst a
    exact (List.cons.inj h).1
  | succ k ih =>
    intro v hv
    cases xs <;> cases ys <;> try contradiction
    exact ih (List.cons.inj h).2 hy v hv

private theorem row_ok (ds : List AnfFunDecl) (f : Nat) (d : AnfFunDecl)
    (hd : ds[f]? = some d) :
    let t := analyze ds
    row t f = raiseWith join (row t f) (d.params.map fun p => uses (row t) d.body p.1) := by
  dsimp only [row]
  cases hl : (analyze ds)[f]? with
  | none => rfl
  | some l =>
    exact fixed_row (raiseWith join) f (analyze_fixed ds)
      (a := d.params.map fun p => uses (row (analyze ds)) d.body p.1)
      (by simp [equations_eq,hd]) l hl

private theorem params_ok {u : Uses} {l : Row} {ps : List (AnfVar × BorrowMode)}
    {vs ws : List PureVal} {ρ σ : PureEnv} (h : Agree ρ σ u)
    (fix : l = raiseWith join l (ps.map fun p => u p.1)) (hr : Related l vs ws) :
    Agree (ρ.bindMany (ps.map Prod.fst) vs) (σ.bindMany (ps.map Prod.fst) ws) u := by
  induction ps generalizing l vs ws ρ σ with
  | nil => exact h
  | cons p ps ih =>
    cases vs <;> cases ws <;> try contradiction
    case nil.nil => exact h
    rename_i v vs w ws
    rw [List.map_cons,bind_cons,bind_cons]
    rw [Related] at hr
    apply ih (l := l.tail) _ _ hr.2
    · intro y ne
      rw [lookup_bind,lookup_bind] at ne
      split at ne
      next e =>
        subst y
        have h0 := hr.1.resolve_right (by simpa using ne)
        cases l with
        | nil => contradiction
        | cons a as =>
          change a = _ at h0
          subst a
          exact ((join_zero _ _).mp (List.cons.inj fix).1.symm).2
      next => exact h y ne
    · cases l with
      | nil => rfl
      | cons a as => exact (List.cons.inj fix).2

private theorem empty_scope : Scoped [] [] [] := by simp [Scoped]

private def out (ds : List AnfFunDecl) := ds.map (worker (analyze ds))

private def Call (ds : List AnfFunDecl) (n : Nat) :=
  ∀ f vs ws, Related (row (analyze ds) f) vs ws →
    evalPureModule n ⟨ds,f⟩ vs = evalPureModule n ⟨out ds,f⟩ ws

private def Apply (ds : List AnfFunDecl) (n : Nat) :=
  ∀ v vs, evalPureApply n ds v vs = evalPureApply n (out ds) v vs

private theorem direct_ok {ds : List AnfFunDecl} {n : Nat} (ih : Call ds n)
    {b : List Nat} {ρ σ : PureEnv} (s : Scoped b ρ σ) (f : Nat) (as : List AnfAtom)
    (h : Agree ρ σ (args (row (analyze ds) f) as)) :
    evalPureRhs (n+1) ds ρ (.directCall f as) =
    evalPureRhs (n+1) (out ds) σ (.directCall f (eraseArgs b (row (analyze ds) f) as)) := by
  have hr := erase_args_ok s _ _ h
  rw [evalPureRhs,evalPureRhs]
  generalize evalPureAtoms ρ as = a at *
  generalize evalPureAtoms σ _ = c at *
  cases hr with
  | none => cases ds[f]? <;> cases (out ds)[f]? <;> rfl
  | @some vs ws rel =>
    have he := ih f vs ws rel
    simp only [evalPureModule] at he
    cases hl : ds[f]? <;> cases ho : (out ds)[f]? <;> rw [hl,ho] at he <;> exact he

private theorem apply_ok {ds : List AnfFunDecl} {n : Nat}
    (ih : Call ds n) (ap : Apply ds n) : Apply ds (n+1) := by
  intro v vs
  cases v <;> try rfl
  rename_i f ar cs
  by_cases h : (cs ++ vs).length < ar
  · simp only [evalPureApply,h,ite_true]
  have run (fs : List AnfFunDecl) :
      evalPureApply (n+1) fs (.pap f ar cs) vs =
        (evalPureModule n ⟨fs,f⟩ ((cs ++ vs).take ar)).bind fun w =>
          if ((cs ++ vs).drop ar).isEmpty then some w
          else evalPureApply n fs w ((cs ++ vs).drop ar) := by
    simp only [evalPureApply,h,ite_false,evalPureModule,List.length_take,
      Nat.min_eq_left (Nat.le_of_not_lt h)]
    cases fs[f]? with
    | none => rfl
    | some d =>
      by_cases he : d.params.length = ar
      · simp only [he,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,ite_true,ite_false]
        cases evalPureExp n fs _ [] d.body <;> rfl
      · simp [he]
  rw [run,run,ih f _ _ (related_refl _ _)]
  simp only [ap _ _]

private def Rhs (ds : List AnfFunDecl) (n : Nat) :=
  ∀ b ρ σ r, Scoped b ρ σ → Agree ρ σ (rhs (row (analyze ds)) r) →
    evalPureRhs n ds ρ r = evalPureRhs n (out ds) σ (eraseRhs (row (analyze ds)) b r)

private theorem rhs_ok {ds : List AnfFunDecl} {n : Nat}
    (ih : Call ds n) (ap : Apply ds n) : Rhs ds (n+1) := by
  intro b ρ σ r s h
  cases r
  case directCall f as => exact direct_ok ih s f as h
  all_goals simp only [rhs] at h
  case readResult =>
    have e := read h
    rw [evalPureAtom,evalPureAtom] at e
    simp only [eraseRhs,evalPureRhs,e]
  all_goals rw [eraseRhs,evalPureRhs,evalPureRhs] <;> try (intros; contradiction)
  case returnFields | ctorBox | reuseCtor | mkArray => rw [reads h]
  case papData | mkPap | runtimeCall => rw [unknown h]
  case dispatch | applyN =>
    rw [args] at h
    rw [read (seq h).1,unknown (seq h).2]
    split <;> first | rfl | exact ap _ _
  case atom | arrayReserve => rw [read h]
  case projField | arrayLen =>
    have e := read h
    rw [evalPureAtom,evalPureAtom] at e
    rw [e]
  case arrayReplicate =>
    simp only [args] at h
    rw [read (seq h).1,read (seq (seq h).2).1]
  case prim =>
    simp only [single] at h
    rw [read (seq h).1,read (seq (seq h).2).1]
  all_goals
    simp only [single] at h
    have e := read (seq h).1
    rw [evalPureAtom,evalPureAtom] at e
    rw [e,read (seq (seq h).2).1]
    try rw [read (seq (seq (seq h).2).2).1]

private def Joins (t : Table) (js ks : List PureJp) :=
  ∀ i, Option.Rel (fun j k =>
    j.params = k.params ∧ ∃ b, Scoped b j.declEnv k.declEnv ∧
      Agree j.declEnv k.declEnv (hide j.params (uses (row t) j.jpBody)) ∧
      k.jpBody = erase (row t) (j.params ++ b) j.jpBody)
    (js.find? (fun j => j.jpId == i)) (ks.find? (fun k => k.jpId == i))

private def Exp (ds : List AnfFunDecl) (n : Nat) :=
  ∀ b ρ σ js ks e, Scoped b ρ σ → Joins (analyze ds) js ks → Agree ρ σ (uses (row (analyze ds)) e) →
    evalPureExp n ds ρ js e = evalPureExp n (out ds) σ ks (erase (row (analyze ds)) b e)

private theorem call_ok {ds : List AnfFunDecl} {n : Nat} (ih : Exp ds n) : Call ds n := by
  intro f vs ws h
  simp only [evalPureModule,out,List.getElem?_map]
  cases hd : ds[f]? with
  | none => rfl
  | some d =>
    simp only [Option.map_some,worker,workerAt,← related_length h]
    split
    next e =>
      have l : (d.params.map Prod.fst).length = vs.length := by simpa using e
      have s := scope_many empty_scope _ vs ws l (l.trans (related_length h))
      rw [List.append_nil] at s
      exact ih _ _ _ _ _ _ s (fun _ => .none)
        (params_ok (fun _ hx => False.elim (hx rfl)) (row_ok ds f d hd) h)
    next => rfl

private def dispatch (ds : List AnfFunDecl) (n : Nat) (ρ : PureEnv) (js : List PureJp)
    (v : PureVal) (as : List AnfAlt) (fallback : Option PureVal) :=
  match findMatchingPureAlt v as with
  | some (ps,vs,e) => evalPureExp n ds (ρ.bindMany ps vs) js e
  | none => fallback

private theorem arms_ok {ds : List AnfFunDecl} {n : Nat} (ih : Exp ds n)
    {b : List Nat} {ρ σ : PureEnv} {js ks : List PureJp}
    (s : Scoped b ρ σ) (j : Joins (analyze ds) js ks)
    (v : PureVal) (as : List AnfAlt) (d : Option PureVal)
    (h : Agree ρ σ (arms (row (analyze ds)) as)) :
    dispatch ds n ρ js v as d =
      dispatch (out ds) n σ ks v (eraseArms (row (analyze ds)) b as) d := by
  induction as with
  | nil => rfl
  | cons a as rest =>
    cases a with
    | mk t sc ps body =>
      rw [arms] at h
      have restOk := rest (choice h).2
      have arm (vs : List PureVal) (l : ps.length = vs.length) :=
        ih _ _ _ _ _ body (scope_many s ps vs vs l l) j (agree_many (choice h).1 vs l)
      rw [eraseArms]
      cases sc <;> cases v <;> simp only [dispatch,findMatchingPureAlt] <;> try exact restOk
      · rename_i tag fs
        by_cases eq : (tag == t && ps.length == fs.length) = true
        · rw [ite_eq_left eq,ite_eq_left eq]
          exact arm fs (by simpa using (Bool.and_eq_true _ _ |>.mp eq).2)
        · rw [ite_eq_right eq,ite_eq_right eq]; exact restOk
      · rename_i m
        by_cases eq : (m == t.toUInt64 && ps.isEmpty) = true
        · rw [ite_eq_left eq,ite_eq_left eq]
          have hp : ps = [] := by simpa using (Bool.and_eq_true _ _ |>.mp eq).2
          subst ps
          exact arm [] rfl
        · rw [ite_eq_right eq,ite_eq_right eq]; exact restOk

private theorem erase_cases (t : Table) (b : List Nat) (x : Nat) (as : List AnfAlt)
    (d : Option AnfExp) : erase (row t) b (.cases x as d) =
      .cases x (eraseArms (row t) b as) (d.map (erase (row t) b)) := by cases d <;> rfl

private theorem exp_ok {ds : List AnfFunDecl} {n : Nat}
    (ih : Exp ds n) (rh : Rhs ds n) : Exp ds (n+1) := by
  intro b ρ σ js ks e s j h
  cases e <;> rw [uses] at h
  all_goals first | rw [erase_cases] | rw [erase]
  all_goals simp only [evalPureExp.eq_def (n+1)]
  case ret => exact read h
  case tailCall f as => exact direct_ok (n := n) (call_ok ih) s f as h
  case dup | drop | dropReuse => exact ih _ _ _ _ _ _ s j (seq h).2
  case letVal x r body rep =>
    rw [rh _ _ _ _ s (seq h).1]
    split
    next v _ => exact ih _ _ _ _ _ _ (scope_bind s x v v) j (agree_bind (seq h).2 v)
    next => rfl
  case ifScalar a l r =>
    rw [read (seq h).1]
    split
    next =>
      split
      · exact ih _ _ _ _ _ _ s j (choice (seq h).2).1
      · exact ih _ _ _ _ _ _ s j (choice (seq h).2).2
    next => rfl
  case reset tok x k vs body =>
    have he := read (seq h).1
    rw [evalPureAtom,evalPureAtom] at he
    rw [he]
    split
    next _ fs _ =>
      split
      next ok =>
        simp only [Bool.and_eq_true,beq_iff_eq] at ok
        have l := ok.2.trans ok.1.symm
        exact ih _ _ _ _ _ _ (scope_many s vs fs fs l l) j (agree_many (seq h).2 fs l)
      next => rfl
    next => rfl
  case cases x as d =>
    have he := read (seq h).1
    rw [evalPureAtom,evalPureAtom] at he
    rw [he]
    cases σ.lookup? x with
    | none => rfl
    | some v =>
      cases d with
      | none => exact arms_ok ih s j v as none (choice (seq h).2).1
      | some deflt =>
        have fall := ih _ _ _ _ _ deflt s j (choice (seq h).2).2
        have hh := arms_ok ih s j v as (evalPureExp n ds ρ js deflt) (choice (seq h).2).1
        rw [fall] at hh
        simp only [dispatch] at hh
        simp only [fall]
        exact hh
  case jp i ps l r =>
    apply ih _ _ _ _ _ r s _ (seq h).2
    intro k
    simp only [List.find?_cons]
    split
    · exact .some ⟨rfl,b,s,fun x ne => (many_zero _).mp ((seq h).1 x ne),rfl⟩
    · exact j k
  case jmp i as =>
    rw [unknown h]
    have rel := j i
    generalize js.find? _ = a at *
    generalize ks.find? _ = c at *
    cases rel with
    | none => rfl
    | @some p q hr =>
      obtain ⟨hp,b',sc,ag,eq⟩ := hr
      cases evalPureAtoms σ as with
      | none => rfl
      | some vs =>
        simp only [eq,← hp]
        split
        next len =>
          have l : p.params.length = vs.length := by simpa using len
          exact ih _ _ _ _ _ _ (scope_many sc p.params vs vs l l) j (agree_many ag vs l)
        next => rfl

private theorem simulation (ds : List AnfFunDecl) (n : Nat) :
    Exp ds n ∧ Rhs ds n ∧ Apply ds n := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    exact ⟨exp_ok ih.1 ih.2.1,rhs_ok (call_ok ih.1) ih.2.2,apply_ok (call_ok ih.1) ih.2.2⟩

end Demand

/-- Same observation at every fuel, including failures, unbound operands,
    higher-order callers, and calls through recursive groups. -/
theorem eliminateAbsentParams_sound (m : AnfModule) (fuel : Nat) (vs : List PureVal) :
    evalPureModule fuel (eliminateAbsentParams m) vs = evalPureModule fuel m vs := by
  simp only [eliminateAbsentParams, Demand.workers_eq]
  exact (Demand.call_ok (Demand.simulation m.funcs fuel).1 m.entryFunc vs vs
    (Demand.related_refl _ _)).symm

namespace Demand

/-- Keep the table alongside the rewritten code until ownership seeding.
    Packing changes arities, so the summary must be consumed before packing. -/
def prepare (m : AnfModule) : AnfModule × Table :=
  let t := analyze m.funcs
  (⟨workers m.funcs t,m.entryFunc⟩,t)

private def relay : AnfModule :=
  ⟨[{name := "left", params := [(0,.owned),(1,.owned),(2,.owned)]
     body := .ifScalar (.var 0) (.tailCall 1 [.var 0,.var 1,.var 2]) (.ret (.var 2))},
    {name := "right", params := [(0,.owned),(1,.owned),(2,.owned)]
     body := .letVal 3 (.directCall 0 [.scalar 0,.var 1,.var 2]) (.ret (.var 3))}],0⟩

set_option maxRecDepth 8192 in
theorem mutual_absence :
    analyze relay.funcs = [[.usedOnce,.absent,.usedOnce],[.absent,.absent,.usedOnce]] ∧
    (eliminateAbsentParams relay).funcs[0]!.body =
      .ifScalar (.var 0) (.tailCall 1 [.scalar 0,.scalar 0,.var 2]) (.ret (.var 2)) ∧
    (eliminateAbsentParams relay).funcs[1]!.body =
      .letVal 3 (.directCall 0 [.scalar 0,.scalar 0,.var 2]) (.ret (.var 3)) ∧
    evalPureModule 12 (eliminateAbsentParams relay)
      [.scalar 1,.ctor 3 [.array [.scalar 9]],.scalar 42] = some (.scalar 42) :=
  ⟨rfl,rfl,rfl,rfl⟩

/- #tooth. One use on the cold arm is live. Sequential calls add, arms
    join, recursive accumulation saturates and an open lookup stays open. -/
set_option maxRecDepth 8192 in
theorem tooth_rare :
    let f := fun e => AnfFunDecl.mk "test" [(0,.owned)] e 4 {} none
    let cold := f (.cases 7 [.mk 23 true [] (.ret (.var 0))] (some (.ret (.scalar 1))))
    let twice := f (.letVal 2 (.directCall 0 [.var 0]) (.tailCall 0 [.var 0]))
    let loop := f (.ifScalar (.var 0) (.tailCall 2 [.var 0]) (.ret (.scalar 5)))
    analyze [cold,twice,loop] = [[.usedOnce],[.usedMany],[.usedMany]] ∧
    uses (row []) (.ifScalar (.scalar 0) (.ret (.var 1)) (.ret (.var 1))) 1 = .usedOnce ∧
    eraseArgs [] [.absent] [.var 17] = [.var 17] ∧
    eraseArgs [0] [.usedOnce] [.var 0] = [.var 0] ∧
    tagScalar 0 = erasedScalarWord :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Demand

/-! ## Typed nested products

The layout of each child is its standalone physical order. Stable partition
is applied once more to the concatenation, since two mixed children need
not form a legal scanned prefix when simply concatenated. Tags never serve
as type identifiers. -/
namespace Unpack

inductive Kind where
  | scanned | tagged | wide
  deriving Inhabited, Repr, DecidableEq

def Kind.raw (k : Kind) := k != .scanned

inductive Shape where
  | leaf (kind : Kind)
  | product (tag : UInt16) (kinds : List Kind)
  deriving Inhabited, Repr, DecidableEq

def Shape.kinds : Shape → List Kind
  | .leaf k => [k]
  | .product _ ks => ks

def mask (plan : List Shape) : List Bool :=
  (plan.flatMap Shape.kinds).map Kind.raw

def slots (plan : List Shape) (field : Nat) : List Nat :=
  let offset := ((plan.take field).flatMap Shape.kinds).length
  let width := (plan[field]?.map Shape.kinds).getD [] |>.length
  (List.range width).map fun i => physicalField (mask plan) (offset + i)

/-- Each chunk carries its arity by construction. These are the operands
    of the nested boxes before allocating anything. -/
inductive Field where
  | leaf (k : Kind) (a : AnfAtom)
  | product (tag : UInt16) (words : List (Kind × AnfAtom))
  deriving Inhabited, Repr

def Field.shape : Field → Shape
  | .leaf k _ => .leaf k
  | .product t xs => .product t (xs.map Prod.fst)

def Field.atoms : Field → List AnfAtom
  | .leaf _ a => [a]
  | .product _ xs => xs.map Prod.snd

def Field.eval (ρ : PureEnv) : Field → Option PureVal
  | .leaf _ a => evalPureAtom ρ a
  | .product t xs => (evalPureAtoms ρ (xs.map Prod.snd)).map (.ctor t)

def nested (ρ : PureEnv) : List Field → Option (List PureVal)
  | [] => some []
  | f::fs => do return (← f.eval ρ) :: (← nested ρ fs)

/-- Read a word of an object via the same projection operation as ANF. -/
def project (o : PureVal) (slot : Nat) :=
  evalPureRhs 1 [] [(0,o)] (.projField 0 slot)

def restore (o : PureVal) (plan : List Shape) : Nat → List Shape → Option (List PureVal)
  | _, [] => some []
  | i, sh::ss => do
    let xs ← (slots plan i).mapM (project o)
    let v ← match sh with
      | .leaf _ => xs.head?
      | .product t _ => some (.ctor t xs)
    return v :: (← restore o plan (i+1) ss)

/-- Observable constructor, with logical fields reconstructed by consumers.
    This is a specification. No readback or comparison runs in the compiler. -/
def observe (plan : List Shape) : PureVal → Option PureVal
  | .ctor tag payload => (restore (.ctor tag payload) plan 0 plan).map (.ctor tag)
  | _ => none

end Unpack

open Unpack

def unpackNestedProducts (tag : UInt16) (fs : List Field) : AnfRhs :=
  .ctorBox tag (orderFields (mask (fs.map Field.shape)) (fs.flatMap Field.atoms))

namespace Unpack

private theorem width (fs : List Field) :
    (fs.flatMap Field.atoms).length = (mask (fs.map Field.shape)).length := by
  unfold mask
  rw [List.length_map]
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [Field.atoms, Field.shape, Shape.kinds, ih]

private theorem eval_len {ρ : PureEnv} {as : List AnfAtom} {vs : List PureVal}
    (h : evalPureAtoms ρ as = some vs) : as.length = vs.length := by
  induction as generalizing vs with
  | nil => cases h; rfl
  | cons a as ih =>
    rw [evalPureAtoms] at h
    split at h <;> try contradiction
    next _ ht => cases h; exact congrArg Nat.succ (ih ht)

private theorem eval_at {ρ : PureEnv} {as : List AnfAtom} {vs : List PureVal}
    (h : evalPureAtoms ρ as = some vs) (i : Nat) (hi : i < as.length) :
    evalPureAtom ρ as[i] = some (vs[i]'(by rw [← eval_len h]; exact hi)) := by
  induction as generalizing i vs with
  | nil => contradiction
  | cons a as ih =>
    rw [evalPureAtoms] at h
    split at h <;> try contradiction
    next ha ht =>
      cases h
      cases i with
      | zero => exact ha
      | succ i => exact ih ht i (Nat.lt_of_succ_lt_succ hi)

private theorem eval_success {ρ : PureEnv} {as : List AnfAtom}
    (h : ∀ a ∈ as, ∃ v, evalPureAtom ρ a = some v) :
    ∃ vs, evalPureAtoms ρ as = some vs := by
  induction as with
  | nil => exact ⟨[],rfl⟩
  | cons a as ih =>
    obtain ⟨v,hv⟩ := h a (by simp)
    obtain ⟨vs,hs⟩ := ih (fun b hb => h b (by simp [hb]))
    exact ⟨v::vs,by rw [evalPureAtoms,hv,hs]⟩

private theorem reorder_eval (ρ : PureEnv) (raw : List Bool) (as : List AnfAtom)
    (l : as.length = raw.length) :
    evalPureAtoms ρ (orderFields raw as) = (evalPureAtoms ρ as).map (orderFields raw) := by
  cases h : evalPureAtoms ρ as with
  | none =>
    cases e : evalPureAtoms ρ (orderFields raw as) with
    | none => rfl
    | some ws =>
      have all (a : AnfAtom) (ha : a ∈ as) : ∃ v, evalPureAtom ρ a = some v := by
        obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
        have q := orderFields_project raw as l i hi
        rw [List.getElem?_eq_getElem hi] at q
        obtain ⟨j,hj⟩ := List.getElem?_eq_some_iff.mp q
        rw [← hj]
        exact ⟨_,eval_at e _ j⟩
      obtain ⟨_,hv⟩ := eval_success all
      rw [h] at hv
      contradiction
  | some vs =>
    have perm := (permuteCtorFields_sound raw).1
    have good : ∀ i ∈ permuteCtorFields raw, i < as.length := fun i hi =>
      l.symm ▸ List.mem_range.mp (perm.mem_iff.mp hi)
    simp only [Option.map_some,orderFields]
    generalize permuteCtorFields raw = js at good ⊢
    induction js with
    | nil => rfl
    | cons i is ih =>
      have a := good i (by simp)
      have v : i < vs.length := by rw [← eval_len h]; exact a
      simp only [List.map_cons,evalPureAtoms,getElem!_pos as i a,getElem!_pos vs i v,
        eval_at h i a, ih (fun j hj => good j (by simp [hj]))]

private theorem split_fields {ρ : PureEnv} (a b : List AnfAtom) {vs : List PureVal}
    (h : evalPureAtoms ρ (a ++ b) = some vs) :
    ∃ xs ys, evalPureAtoms ρ a = some xs ∧ evalPureAtoms ρ b = some ys ∧ vs = xs ++ ys := by
  induction a generalizing vs with
  | nil => exact ⟨[],vs,rfl,h,rfl⟩
  | cons p ps ih =>
    rw [List.cons_append,evalPureAtoms] at h
    split at h <;> try contradiction
    next v _ hv ht =>
      cases h
      obtain ⟨xs,ys,hx,hy,rfl⟩ := ih ht
      exact ⟨v::xs,ys,by rw [evalPureAtoms,hv,hx],hy,rfl⟩

private theorem field_len (f : Field) : f.atoms.length = f.shape.kinds.length := by
  cases f <;> simp [Field.atoms,Field.shape,Shape.kinds]

private theorem field_eval {ρ : PureEnv} (f : Field) {xs : List PureVal}
    (h : evalPureAtoms ρ f.atoms = some xs) :
    (match f.shape with | .leaf _ => xs.head? | .product t _ => some (.ctor t xs)) =
    f.eval ρ ∧ ∃ x, f.eval ρ = some x := by
  cases f with
  | product t ws =>
    simp only [Field.atoms] at h
    simp [Field.eval,Field.shape,h]
  | leaf k a =>
    simp only [Field.atoms,evalPureAtoms] at h
    cases ha : evalPureAtom ρ a <;> rw [ha] at h <;> cases h
    simp [Field.eval,Field.shape,ha]

private theorem nested_success {ρ : PureEnv} {fs : List Field} {vs : List PureVal}
    (h : nested ρ fs = some vs) : ∃ xs, evalPureAtoms ρ (fs.flatMap Field.atoms) = some xs := by
  apply eval_success
  intro a ha
  obtain ⟨f,hf,ha'⟩ := List.mem_flatMap.mp ha
  clear ha

  have ok : ∃ v, f.eval ρ = some v := by
    induction fs generalizing vs with
    | nil => contradiction
    | cons g gs ih =>
      rw [nested] at h
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
      obtain ⟨x,he,y,hs,_⟩ := h
      rcases List.mem_cons.mp hf with rfl | mem
      · exact ⟨_,he⟩
      · exact ih hs mem
  obtain ⟨v,hv⟩ := ok
  cases f with
  | leaf k b =>
    simp only [Field.atoms,List.mem_singleton] at ha'
    subst a
    exact ⟨v,hv⟩
  | product t xs =>
    obtain ⟨ws,hw,_⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha'
    exact ⟨_,eval_at hw i hi⟩

private theorem read_slots (obj : PureVal) (ids : List Nat) (xs : List PureVal)
    (len : ids.length = xs.length)
    (ok : ∀ i, (hi : i < ids.length) → project obj ids[i] = xs[i]?) :
    ids.mapM (project obj) = some xs := by
  induction ids generalizing xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons i ids ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have hx : project obj i = some x := ok 0 (by simp)
      have hs := ih xs (Nat.succ.inj len) (fun j h => ok (j+1) (Nat.succ_lt_succ h))
      simp [List.mapM_cons,hx,hs]

private theorem restore_ok (ρ : PureEnv) (o : PureVal) (pre : List Shape)
    (fs : List Field) (vs : List PureVal) (h : evalPureAtoms ρ (fs.flatMap Field.atoms) = some vs)
    (ok : ∀ i, i < vs.length →
      project o (physicalField (mask (pre ++ fs.map Field.shape))
        ((pre.flatMap Shape.kinds).length + i)) = vs[i]?) :
    restore o (pre ++ fs.map Field.shape) pre.length (fs.map Field.shape) = nested ρ fs := by
  induction fs generalizing pre vs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨xs,ys,hx,hy,rfl⟩ := split_fields f.atoms (fs.flatMap Field.atoms) h
    have len := (field_len f).symm.trans (eval_len hx)
    let plan := pre ++ (f::fs).map Field.shape
    have slots_eq : slots plan pre.length =
        (List.range xs.length).map (fun i =>
          physicalField (mask plan) ((pre.flatMap Shape.kinds).length + i)) := by
      simp [slots,plan,List.getElem?_append_right,len]
    have reads : (slots plan pre.length).mapM (project o) = some xs := by
      apply read_slots
      · simp [slots_eq]
      · intro i hi
        rw [slots_eq] at hi
        simp only [List.length_map,List.length_range] at hi
        have q := ok i (by simp; omega)
        rw [List.getElem?_append_left hi] at q
        simpa only [slots_eq,List.getElem_map,List.getElem_range] using q
    have tail := ih (pre ++ [f.shape]) ys hy (by
      intro i hi
      have q := ok (xs.length+i) (by simp [hi])
      rw [List.getElem?_append_right (by omega)] at q
      simpa [len,Nat.add_assoc] using q)
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at tail
    rw [List.map_cons,restore,nested]
    change (slots plan pre.length).mapM (project o) = some xs at reads
    unfold plan at reads
    rw [List.map_cons] at reads
    obtain ⟨eq,v,hv⟩ := field_eval f hx
    cases sh : f.shape <;> rw [sh] at eq <;>
      simp only [reads,Option.bind_eq_bind,Option.bind_some,sh,hv,tail] <;>
      simp_all only [hv,Option.some.injEq,Option.bind_some]

end Unpack

/-- The actual ctorBox and its projection sequence implement the original
    nested constructor, even when one of the operands fails to evaluate. -/
theorem unpackNestedProducts_sound (ds : List AnfFunDecl) (ρ : PureEnv) (n : Nat)
    (tag : UInt16) (fs : List Field) :
    (evalPureRhs (n+1) ds ρ (unpackNestedProducts tag fs)).bind
      (observe (fs.map Field.shape)) = (nested ρ fs).map (.ctor tag) := by
  rw [unpackNestedProducts,evalPureRhs,reorder_eval ρ _ _ (width fs)]
  cases h : evalPureAtoms ρ (fs.flatMap Field.atoms) with
  | none =>
    cases he : nested ρ fs with
    | none => rfl
    | some vs =>
      obtain ⟨_,hv⟩ := nested_success he
      rw [h] at hv
      contradiction
  | some vs =>
    simp only [Option.map_some,Option.bind_some,observe]
    congr 1
    apply restore_ok ρ _ [] fs vs h
    intro i hi
    simp only [List.flatMap_nil,List.length_nil,Nat.zero_add,List.nil_append]
    exact orderFields_project _ vs ((eval_len h).symm.trans (width fs)) i hi

namespace Unpack

/-- Pattern binders and constructor operands share their physical order. -/
def binders (plan : List Shape) (xs : List Nat) := orderFields (mask plan) xs

theorem cases_sound (plan : List Shape) (tag : UInt16) (xs : List Nat)
    (vs : List PureVal) (body : AnfExp)
    (hx : xs.length = (mask plan).length) (hv : vs.length = (mask plan).length) :
    findMatchingPureAlt (.ctor tag (orderFields (mask plan) vs))
      [.mk tag false (binders plan xs) body] =
        some (binders plan xs,orderFields (mask plan) vs,body) ∧
    ∀ i, i < xs.length →
      (binders plan xs)[physicalField (mask plan) i]? = xs[i]? ∧
      (orderFields (mask plan) vs)[physicalField (mask plan) i]? = vs[i]? := by
  constructor
  · simp [findMatchingPureAlt,binders,orderFields]
  · intro i hi
    exact ⟨orderFields_project _ xs hx i hi,orderFields_project _ vs hv i (by omega)⟩

private def mixed : List Field :=
  [.product 0 [(.scanned,.var 0),(.wide,.scalar 5)],
   .leaf .tagged (.scalar 6), .product 0 [(.scanned,.var 1),(.wide,.scalar 9)]]

theorem mixed_products :
    unpackNestedProducts 7 mixed =
      .ctorBox 7 [.var 0,.var 1,.scalar 5,.scalar 6,.scalar 9] ∧
    slots (mixed.map Field.shape) 2 = [1,4] ∧
    binders (mixed.map Field.shape) [10,11,12,13,14] = [10,13,11,12,14] ∧
    (evalPureRhs 1 [] [(0,.array []),(1,.ctor 2 [])] (unpackNestedProducts 7 mixed)).bind
        (observe (mixed.map Field.shape)) =
      some (.ctor 7 [.ctor 0 [.array [],.scalar 5],.scalar 6,.ctor 0 [.ctor 2 [],.scalar 9]]) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- #tooth. Missing operands cannot be replaced by a default word. A
    match using the old nested arity cannot accept the physical payload. -/
theorem tooth_layout :
    evalPureRhs 1 [] [] (unpackNestedProducts 7 mixed) = none ∧
    slots (mixed.map Field.shape) 3 = [] ∧
    findMatchingPureAlt (.ctor 7 [.array [],.ctor 2 [],.scalar 5,.scalar 6,.scalar 9])
      [.mk 7 false [0,1,2] (.ret (.var 1))] = none :=
  ⟨rfl,rfl,rfl⟩

end Unpack
end Sinter.Perceus
