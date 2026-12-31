-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.AnfRegion

/-! Appending declarations can make an invalid PAP supplied by the caller
callable. Track the formals which may contain such a value. A successful
analysis proves exact independence of an arbitrary suffix, at every fuel.
The mask inference is only a heuristic. Only the final flow constraints
matter to the proof. -/
set_option autoImplicit false
namespace Sinter.Perceus.Relocate
open CallArity

def rhs (σ : Nat → Nat) : AnfRhs → AnfRhs
  | .directCall f xs => .directCall (σ f) xs
  | .mkPap f n xs => .mkPap (σ f) n xs
  | r => r

mutual
def edit (σ : Nat → Nat) : AnfExp → AnfExp
  | .letVal x r b rep => .letVal x (rhs σ r) (edit σ b) rep
  | .ifScalar c l h => .ifScalar c (edit σ l) (edit σ h)
  | .jp j ps a b => .jp j ps (edit σ a) (edit σ b)
  | .cases x as d => .cases x (editArms σ as) (match d with
    | none => none | some b => some (edit σ b))
  | .tailCall f xs => .tailCall (σ f) xs
  | .dup x b => .dup x (edit σ b)
  | .drop x b => .drop x (edit σ b)
  | .reset t x n ps b => .reset t x n ps (edit σ b)
  | .dropReuse x b => .dropReuse x (edit σ b)
  | .ret a => .ret a
  | .jmp j xs => .jmp j xs
def editArms (σ : Nat → Nat) : List AnfAlt → List AnfAlt
  | [] => []
  | .mk t sc vs b :: as => .mk t sc vs (edit σ b) :: editArms σ as
end

theorem findJp (σ : Nat → Nat) (js : Stack) (j : Nat) :
    (js.map fun q => {q with jpBody := edit σ q.jpBody}).find? (·.jpId == j) =
      (js.find? (·.jpId == j)).map fun q => {q with jpBody := edit σ q.jpBody} := by
  induction js with
  | nil => rfl
  | cons q js ih =>
    simp only [List.map_cons,List.find?]
    split <;> simp [ih]

theorem findAlt (σ : Nat → Nat) (v : PureVal) (as : List AnfAlt) :
    findMatchingPureAlt v (editArms σ as) =
      (findMatchingPureAlt v as).map fun (ps,vs,b) => (ps,vs,edit σ b) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | mk t sc ps b =>
      cases sc <;> cases v <;> simp only [editArms,findMatchingPureAlt,ih] <;> try rfl
      all_goals split <;> rfl

@[simp] theorem rhs_id (r : AnfRhs) : rhs id r = r := by cases r <;> rfl

mutual
theorem edit_id : ∀ e, edit id e = e
  | .letVal _ _ b _ => by rw [edit,rhs_id,edit_id b]
  | .jp _ _ l r | .ifScalar _ l r => by rw [edit,edit_id l,edit_id r]
  | .cases _ as none => by rw [edit,editArms_id as]
  | .cases _ as (some b) => by rw [edit,editArms_id as]; simp only [edit_id b]
  | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => by rw [edit,edit_id b]
  | .ret _ | .jmp .. | .tailCall .. => by rfl
theorem editArms_id : ∀ as, editArms id as = as
  | [] => rfl
  | .mk _ _ _ e :: as => by rw [editArms,edit_id e,editArms_id as]
end

end Sinter.Perceus.Relocate

namespace Sinter.Perceus.PrivateSlots
open Relocate
open CallArity

abbrev Mask := Array Vars
abbrev Requests := List (Nat × List Bool)

def dirty (s : Vars) : AnfAtom → Bool
  | .var x => s.contains x
  | .scalar _ => false

def mark (s : Vars) (x : Nat) (b : Bool) := if b then x::s else s

def flags : Vars → List Bool → Vars
  | x::xs, b::bs => mark (flags xs bs) x b
  | _,_ => []

def params (d : AnfFunDecl) := d.params.map Prod.fst

/-- An array update or projected read may forward an argument, even
    when the optimizer is applied to a module with arbitrary inputs. -/
def forwards : RuntimeOp → Bool
  | .arrayPop | .flat .. => true
  | _ => false

def taint (s : Vars) : AnfRhs → Bool
  | .runtimeCall op xs => forwards op && xs.any (dirty s)
  | .prim .. | .arrayLen .. | .arrayReserve .. | .directCall .. | .applyN .. => false
  | .atom a => dirty s a
  | .projField x _ | .arrayGet x .. | .arraySwapCow x .. => s.contains x
  | .arrayReplicate _ a => dirty s a
  | .arraySetCow x _ a | .arrayPushCow x a => s.contains x || dirty s a
  | .mkPap .. | .dispatch .. | .papData .. | .readResult .. | .returnFields .. => false
  | .ctorBox _ xs | .reuseCtor _ _ xs | .mkArray xs => xs.any (dirty s)

def forbid (n : Nat) (b : Bool) : Requests := if b then [(n,[])] else []

def request (σ : Nat → Nat) (n : Nat) (s : Vars) : AnfRhs → Requests
  | .dispatch .. | .papData .. | .readResult .. | .returnFields .. => [(n,[])]
  | .directCall f as => [(f,as.map (dirty s))]
  | .applyN a as => forbid n (dirty s a || as.any (dirty s))
  | .mkPap f ar cs => if σ f = f ∧ cs.length ≤ ar then [(f,cs.map (dirty s))] else [(n,[])]
  | _ => []

mutual
def flow (σ : Nat → Nat) (n : Nat) (s : Vars) : AnfExp → Requests
  | .letVal x r b _ => request σ n s r ++ flow σ n (mark s x (taint s r)) b
  | .ret a => forbid n (dirty s a)
  | .tailCall f as => [(f,as.map (dirty s))]
  | .ifScalar _ a b | .jp _ _ a b => flow σ n s a ++ flow σ n s b
  | .jmp _ as => forbid n (as.any (dirty s))
  | .cases x alts d => arms σ n s (s.contains x) alts ++
    match d with | some b => flow σ n s b | none => []
  | _ => [(n,[])]
def arms (σ : Nat → Nat) (n : Nat) (s : Vars) (b : Bool) : List AnfAlt → Requests
  | [] => []
  | .mk _ _ ps e :: as => flow σ n (if b then ps ++ s else s) e ++ arms σ n s b as
end

@[noinline] private def collectRequests (σ : Nat → Nat) (n : Nat) (ds : Table) (a : Mask) :=
  ds.zipIdx.flatMap fun (d,f) => flow σ n (a[f]?.getD []) d.body

def requests (σ : Nat → Nat) (ds : Table) (root : Nat) (a : Mask) : Requests :=
  (root, List.replicate ((ds[root]?.map params).getD []).length true) ::
  collectRequests σ ds.length ds a

def accepts (ds : Table) (a : Mask) (r : Nat × List Bool) : Bool :=
  match ds[r.1]? with
  | none => false
  | some d => (flags (params d) r.2).all (a[r.1]?.getD []).contains

private def acceptsAt (rows : Array AnfFunDecl) (a : Mask) (r : Nat × List Bool) : Bool :=
  match rows[r.1]? with
  | none => false
  | some d => (flags (params d) r.2).all (a[r.1]?.getD []).contains

private theorem acceptsAt_eq (ds : Table) (a : Mask) :
    acceptsAt ds.toArray a = accepts ds a := by
  funext r
  simp only [acceptsAt, accepts, List.getElem?_toArray]

/-- Keep one lookup array for all rounds. A request for the out-of-range
sentinel forbids the plan. Adding more tainted arguments cannot repair it. -/
private def inferRows (σ : Nat → Nat) (ds : Table) (entry : Nat)
    (rows : Array AnfFunDecl) (eq : rows = ds.toArray) :
    Nat → Mask → Option { a : Mask // (requests σ ds entry a).all (accepts ds a) = true }
  | 0,_ => none
  | k+1,a =>
    let rs := requests σ ds entry a
    if h : rs.all (acceptsAt rows a) then
      some ⟨a,by rw [eq, acceptsAt_eq] at h; exact h⟩
    else if rs.any (fun r => r.1 >= rows.size) then none else
    let next := rs.foldl (init := a) fun acc (f,bs) =>
      if !bs.any id then acc else
      match rows[f]? with
      | none => acc
      | some d => acc.modify f fun old => (flags (params d) bs ++ old).eraseDups
    if next == a then none else inferRows σ ds entry rows eq k next

def infer (σ : Nat → Nat) (ds : Table) (entry : Nat) :=
  inferRows σ ds entry ds.toArray rfl

abbrev Domain := Table × Mask × (Nat → Nat)

inductive Clean (n : Domain) : PureVal → Prop where
  | scalar (x) : Clean n (.scalar x)
  | ctor {xs} (t) : (∀ v ∈ xs, Clean n v) → Clean n (.ctor t xs)
  | array {xs} : (∀ v ∈ xs, Clean n v) → Clean n (.array xs)
  | pap {xs : List PureVal} {f : Nat} {d : AnfFunDecl} (ar : Nat) :
      n.1[f]? = some d → n.2.2 f = f → xs.length ≤ ar →
      (∀ (i x : Nat) (v : PureVal), (params d)[i]? = some x → x ∉ n.2.1[f]?.getD [] →
        xs[i]? = some v → Clean n v) → Clean n (.pap f ar xs)

variable {ds extra : Table} {σ : Nat → Nat} {a : Mask} {n : Domain} {x : Nat} {s ps : Vars} {ρ : PureEnv}
  {xs : List PureVal} {v : PureVal} {as : List AnfAtom} {b : Bool}

def Valid (n : Domain) (s : Vars) (ρ : PureEnv) :=
  ∀ x, x ∉ s → ∀ v, ρ.lookup? x = some v → Clean n v

def All (n : Domain) (xs : List PureVal) := ∀ v ∈ xs, Clean n v

def Ok (ds : Table) (a : Mask) (rs : Requests) := rs.all (accepts ds a) = true

@[simp] theorem ok_split (u w : Requests) :
    Ok ds a (u ++ w) ↔ Ok ds a u ∧ Ok ds a w := by simp [Ok]

@[simp] theorem ok_forbid : Ok ds a (forbid ds.length b) ↔ b = false := by
  cases b <;> simp [Ok,forbid,accepts]

theorem Valid.more (h : Valid n s ρ) (hs : ∀ y ∈ s, y ∈ ps) : Valid n ps ρ :=
  fun y hy => h y (fun m => hy (hs y m))

theorem Valid.add (h : Valid n s ρ) (x : Nat) (hv : b = false → Clean n v) :
    Valid n (mark s x b) (ρ.bind x v) := by
  intro y hy w hw
  rw [lookup] at hw
  split at hw
  · subst y; cases hw; apply hv; cases b <;> simp_all [mark]
  · exact h y (by cases b <;> simp_all [mark]) w hw

theorem Valid.many (h : Valid n s ρ) (ps : Vars) (hv : b = false → All n xs) :
    Valid n (if b then ps ++ s else s) (ρ.bindMany ps xs) := by
  induction ps generalizing s ρ xs with
  | nil => simpa [PureEnv.bindMany] using h
  | cons x ps ih =>
    cases xs with
    | nil => apply h.more; intro y hy; split <;> simp [hy]
    | cons v vs =>
      apply (ih (h.add x (fun e => hv e _ (by simp))) (xs := vs)
        (fun e w hw => hv e w (by simp [hw]))).more
      cases b <;> simp [mark] <;> grind

theorem Valid.atom (h : Valid n s ρ) {u : AnfAtom} (ha : evalPureAtom ρ u = some v)
    (hb : dirty s u = false) : Clean n v := by
  cases u with
  | var i => exact h i (by simpa [dirty] using hb) _ ha
  | scalar => cases ha; constructor

theorem Valid.atoms (h : Valid n s ρ) (ha : evalPureAtoms ρ as = some xs)
    (hb : as.any (dirty s) = false) : All n xs := by
  induction as generalizing xs with
  | nil => cases ha; simp [All]
  | cons u us ih =>
    rw [evalPureAtoms] at ha
    split at ha <;> try contradiction
    next hu hv =>
      cases ha
      simp at hb
      intro v m
      rcases List.mem_cons.mp m with rfl|m
      · exact h.atom hu hb.1
      · exact ih hv (by simpa using hb.2) _ m

def Fits (n : Domain) (s ps : Vars) (xs : List PureVal) :=
  ∀ (i x : Nat) (v : PureVal), ps[i]? = some x → x ∉ s → xs[i]? = some v → Clean n v

theorem Fits.bind (h : Fits n s ps xs) (valid : Valid n s ρ) :
    Valid n s (ρ.bindMany ps xs) := by
  induction ps generalizing ρ xs with
  | nil => exact valid
  | cons x ps ih =>
    cases xs with
    | nil => exact valid
    | cons v vs =>
      apply ih (xs := vs) (by
        intro i y w hy m hw
        exact h (i+1) y w hy m hw)
      intro y hy w hw
      rw [lookup] at hw
      split at hw
      · subst y; cases hw; exact h 0 _ _ rfl hy rfl
      · exact valid _ hy _ hw

theorem Valid.pass (h : Valid n s ρ) (ps : Vars) (ha : evalPureAtoms ρ as = some xs)
    {mask : Vars} (ok : ∀ x ∈ flags ps (as.map (dirty s)), x ∈ mask) :
    Fits n mask ps xs := by
  induction ps generalizing as xs with
  | nil => simp [Fits]
  | cons x ps ih =>
    cases as with
    | nil => cases ha; simp [Fits]
    | cons z zs =>
      rw [evalPureAtoms] at ha
      split at ha <;> try contradiction
      next hz hs =>
        cases ha
        simp only [List.map_cons,flags] at ok
        intro i y v hy m hv
        cases i with
        | zero =>
          cases hy; cases hv
          apply h.atom hz
          cases he : dirty s z with
          | false => rfl
          | true => exact False.elim (m (ok _ (by simp [mark,he])))
        | succ i =>
          apply ih hs _ i _ _ hy m hv
          intro w hw; apply ok; unfold mark; split <;> simp [hw]

theorem on_call {f : Nat} {bs : List Bool} (h : Ok ds a [(f,bs)]) :
    ∃ d, ds[f]? = some d ∧ ∀ y ∈ flags (params d) bs, y ∈ a[f]?.getD [] := by
  simp only [Ok,List.all_cons,List.all_nil,Bool.and_true,accepts] at h
  split at h <;> try contradiction
  next d hd => exact ⟨d,hd,by simpa using h⟩

def Result (n : Domain) (b : Bool) (x y : Option PureVal) :=
  x = y ∧ ∀ v, x = some v → b = false → Clean n v

theorem fail (n b) : Result n b none none := ⟨rfl,by simp⟩

theorem scalar (n b z) : Result n b (some (.scalar z)) (some (.scalar z)) :=
  ⟨rfl,by intro v h _; cases h; constructor⟩

theorem clean_payload (x : NatPayload) : Clean n (.ofPayload x) := by
  cases x with
  | small => constructor
  | boxed ds =>
    apply Clean.ctor
    simp only [List.mem_map]
    rintro _ ⟨_,_,rfl⟩; constructor

theorem clean_nat (x : Nat) : Clean n (.nat x) := clean_payload _

theorem All.get (h : All n xs) {i : Nat} (hv : xs[i]? = some v) : Clean n v :=
  h v (List.mem_of_getElem? hv)

theorem All.set (h : All n xs) (i : Nat) (hv : Clean n v) : All n (xs.set i v) := by
  intro w hw
  rcases List.mem_or_eq_of_mem_set hw with m|rfl
  · exact h w m
  · exact hv

private theorem cleanRows (k m : Nat) (h : All n xs) : All n (flatRows k m xs) := by
  induction m generalizing xs with
  | zero => simp [All,flatRows]
  | succ m ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact .ctor _ (fun _ e => h _ (List.mem_of_mem_take e))
    · exact ih (xs := xs.drop k) (fun _ e => h _ (List.mem_of_mem_drop e)) w hw

private theorem All.rest {x : PureVal} (h : All n (x::xs)) : All n xs :=
  fun _ e => h _ (List.mem_cons_of_mem _ e)

private theorem cleanFlat (k : Nat) (op : FlatOp) (h : All n xs)
    (hv : FlatOp.eval k op xs = some v) : Clean n v := by
  unfold FlatOp.eval at hv
  split at hv <;> try contradiction
  · cases hv; exact .array (by simp)
  · split at hv <;> try contradiction
    cases hv; exact .array (cleanRows _ _ h)
  · split at hv <;> try contradiction
    cases hv; apply Clean.array
    intro w hw
    rw [(List.mem_replicate.mp hw).2]
    exact .ctor _ h.rest
  · cases h _ (List.mem_cons_self ..) with
    | array hs =>
      split at hv <;> try contradiction
      cases hv; apply Clean.array
      intro w hw
      rcases List.mem_append.mp hw with hm|hm
      · exact hs _ hm
      · cases List.mem_singleton.mp hm; exact .ctor _ h.rest
  · cases h _ (List.mem_cons_self ..) with
    | array hs =>
      split at hv <;> try contradiction
      cases hv; split
      · exact .array (All.set hs _ (.ctor _ h.rest.rest))
      · exact .array hs
  · cases h _ (List.mem_cons_self ..) with
    | array hs =>
      split at hv
      · next ha hb => cases hv; exact .array ((All.set hs _ (All.get hs hb)).set _ (All.get hs ha))
      · cases hv; exact .array hs
  · cases h _ (List.mem_cons_self ..) with
    | array hs =>
      split at hv
      · next e => cases All.get hs e with | ctor _ hf => exact All.get hf hv
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hv; constructor
      · contradiction

theorem runtime (op : RuntimeOp) (arg : Option (List PureVal)) (hv : op.evalPure arg = some v) :
    (forwards op = true → ∀ xs, arg = some xs → All n xs) → Clean n v := by
  intro hp
  simp only [RuntimeOp.evalPure,Bind.bind,Option.bind_eq_some_iff] at hv
  obtain ⟨vs,ha,hv⟩ := hv
  split at hv <;> try contradiction
  · cases hv; exact clean_nat _
  · simp only [RuntimeOp.evalExact, Bind.bind, Option.bind_eq_some_iff] at hv
    obtain ⟨_,_,_,_,hv⟩ := hv
    cases hv; exact clean_nat _
  · simp only [RuntimeOp.evalNatEq, Bind.bind, Option.bind_eq_some_iff] at hv
    obtain ⟨_,_,_,_,hv⟩ := hv
    cases hv; constructor
  · obtain ⟨_,_,hv⟩ := Option.bind_eq_some_iff.mp hv
    cases hv; constructor
  · simp only [Option.bind_eq_some_iff] at hv
    obtain ⟨_,_,_,_,hv⟩ := hv
    cases hv; exact clean_payload _
  · simp only [Option.bind_eq_some_iff] at hv
    obtain ⟨_,_,_,_,hv⟩ := hv
    cases hv; constructor
  · cases hv
    apply Clean.array
    simp only [List.mem_map]
    rintro _ ⟨_,_,rfl⟩; constructor
  · cases hv; constructor
  · cases hv
    have h := hp rfl _ ha _ (List.mem_cons_self ..)
    cases h with
    | array hs =>
      apply Clean.array
      intro w hw
      rw [List.dropLast_eq_take] at hw
      exact hs _ (List.mem_of_mem_take hw)

  · split at hv <;> try contradiction
    exact cleanFlat _ _ (hp rfl _ ha) hv

theorem localClean {r : AnfRhs} (h : Valid (ds,a,σ) s ρ)
    (hr : Ok ds a (request σ ds.length s r)) (hl : (match r with
      | .directCall .. | .applyN .. => false | _ => true) = true)
    (k : Nat) (hv : evalPureRhs (k+1) ds ρ r = some v)
    (hb : taint s r = false) : Clean (ds,a,σ) v := by
  cases r <;> try contradiction
  case dispatch | papData | readResult | returnFields => simp [Ok,request,accepts] at hr
  all_goals simp only [evalPureRhs,Bind.bind,Option.bind_eq_some_iff] at hv
  all_goals simp only [taint,Bool.or_eq_false_iff] at hb
  case atom => exact h.atom hv hb
  case runtimeCall op xs =>
    apply runtime _ _ hv
    intro he _ ha
    exact h.atoms ha (by simpa [he] using hb)
  case prim => split at hv <;> cases hv <;> constructor
  case arrayLen => split at hv <;> cases hv <;> constructor
  case ctorBox | reuseCtor =>
    obtain ⟨_,he,eq⟩ := Option.map_eq_some_iff.mp hv
    subst v; exact .ctor _ (h.atoms he hb)
  case mkArray =>
    obtain ⟨_,he,eq⟩ := Option.map_eq_some_iff.mp hv
    subst v; exact .array (h.atoms he hb)
  case mkPap f ar cs =>
    obtain ⟨_,he,eq⟩ := Option.map_eq_some_iff.mp hv
    simp only [request] at hr
    split at hr
    · next le =>
      obtain ⟨d,hd,ok⟩ := on_call hr
      subst v
      refine .pap _ hd le.1 ?_ (h.pass _ he ok)
      have eq : ∀ (as : List AnfAtom) (vs : List PureVal),
          evalPureAtoms ρ as = some vs → vs.length = as.length := by
        intro as
        induction as with
        | nil => intro vs eq; cases eq; rfl
        | cons u us ih =>
          intro vs eq; rw [evalPureAtoms] at eq
          split at eq <;> try contradiction
          next ht => cases eq; simp [ih _ ht]
      rw [eq _ _ he]; exact le.2
    · simp [Ok,accepts] at hr
  case projField =>
    split at hv <;> try contradiction
    next he =>
      have hc := h _ (by simpa using hb) _ he
      cases hc with | ctor _ hx => exact All.get hx hv
  case arrayReserve =>
    obtain ⟨_,_,hv⟩ := hv
    split at hv <;> try contradiction
    cases hv; exact .array (by simp)
  case arrayReplicate =>
    obtain ⟨_,_,hv⟩ := hv
    split at hv <;> try contradiction
    next =>
      obtain ⟨_,he,hv⟩ := Option.bind_eq_some_iff.mp hv
      cases hv; apply Clean.array
      intro w hw
      rw [(List.mem_replicate.mp hw).2]
      exact h.atom he hb
  case arrayGet =>
    split at hv <;> try contradiction
    next es i he _ =>
      have hc := h _ (by simpa using hb) _ he
      cases hc with | array hx =>
        cases eq : es[i.toNat]? with
        | some w => rw [eq] at hv; cases hv; exact All.get hx eq
        | none =>
          rw [eq] at hv
          obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hv
          subst v; constructor
  case arraySetCow =>
    split at hv <;> try contradiction
    next he _ ha =>
      have hc := h _ (by simpa using hb.1) _ he
      cases hc with | array hx =>
        split at hv <;> cases hv
        · exact .array (All.set hx _ (h.atom ha hb.2))
        · exact .array hx
  case arrayPushCow =>
    split at hv <;> try contradiction
    next he ha =>
      have hc := h _ (by simpa using hb.1) _ he
      cases hc with | array hx =>
        cases hv; apply Clean.array
        intro w hw
        rcases List.mem_append.mp hw with m|m
        · exact hx _ m
        · cases List.mem_singleton.mp m; exact h.atom ha hb.2
  case arraySwapCow =>
    obtain ⟨_,he,hv⟩ := hv
    split at hv <;> try contradiction
    next =>
      have hc := h _ (by simpa using hb) _ he
      cases hc with | array hx =>
        obtain ⟨_,_,hv⟩ := Option.bind_eq_some_iff.mp hv
        split at hv <;> try contradiction
        obtain ⟨_,_,hv⟩ := Option.bind_eq_some_iff.mp hv
        split at hv <;> try contradiction
        split at hv
        · next ha hb => cases hv; exact .array ((All.set hx _ (All.get hx hb)).set _ (All.get hx ha))
        · cases hv; exact .array hx

theorem prefixLookup {f : Nat} {d : AnfFunDecl} (hd : ds[f]? = some d) (extra : Table) :
    (ds ++ extra)[f]? = some d := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd).choose,hd]

def StackOk (σ : Nat → Nat) (ds : Table) (a : Mask) (js : Stack) :=
  ∀ j ∈ js, ∃ s, Valid (ds,a,σ) s j.declEnv ∧ Ok ds a (flow σ ds.length s j.jpBody)

def BodiesOk (σ : Nat → Nat) (ds extra : Table) (a : Mask) (k : Nat) :=
  ∀ s ρ js e, Valid (ds,a,σ) s ρ → StackOk σ ds a js → Ok ds a (flow σ ds.length s e) →
    Result (ds,a,σ) false (E ds ρ js e k) (E extra ρ (js.map fun j => {j with jpBody := edit σ j.jpBody}) (edit σ e) k)

def Linked (σ : Nat → Nat) (ds extra : Table) :=
  ∀ (f : Nat) (d : AnfFunDecl), ds[f]? = some d →
    extra[σ f]? = some {d with body := edit σ d.body}

def TableOk (σ : Nat → Nat) (ds extra : Table) (a : Mask) :=
  Linked σ ds extra ∧
  ∀ (f : Nat) (d : AnfFunDecl), ds[f]? = some d → Ok ds a (flow σ ds.length (a[f]?.getD []) d.body)

def AppsOk (σ : Nat → Nat) (ds extra : Table) (a : Mask) (k : Nat) :=
  ∀ w vs, Clean (ds,a,σ) w → All (ds,a,σ) vs →
    Result (ds,a,σ) false (A ds w vs k) (A extra w vs k)

def RhsOk (σ : Nat → Nat) (ds extra : Table) (a : Mask) (k : Nat) :=
  ∀ s ρ r, Valid (ds,a,σ) s ρ → Ok ds a (request σ ds.length s r) →
    Result (ds,a,σ) (taint s r) (R ds ρ r k) (R extra ρ (rhs σ r) k)

variable {k : Nat} {f : Nat} {d : AnfFunDecl}

theorem invoke (ht : TableOk σ ds extra a) (h : BodiesOk σ ds extra a k) (hd : ds[f]? = some d)
    (hv : Valid (ds,a,σ) (a[f]?.getD []) (PureEnv.bindMany [] (params d) xs)) :
    Result (ds,a,σ) false (C ds f xs k) (C extra (σ f) xs k) := by
  simp only [C,evalPureModule,hd,ht.1 _ _ hd]
  split
  · exact h _ _ [] _ hv (by simp [StackOk]) (ht.2 _ _ hd)
  · exact fail ..

theorem direct (ht : TableOk σ ds extra a) (h : BodiesOk σ ds extra a k) (hf : Valid (ds,a,σ) s ρ)
    (hr : Ok ds a [(f,as.map (dirty s))]) (js : Stack) :
    Result (ds,a,σ) false (E ds ρ js (.tailCall f as) (k+1))
      (E extra ρ (js.map fun j => {j with jpBody := edit σ j.jpBody}) (.tailCall (σ f) as) (k+1)) := by
  rw [eTail,eTail,later,later]
  cases ha : evalPureAtoms ρ as with
  | none => exact fail ..
  | some vs =>
    obtain ⟨d,hd,hs⟩ := on_call hr
    exact invoke ht h hd ((hf.pass _ ha hs).bind (by simp [Valid,PureEnv.lookup?]))

theorem applyStep (ht : TableOk σ ds extra a) (h : BodiesOk σ ds extra a k)
    (ha : AppsOk σ ds extra a k) : AppsOk σ ds extra a (k+1) := by
  intro w vs hw hv
  cases hw <;> try exact fail ..
  case pap cs f d ar hd fix len hc =>
    have hall : Fits (ds,a,σ) (a[f]?.getD []) (params d) (cs ++ vs) := by
      intro i x v hp hm he
      by_cases hi : i < cs.length
      · rw [List.getElem?_append_left hi] at he
        exact hc i x v hp hm he
      · rw [List.getElem?_append_right (by omega)] at he
        exact hv _ (List.mem_of_getElem? he)
    by_cases le : ar ≤ (cs ++ vs).length
    · rw [aFull _ _ _ _ _ le,aFull _ _ _ _ _ le,later,later,seqR,seqR]
      have fit : Fits (ds,a,σ) (a[f]?.getD []) (params d) ((cs ++ vs).take ar) := by
        intro i x v hp hm he
        apply hall _ _ _ hp hm
        rw [List.getElem?_take] at he
        split at he <;> first | assumption | contradiction
      obtain ⟨eq,ok⟩ := invoke ht h hd (fit.bind (by simp [Valid,PureEnv.lookup?]))
      change σ f = f at fix
      rw [fix] at eq
      rw [← eq]
      cases he : C ds f _ k with
      | none => exact fail ..
      | some v =>
        simp only [Option.bind_some]
        split
        · exact ⟨rfl,by intro w hw _; cases hw; exact ok _ he rfl⟩
        · apply ha _ _ (ok _ he rfl)
          rw [List.drop_append,List.drop_eq_nil_of_le len,List.nil_append]
          exact fun _ m => hv _ (List.mem_of_mem_drop m)
    · simp only [A,evalPureApply,Nat.lt_of_not_ge le,ite_true]
      exact ⟨rfl,by intro v hv _; cases hv; exact .pap _ hd fix (by omega) hall⟩

theorem rhsStep (ht : TableOk σ ds extra a) (h : BodiesOk σ ds extra a k) (ha : AppsOk σ ds extra a k) :
    RhsOk σ ds extra a (k+1) := by
  intro s ρ r valid ok
  cases r
  case dispatch | papData | readResult | returnFields => simp [Ok,request,accepts] at ok
  case directCall => rw [rhs,rDirect,rDirect]; exact direct ht h valid ok []
  case applyN u as =>
    simp [request] at ok
    simp only [rhs]
    rw [rApply,rApply,later,later]
    cases he : evalPureAtom ρ u <;> cases hh : evalPureAtoms ρ as <;> try exact fail ..
    exact ha _ _ (valid.atom he ok.1) (valid.atoms hh (by simpa using ok.2))
  case mkPap f ar cs =>
    refine ⟨?_,fun _ hv => localClean valid ok rfl k hv⟩
    simp only [request] at ok
    split at ok
    · next good => rw [rhs,good.1]; rfl
    · simp [Ok,accepts] at ok
  all_goals exact ⟨rfl,fun _ hv => localClean valid ok rfl k hv⟩

theorem arm {alts : List AnfAlt} {e : AnfExp}
    (ok : Ok ds a (arms σ ds.length s b alts)) (hv : b = false → Clean (ds,a,σ) v)
    (valid : Valid (ds,a,σ) s ρ)
    (he : findMatchingPureAlt v alts = some (ps,xs,e)) :
    ∃ u, Valid (ds,a,σ) u (ρ.bindMany ps xs) ∧ Ok ds a (flow σ ds.length u e) := by
  induction alts with
  | nil => contradiction
  | cons alt rest ih =>
    cases alt with | mk tag sc ys u =>
      rw [arms,ok_split] at ok
      cases sc <;> cases v <;> simp only [findMatchingPureAlt] at he <;> try exact ih ok.2 he
      · split at he
        · cases he
          exact ⟨_,valid.many (b := b) _ (by
            intro hb; cases hv hb with | ctor _ hc => exact hc),ok.1⟩
        · exact ih ok.2 he
      · split at he
        · next ht =>
          cases he
          have eq := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ht).2
          subst ys
          exact ⟨_,valid.many (b := b) _ (by simp [All]),ok.1⟩
        · exact ih ok.2 he

theorem bodyStep (ht : TableOk σ ds extra a) (h : BodiesOk σ ds extra a k)
    (hr : RhsOk σ ds extra a k) : BodiesOk σ ds extra a (k+1) := by
  intro s ρ js e valid stack ok
  cases e <;> rw [edit.eq_def] <;> try simp only [flow,ok_split,ok_forbid] at ok
  case ret u =>
    exact ⟨rfl,fun _ he _ => valid.atom he ok⟩
  case tailCall => exact direct ht h valid ok js
  case letVal x r e rep =>
    rw [eLet,eLet,later,later,seqR,seqR]
    obtain ⟨eq,hv⟩ := hr _ _ _ valid ok.1
    rw [← eq]
    cases he : R ds ρ r k with
    | none => exact fail ..
    | some v => exact h _ _ _ _ (valid.add x (hv _ he)) stack ok.2
  case jp =>
    rw [eJp,eJp,later,later]
    apply h _ _ _ _ valid _ ok.2
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨_,valid,ok.1⟩
    · exact stack _ hq
  case jmp j as =>
    rw [eJmp,eJmp,later,later]
    cases he : evalPureAtoms ρ as with
    | none => exact fail ..
    | some vs =>
      simp only [Option.elim,J,findJ,findJp]
      cases hj : js.find? (·.jpId == j) with
      | none => exact fail ..
      | some q =>
        obtain ⟨_,hv,hb⟩ := stack _ (List.mem_of_find?_eq_some hj)
        simp only [Option.map_some]
        split
        · exact h _ _ _ _ (hv.many (b := false) _ (fun _ => valid.atoms he ok)) stack hb
        · exact fail ..
  case ifScalar u _ _ =>
    rw [eIf,eIf,later,later]
    cases evalPureAtom ρ u with
    | none => exact fail ..
    | some w =>
      cases w <;> try exact fail ..
      simp only
      split
      · exact h _ _ _ _ valid stack ok.1
      · exact h _ _ _ _ valid stack ok.2
  case cases x alts other =>
    rw [flow.eq_def,ok_split] at ok
    rw [eCases,eCases,later,later]
    cases hx : ρ.lookup? x with
    | none => exact fail ..
    | some w =>
      simp only [Option.elim,branches,findAlt]
      cases he : findMatchingPureAlt w alts with
      | some hit =>
        obtain ⟨ps,vs,e⟩ := hit
        obtain ⟨_,hs,ho⟩ := arm ok.1 (fun hb => valid _ (by simpa using hb) _ hx) valid he
        exact h _ _ _ _ hs stack ho
      | none => cases other with
        | none => exact fail ..
        | some e => exact h _ _ _ _ valid stack ok.2
  all_goals simp [Ok,accepts] at ok

private theorem transportValid {root : Nat} (link : Linked σ ds extra)
    (safe : Ok ds a (collectRequests σ ds.length ds a))
    (args : List PureVal) (k : Nat) (hd : ds[root]? = some d)
    (valid : Valid (ds,a,σ) (a[root]?.getD []) (PureEnv.bindMany [] (params d) args)) :
    C ds root args k = C extra (σ root) args k := by
  have ht : TableOk σ ds extra a := by
    refine ⟨link,?_⟩
    intro f d hd
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mp safe
    apply List.mem_flatMap.mpr
    refine ⟨(d,f),?_,hr⟩
    exact List.mem_of_getElem? (i := f) (by simp [List.getElem?_zipIdx,hd])
  have sim : BodiesOk σ ds extra a k ∧ RhsOk σ ds extra a k ∧ AppsOk σ ds extra a k := by
    induction k with
    | zero => exact ⟨fun _ _ _ _ _ _ _ => fail ..,fun _ _ _ _ _ => fail ..,fun _ _ _ _ => fail ..⟩
    | succ k ih =>
      exact ⟨bodyStep ht ih.1 ih.2.1,rhsStep ht ih.1 ih.2.2,applyStep ht ih.1 ih.2.2⟩
  exact (invoke ht sim.1 hd valid).1

/-- A closed executable takes data from the OS. With no external function
    values, only the internal edges of the table need to be checked. -/
def dataSafe (ds : Table) := (collectRequests id ds.length ds #[]).all (acceptsAt ds.toArray #[])

theorem independentData {root : Nat} (safe : dataSafe ds = true) (hd : ds[root]? = some d)
    (extra : Table) (args : List PureVal) (clean : All (ds,#[],id) args) (k : Nat) :
    C ds root args k = C (ds ++ extra) root args k := by
  unfold dataSafe at safe
  rw [acceptsAt_eq] at safe
  apply transportValid (σ := id) (root := root) (a := #[]) _ safe args k hd
  · exact Valid.many (b := false) (s := []) (by intro _ _ _ h; contradiction) (params d) (fun _ => clean)
  · intro f e he
    rw [edit_id]
    exact prefixLookup he extra

theorem transport {root : Nat} (link : Linked σ ds extra) (safe : Ok ds a (requests σ ds root a))
    (args : List PureVal) (k : Nat) :
    C ds root args k = C extra (σ root) args k := by
  obtain ⟨d,hd,hs⟩ := on_call (f := root)
    (bs := List.replicate ((ds[root]?.map params).getD []).length true)
    (by simp only [requests,Ok,List.all_cons,Bool.and_eq_true] at safe; simpa [Ok] using safe.1 :
      Ok ds a _)
  have all (ps : Vars) : flags ps (List.replicate ps.length true) = ps := by
    induction ps <;> simp [List.replicate_succ,flags,mark, *]
  simp only [hd,Option.map_some,Option.getD_some,all] at hs
  have inside : Ok ds a (collectRequests σ ds.length ds a) := by
    simp only [requests,Ok,List.all_cons,Bool.and_eq_true] at safe
    exact safe.2
  refine transportValid link inside args k hd ?_
  intro x hx v hv
  rw [outside _ _ _ _ (fun m => hx (hs _ m))] at hv
  contradiction

theorem independent {root : Nat} (safe : Ok ds a (requests id ds root a))
    (extra : Table) (args : List PureVal) (k : Nat) :
    C ds root args k = C (ds ++ extra) root args k := by
  apply transport (σ := id) (root := root) (a := a) _ safe
  intro f d hd
  rw [edit_id]
  exact prefixLookup hd extra

end Sinter.Perceus.PrivateSlots
