/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.ScalarIter
import Sinter.Perceus.InvariantExit

/-!
Symbolic execution of constructor ANF. The budget limits specialization depth,
independently of the fuel of any concrete computation. Calls and jumps replace
the current environment with the appropriate lexical environment. Scalar
operations residualize, so arguments are never supplied to the compiler.
-/
set_option autoImplicit false
namespace Sinter.Perceus.Upfront

inductive Expr where
  | arg (i : Nat)
  | lit (w : UInt64)
  | prim (op : AnfPrimOp) (x y : Expr)
  | cond (c t f : Expr)
  | count (seed n : Expr)
  deriving Repr, DecidableEq

abbrev Args := List UInt64

def Expr.eval (a : Args) : Expr → UInt64
  | .arg i => a[i]?.getD 0
  | .lit n => n
  | .prim op x y => evalAnfPrim op (x.eval a) (y.eval a)
  | .count seed n => seed.eval a + n.eval a
  | .cond c t f => if c.eval a != 0 then t.eval a else f.eval a

def binary (op : AnfPrimOp) (x y : Expr) : Expr :=
  match op, x, y with
  | _, .lit u, .lit v => .lit (evalAnfPrim op u v)
  | .add, .lit 0, e | .add, e, .lit 0 => e
  | .add, .lit u, e => .prim .add e (.lit u)
  | .add, u, .prim .add (.prim .bitXor v (.lit 0xffffffffffffffff)) (.lit 1) =>
    .prim .sub64 u v
  | .add, .arg j, .arg i => if i < j then .prim .add (.arg i) (.arg j) else .prim .add (.arg j) (.arg i)
  | .sub64, e, .lit 0 => e
  | .mul, .lit 0, _ | .mul, _, .lit 0 => .lit 0
  | .mul, .lit 1, e | .mul, e, .lit 1 => e
  | .mul, .lit 2, e | .mul, e, .lit 2 => .prim .add e e
  | .mul, .lit u, e => .prim .mul e (.lit u)
  | .mul, .arg j, .arg i => if i < j then .prim .mul (.arg i) (.arg j) else .prim .mul (.arg j) (.arg i)
  | .bitAnd, .lit 0, _ | .bitAnd, _, .lit 0 => .lit 0
  | .bitAnd, .arg j, .arg i => if i < j then .prim .bitAnd (.arg i) (.arg j) else .prim .bitAnd (.arg j) (.arg i)
  | .bitOr, .lit 0, e | .bitOr, e, .lit 0 => e
  | .bitOr, .arg j, .arg i => if i < j then .prim .bitOr (.arg i) (.arg j) else .prim .bitOr (.arg j) (.arg i)
  | .bitXor, .lit 0, e | .bitXor, e, .lit 0 => e
  | .bitXor, .arg j, .arg i => if i < j then .prim .bitXor (.arg i) (.arg j) else .prim .bitXor (.arg j) (.arg i)
  | _, _, _ => .prim op x y

theorem eval_binary (a : Args) (op : AnfPrimOp) (x y : Expr) :
    (binary op x y).eval a = evalAnfPrim op (x.eval a) (y.eval a) := by
  unfold binary
  split <;> try rfl
  all_goals
    try split
    all_goals simp only [Expr.eval, evalAnfPrim, UInt64.add_zero, UInt64.zero_add,
      UInt64.sub_zero, UInt64.zero_mul, UInt64.mul_zero, UInt64.one_mul, UInt64.mul_one,
      UInt64.zero_and, UInt64.and_zero, UInt64.zero_or, UInt64.or_zero,
      UInt64.zero_xor, UInt64.xor_zero]
  · exact UInt64.add_comm _ _
  · rw [show (0xffffffffffffffff : UInt64) = -1 from rfl, UInt64.xor_neg_one,
      UInt64.not_eq_neg_sub, UInt64.sub_add_cancel, UInt64.sub_eq_add_neg]
  · exact UInt64.add_comm _ _
  · rw [show (2 : UInt64) = 1+1 from rfl, UInt64.add_mul, UInt64.one_mul]
  · rw [show (2 : UInt64) = 1+1 from rfl, UInt64.mul_add, UInt64.mul_one]
  · exact UInt64.mul_comm _ _
  · exact UInt64.mul_comm _ _
  · exact UInt64.and_comm _ _
  · exact UInt64.or_comm _ _
  · exact UInt64.xor_comm _ _

inductive Value where
  | scalar (e : Expr)
  | box (t : UInt16) (fs : List Value)
  | pap (fn arity : Nat) (caps : List Value)
  deriving Repr

def Value.val (a : Args) : Value → PureVal
  | .scalar e => .scalar (e.eval a)
  | .box t fs => .ctor t (fs.map (Value.val a))
  | .pap fn ar cs => .pap fn ar (cs.map (Value.val a))

abbrev Env := List (Nat × Value)
abbrev Table := List AnfFunDecl

def project (a : Args) (s : Env) : PureEnv := s.map fun (i,v) => (i,v.val a)
def bind (s : Env) (ps : List Nat) (vs : List Value) : Env :=
  (ps.zip vs).foldl (fun acc p => p :: acc) s

def atom (s : Env) : AnfAtom → Option Value
  | .scalar n => some (.scalar (.lit n))
  | .var i => (s.find? (fun p => p.1 == i)).map Prod.snd

def atoms (s : Env) : List AnfAtom → Option (List Value)
  | [] => some []
  | x :: xs => do return (← atom s x) :: (← atoms s xs)

theorem bind_val (a : Args) (s : Env) (ps : List Nat) (xs : List Value) :
    project a (bind s ps xs) = PureEnv.bindMany (project a s) ps (xs.map (Value.val a)) := by
  induction ps generalizing xs s with
  | nil => rfl
  | cons p ps ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact ih ((p,x)::s) xs

theorem atom_val (a : Args) (s : Env) (x : AnfAtom) :
    evalPureAtom (project a s) x = (atom s x).map (Value.val a) := by
  cases x with
  | scalar => simp [evalPureAtom,atom,Value.val,Expr.eval]
  | var i =>
    induction s with
    | nil => rfl
    | cons p s ih =>
      by_cases h : p.1 == i
      · simp [atom, evalPureAtom, project, PureEnv.lookup?, h]
      · simpa [atom, evalPureAtom, project, PureEnv.lookup?, List.find?_cons, h] using ih

theorem atoms_val (a : Args) (s : Env) (xs : List AnfAtom) :
    evalPureAtoms (project a s) xs = (atoms s xs).map (List.map (Value.val a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalPureAtoms, atom_val, ih, atoms]
    cases atom s x <;> cases atoms s xs <;> rfl

structure Join where
  id : Nat
  params : List Nat
  env : Env
  body : AnfExp

abbrev Joins := List Join
def Join.val (a : Args) (j : Join) : PureJp := ⟨j.id,j.params,project a j.env,j.body⟩

theorem find_val (a : Args) (js : Joins) (i : Nat) :
    (js.map (Join.val a)).find? (fun j => j.jpId == i) =
      (js.find? (fun j => j.id == i)).map (Join.val a) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases h : j.id == i <;> simp [Join.val, h] at ih ⊢ <;> exact ih

abbrev Visit := Env → Joins → AnfExp → Option Value

def Correct (ds : Table) (go : Visit) : Prop :=
  ∀ {s js e w}, go s js e = some w → ∀ (a : Args) (k : Nat) (v : PureVal),
    evalPureExp k ds (project a s) (js.map (Join.val a)) e = some v → w.val a = v

def invoke (ds : Table) (go : Visit) (i : Nat) (vs : List Value) : Option Value := do
  let d ← ds[i]?
  if d.params.length == vs.length then go (bind [] (d.params.map Prod.fst) vs) [] d.body
  else none

theorem invoke_ok {ds : Table} {go : Visit} (ih : Correct ds go) {i : Nat} {vs : List Value}
    {w : Value} (h : invoke ds go i vs = some w) (a : Args) (k : Nat) (v : PureVal)
    (run : evalPureModule k ⟨ds,i⟩ (vs.map (Value.val a)) = some v) : w.val a = v := by
  simp only [invoke, Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨d,hd,h⟩ := h
  split at h <;> try contradiction
  rename_i len
  apply ih h a k
  rw [bind_val]
  simpa only [evalPureModule, hd, List.length_map, len, ↓reduceIte, project, List.map_nil] using run

def rhs (ds : Table) (go : Visit) (s : Env) : AnfRhs → Option Value
  | .atom x => atom s x
  | .prim op x y => do
    let .scalar u ← atom s x | none
    let .scalar v ← atom s y | none
    return .scalar (binary op u v)
  | .ctorBox t xs => (atoms s xs).map (.box t)
  | .mkPap i ar xs => (atoms s xs).map (.pap i ar)
  | .projField i j => do
    let .box _ fs ← atom s (.var i) | none
    fs[j]?
  | .directCall i xs => (atoms s xs).bind (invoke ds go i)
  | .applyN f xs => do
    let .pap i ar cs ← atom s f | none
    let vs := cs ++ (← atoms s xs)
    if vs.length == ar then invoke ds go i vs else none
  | _ => none

theorem apply_eq (ds : Table) (i : Nat) (cs vs : List PureVal) (k : Nat) :
    evalPureApply k ds (.pap i (cs ++ vs).length cs) vs =
      evalPureModule (k-1) ⟨ds,i⟩ (cs ++ vs) := by
  cases k with
  | zero =>
    simp only [evalPureApply, evalPureModule, Nat.zero_sub]
    cases ds[i]? <;> simp [evalPureExp]
  | succ k =>
    simp only [evalPureApply, Nat.lt_irrefl, ite_false, evalPureModule,
      List.take_length, List.drop_length, List.isEmpty_nil, Nat.add_sub_cancel]
    cases ds[i]? with
    | none => rfl
    | some d =>
      by_cases h : d.params.length = (cs ++ vs).length
      · simp only [h, bne_self_eq_false, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
        cases evalPureExp k ds (PureEnv.bindMany [] (d.params.map Prod.fst) (cs ++ vs)) [] d.body <;> rfl
      · simp only [bne_iff_ne, h, ne_eq, beq_iff_eq, not_false_eq_true, ↓reduceIte]

theorem rhs_ok {ds : Table} {go : Visit} (ih : Correct ds go) {s : Env} {r : AnfRhs}
    {w : Value} (h : rhs ds go s r = some w) (a : Args) (k : Nat) (v : PureVal)
    (run : evalPureRhs k ds (project a s) r = some v) : w.val a = v := by
  cases k with
  | zero => simp [evalPureRhs] at run
  | succ k =>
    cases r <;> simp only [rhs, Bind.bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    all_goals try contradiction
    case atom =>
      simpa only [evalPureRhs, atom_val, h, Option.map_some, Option.some.injEq] using run
    case prim =>
      obtain ⟨u,hu,h⟩ := h
      cases u <;> try contradiction
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨z,hz,h⟩ := h
      cases z <;> try contradiction
      cases h
      simpa [evalPureRhs, atom_val, hu, hz, Value.val, eval_binary] using run
    case ctorBox | mkPap =>
      obtain ⟨vs,hv,rfl⟩ := h
      simpa [evalPureRhs, atoms_val, hv, Value.val] using run
    case projField i j =>
      obtain ⟨u,hu,h⟩ := h
      cases u <;> try contradiction
      have eq := atom_val a s (.var i)
      rw [evalPureAtom, hu] at eq
      simp only at h
      simpa [evalPureRhs, eq, Value.val, List.getElem?_map, h] using run
    case directCall i xs =>
      obtain ⟨vs,hv,h⟩ := h
      apply invoke_ok ih h a k
      simp only [evalPureRhs, atoms_val, hv, Option.map_some] at run
      unfold evalPureModule
      cases hd : ds[i]? <;> rw [hd] at run <;> exact run
    case applyN =>
      obtain ⟨u,hu,h⟩ := h
      cases u <;> try contradiction
      rename_i i ar cs
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨vs,hv,h⟩ := h
      split at h <;> try contradiction
      rename_i len
      have hl : (cs.map (Value.val a) ++ vs.map (Value.val a)).length = ar := by
        simpa using beq_iff_eq.mp len
      simp only [evalPureRhs, atom_val, hu, atoms_val, hv, Option.map_some, Value.val,
        ← hl, apply_eq] at run
      apply invoke_ok ih h a (k-1)
      rwa [List.map_append]

def select (s : Env) (v : Value) (d : Option AnfExp) : List AnfAlt → Option (Env × AnfExp)
  | [] => d.map (s, ·)
  | .mk t sc ps e :: rest =>
    match sc, v with
    | true, .scalar (.lit u) =>
      if u == t.toUInt64 && ps.isEmpty then some (s,e) else select s v d rest
    | false, .box tag xs =>
      if tag == t && ps.length == xs.length then some (bind s ps xs,e) else select s v d rest
    | true, .scalar _ => none
    | _, _ => select s v d rest

def arm (s : PureEnv) (v : PureVal) (alts : List AnfAlt) (d : Option AnfExp) :=
  match findMatchingPureAlt v alts with
  | some (ps,vs,e) => some (s.bindMany ps vs,e)
  | none => d.map (s, ·)

theorem select_ok (a : Args) {s s' : Env} {u : Value} {d : Option AnfExp}
    {alts : List AnfAlt} {e : AnfExp} (h : select s u d alts = some (s',e)) :
    arm (project a s) (u.val a) alts d = some (project a s',e) := by
  induction alts with
  | nil => cases d <;> cases h; rfl
  | cons alt alts ih =>
    obtain ⟨tag,sc,ps,b⟩ := alt
    rw [select.eq_def] at h
    cases u with
    | scalar x =>
      cases sc
      · simpa only [arm, Value.val, findMatchingPureAlt] using ih h
      · cases x <;> try contradiction
        simp only [arm, Value.val, Expr.eval, findMatchingPureAlt] at ih ⊢
        dsimp only at h
        split at h
        · next he => cases h; rw [ite_eq_left he]; rfl
        · next he => rw [ite_eq_right he]; exact ih h
    | box t xs =>
      cases sc
      · simp only [arm, Value.val, findMatchingPureAlt, List.length_map] at ih ⊢
        dsimp only at h
        split at h
        · next he => cases h; rw [ite_eq_left he, bind_val]
        · next he => rw [ite_eq_right he]; exact ih h
      · simpa only [arm, Value.val, findMatchingPureAlt] using ih h
    | pap => cases sc <;> simpa only [arm, Value.val, findMatchingPureAlt] using ih h

def branch (go : Visit) (s : Env) (js : Joins) (t f : AnfExp) : Value → Option Value
  | .scalar (.lit n) => go s js (if n != 0 then t else f)
  | .scalar e => do
    let .scalar y ← go s js t | none
    let .scalar z ← go s js f | none
    return .scalar (.cond e y z)
  | _ => none

theorem branch_ok {ds : Table} {go : Visit} (ih : Correct ds go) {s : Env} {js : Joins}
    {t f : AnfExp} {u w : Value} (h : branch go s js t f u = some w)
    (a : Args) (k : Nat) (v : PureVal)
    (run : (match some (u.val a) with
      | some (.scalar c) => evalPureExp k ds (project a s) (js.map (Join.val a)) (if c != 0 then t else f)
      | _ => none) = some v) : w.val a = v := by
  cases u <;> try contradiction
  rename_i e
  simp only [Value.val] at run
  cases e
  case lit => exact ih h a k v run
  all_goals
    simp only [branch, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨y,hy,h⟩ := h
    cases y <;> try contradiction
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨z,hz,h⟩ := h
    cases z <;> try contradiction
    cases h
    rw [Value.val, Expr.eval]
    split at run <;> rename_i hc
    · rw [ite_eq_left hc]; simpa only [Value.val] using ih hy a k v run
    · rw [ite_eq_right hc]; simpa only [Value.val] using ih hz a k v run

def Expr.lift : Expr → Expr
  | .arg i => .arg (i+2)
  | .lit n => .lit n
  | .prim op u v => .prim op u.lift v.lift
  | .count seed n => .count seed.lift n.lift
  | .cond c t f => .cond c.lift t.lift f.lift

theorem Expr.lift_eval (e : Expr) (i z : UInt64) (a : Args) :
    e.lift.eval (i::z::a) = e.eval a := by
  induction e <;> simp_all [lift,eval]

mutual
def Value.lift : Value → Value
  | .scalar e => .scalar e.lift
  | .box t vs => .box t (liftAll vs)
  | .pap f ar cs => .pap f ar (liftAll cs)
def liftAll : List Value → List Value
  | [] => []
  | v::vs => v.lift :: liftAll vs
end

private theorem liftAll_eq (vs : List Value) : liftAll vs = vs.map Value.lift := by
  induction vs <;> simp_all [liftAll]

theorem Value.lift_eval (v : Value) (i z : UInt64) (a : Args) :
    v.lift.val (i::z::a) = v.val a := by
  cases v with
  | scalar => simp [lift,val,Expr.lift_eval]
  | box t vs | pap _ t vs =>
    simp only [lift,liftAll_eq,val,List.map_map]
    congr 1
    exact List.map_congr_left fun x hx => lift_eval x i z a
termination_by sizeOf v
decreasing_by all_goals have := List.sizeOf_lt_of_mem hx; simp_wf; omega

/-- Symbolically apply a curried step to an independent index
    and accumulator. This is instruction selection on its residual form. -/
def stepExpr (ds : Table) (go : Visit) (fn : Value) : Option Expr := do
  let g ← rhs ds go [(0,fn.lift),(1,.scalar (.arg 0))] (.applyN (.var 0) [.var 1])
  let .scalar r ← rhs ds go [(0,g),(1,.scalar (.arg 1))] (.applyN (.var 0) [.var 1]) | none
  return r

theorem stepExpr_ok {ds : Table} {go : Visit} (ih : Correct ds go) (xs : Args) {fn : Value}
    (h : stepExpr ds go fn = some (.prim .add (.arg 1) (.lit 1)))
    (k l : Nat) (idx acc : UInt64) (g out : PureVal)
    (hg : evalPureApply k ds (fn.val xs) [.scalar idx] = some g)
    (ho : evalPureApply l ds g [.scalar acc] = some out) : out = .scalar (acc+1) := by
  simp only [stepExpr, Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨u,hu,v,hv,h⟩ := h
  cases v <;> try contradiction
  cases h
  have a := rhs_ok ih hu (idx::acc::xs) (k+1) g
  have b := rhs_ok ih hv (idx::acc::xs) (l+1) out
  simp only [project,List.map_cons,List.map_nil,Value.val,Expr.eval,evalAnfPrim,Value.lift_eval] at a b
  have hu' : u.val (idx::acc::xs) = g := a hg
  rw [hu'] at b
  exact (b ho).symm

structure LoopArgs where
  count : AnfAtom
  fn : AnfAtom
  seed : AnfAtom
  index : AnfAtom

def loopArgs : Nat → List Nat → AnfExp → AnfExp → Option LoopArgs
  | 0, [0,1,2,3], .ifScalar (.var 0)
      (.letVal 4 (.applyN (.var 1) [.var 3])
        (.letVal 5 (.applyN (.var 4) [.var 2])
          (.letVal 6 (.prim .sub64 (.var 0) (.scalar 1))
            (.letVal 7 (.prim .add (.var 3) (.scalar 1))
              (.jmp 0 [.var 6,.var 1,.var 5,.var 7])))))
      (.ret (.var 2)), .jmp 0 [n,f,z,i] => some ⟨n,f,z,i⟩
  | _, _, _, _ => none

theorem loopArgs_eq {j : Nat} {ps : List Nat} {d b : AnfExp} {r : LoopArgs}
    (h : loopArgs j ps d b = some r) :
    AnfExp.jp j ps d b = ScalarIter.start r.count r.fn r.seed r.index := by
  rw [loopArgs.eq_def] at h
  split at h <;> try contradiction
  cases h
  rfl

def summarize (ds : Table) (go : Visit) (s : Env) (args : LoopArgs) : Option Value := do
  let .scalar n ← atom s args.count | none
  let f ← atom s args.fn
  let .scalar seed ← atom s args.seed | none
  let .scalar _ ← atom s args.index | none
  match ← stepExpr ds go f with
  | .prim .add (.arg 1) (.lit 1) => return .scalar (.count seed n)
  | _ => none

theorem summarize_ok {ds : Table} {go : Visit} (ih : Correct ds go)
    {s : Env} {js : Joins} {r : LoopArgs} {w : Value} (h : summarize ds go s r = some w)
    (a : Args) (k : Nat) (v : PureVal)
    (ev : evalPureExp k ds (project a s) (js.map (Join.val a))
      (ScalarIter.start r.count r.fn r.seed r.index) = some v) : w.val a = v := by
  obtain _|_|k := k
  · contradiction
  · contradiction
  simp only [summarize,Bind.bind,Option.bind_eq_some_iff] at h
  obtain ⟨n,hn,h⟩ := h
  cases n <;> try contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨z,hz,h⟩ := h
  cases z <;> try contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨i,hi,h⟩ := h
  cases i <;> try contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨e,he,h⟩ := h
  split at h <;> try contradiction
  cases h
  have h0 := atom_val a s r.count
  have h1 := atom_val a s r.fn
  have h2 := atom_val a s r.seed
  have h3 := atom_val a s r.index
  simp only [hn,hf,hz,hi,Option.map_some,Value.val,List.map_nil] at h0 h1 h2 h3
  rw [ScalarIter.start_eq h0 h1 h2 h3] at ev
  rw [Value.val,Expr.eval]
  exact (ScalarIter.sum (stepExpr_ok ih a he) ev).symm

def visit (ds : Table) : Nat → Visit
  | 0 => fun _ _ _ => none
  | n+1 => fun s js e =>
    let go := visit ds n
    match e with
    | .ret x => atom s x
    | .letVal i r b => do
      let v ← rhs ds go s r
      go ((i,v)::s) js b
    | .ifScalar c t f => (atom s c).bind (branch go s js t f)
    | .jp i ps d b =>
      match loopArgs i ps d b with
      | some r => summarize ds go s r
      | none =>
        match InvariantExit.exit i ps d b with
        | some out => go s js out
        | none => go s (⟨i,ps,s,d⟩::js) b
    | .jmp i xs => do
      let j ← js.find? (fun j => j.id == i)
      let vs ← atoms s xs
      if j.params.length == vs.length then go (bind j.env j.params vs) js j.body else none
    | .tailCall i xs => (atoms s xs).bind (invoke ds go i)
    | .cases i alts d => do
      let v ← atom s (.var i)
      let (s',e') ← select s v d alts
      go s' js e'
    | _ => none

theorem visit_sound (ds : Table) (n : Nat) : Correct ds (visit ds n) := by
  induction n with
  | zero => intro s js e w h; contradiction
  | succ n ih =>
    intro s js e w h a k v run
    cases k with
    | zero => simp [evalPureExp] at run
    | succ k =>
      cases e <;> simp only [visit, Bind.bind, Option.bind_eq_some_iff] at h
      all_goals try contradiction
      case ret =>
        simpa only [evalPureExp, atom_val, h, Option.map_some, Option.some.injEq] using run
      case letVal i r b =>
        obtain ⟨u,hu,h⟩ := h
        rw [evalPureExp] at run
        split at run <;> try contradiction
        rename_i z hz
        rw [← rhs_ok ih hu a k z hz] at run
        exact ih h a k v run
      case ifScalar =>
        obtain ⟨u,hu,h⟩ := h
        rw [evalPureExp, atom_val, hu] at run
        exact branch_ok ih h a k v run
      case jp =>
        split at h
        · rename_i r hr
          rw [loopArgs_eq hr] at run
          exact summarize_ok ih h a (k+1) v run
        · split at h
          · rename_i out ho
            obtain ⟨l,hl⟩ := InvariantExit.sound ho run
            exact ih h a l v hl
          · exact ih h a k v run
      case jmp =>
        obtain ⟨j,hj,vs,hv,h⟩ := h
        split at h <;> try contradiction
        rename_i len
        apply ih h a k
        rw [bind_val]
        simpa only [evalPureExp, find_val, hj, atoms_val, hv, Option.map_some,
          Join.val, List.length_map, len, ↓reduceIte] using run
      case tailCall i xs =>
        obtain ⟨vs,hv,h⟩ := h
        apply invoke_ok ih h a k
        simp only [evalPureExp, atoms_val, hv, Option.map_some] at run
        unfold evalPureModule
        cases hd : ds[i]? <;> rw [hd] at run <;> exact run
      case cases i alts d =>
        obtain ⟨u,hu,⟨s',b⟩,hs,h⟩ := h
        have eq := atom_val a s (.var i)
        rw [evalPureAtom, hu] at eq
        simp only [evalPureExp, eq, Option.map_some] at run
        have ha := select_ok a hs
        unfold arm at ha
        cases hx : findMatchingPureAlt (u.val a) alts with
        | none =>
          rw [hx] at ha run
          cases d <;> try contradiction
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
          dsimp only at run
          rw [ha.1, ha.2] at run
          exact ih h a k v run
        | some x =>
          obtain ⟨ps,vs,e⟩ := x
          rw [hx] at ha run
          simp only [Option.some.injEq, Prod.mk.injEq] at ha
          dsimp only at run
          rw [ha.1, ha.2] at run
          exact ih h a k v run

def inputs (n : Nat) := (List.range n).map fun i => Value.scalar (.arg i)

theorem inputs_eq (a : Args) : (inputs a.length).map (Value.val a) = a.map PureVal.scalar := by
  apply List.ext_getElem
  · simp [inputs]
  · intro i h h'
    have hi : i < a.length := by simpa using h'
    simp [inputs, Value.val, Expr.eval, List.getElem?_eq_getElem hi]

def specialize (m : AnfModule) (depth : Nat := 1024) : Option (Nat × Expr) := do
  let d ← m.funcs[m.entryFunc]?
  let n := d.params.length
  let .scalar e ← invoke m.funcs (visit m.funcs depth) m.entryFunc (inputs n) | none
  return (n,e)

theorem specialize_sound {m : AnfModule} {depth n : Nat} {e : Expr}
    (h : specialize m depth = some (n,e)) {a : Args} {k : Nat} {v : UInt64}
    (ev : evalPureModule k m (a.map PureVal.scalar) = some (.scalar v)) :
    a.length = n ∧ e.eval a = v := by
  simp only [specialize, Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨d,hd,u,hu,h⟩ := h
  cases u <;> try contradiction
  cases h
  have len : d.params.length = a.length := by
    simp only [evalPureModule, hd, List.length_map] at ev
    split at ev <;> try contradiction
    exact beq_iff_eq.mp (by assumption)
  rw [len] at hu
  have hh := invoke_ok (visit_sound _ _) hu a k (.scalar v)
  rw [inputs_eq] at hh
  exact ⟨len.symm, by simpa only [Value.val, PureVal.scalar.injEq] using hh ev⟩

#trjitt_verify_axioms visit_sound
#trjitt_verify_axioms specialize_sound
end Sinter.Perceus.Upfront
