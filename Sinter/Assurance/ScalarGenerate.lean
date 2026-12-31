/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarSymbolic

/-! Generate a scalar flow proof once from a procedure and its actual
linked slots. The symbolic environment retains duplicate RC bindings
and consumes exactly the first owner of a variable. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
namespace Sinter.Assurance.Lowering.ScalarFlow.Generate
open Ir Perceus Perceus.RcSound

abbrev Env := List (Nat × Term)
def rcVal (xs : AbiWords) (t : Term) := RcVal.scalar (t.eval xs)
def env (xs : AbiWords) (e : Env) : RcEnv := {owned := e.map (Prod.map id (rcVal xs))}

def lookup (e : Env) (x : Nat) :=
  (e.find? (fun a => a.1 == x)).map Prod.snd

def atom (e : Env) : AnfAtom → Option Term
  | .scalar v => some (.lit v)
  | .var x => lookup e x

theorem lookup_eval (e : Env) (x : Nat) (xs : AbiWords) :
    (env xs e).peekVar? x = (lookup e x).map (rcVal xs) := by
  unfold env RcEnv.peekVar? lookup
  rw [List.find?_map]
  change (match (e.find? (fun a => a.1 == x)).map (Prod.map id (rcVal xs)) with
    | some (_,v) => some v
    | none => none) = _
  cases e.find? (fun a => a.1 == x) <;> rfl

theorem atom_eval {e a t} (h : atom e a = some t) (xs : AbiWords) :
    (env xs e).peekAtom a = .ok (.scalar (t.eval xs)) := by
  cases a with
  | scalar x => cases h; rfl
  | var x =>
    rw [RcEnv.peekAtom,lookup_eval]
    rw [atom] at h
    rw [h]; rfl

theorem fits {e a t xs} (h : atom e a = some t) (bound : Taggable (t.eval xs)) :
    FitsAtom (env xs e) a := by
  intro x read
  rw [atom_eval h] at read
  cases read
  exact bound

private theorem remove_map (e : Env) (x : Nat) (xs : AbiWords) :
    RcEnv.removeFirst x (env xs e).owned =
      (RcEnv.removeFirst x e).map (fun (t,g) => (rcVal xs t,(env xs g).owned)) := by
  induction e with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨k,v⟩ := a
    change RcEnv.removeFirst x ((k,rcVal xs v)::(env xs as).owned) = _
    rw [RcEnv.removeFirst,RcEnv.removeFirst]
    split
    · rfl
    · rw [ih]
      cases RcEnv.removeFirst x as <;> rfl

def take (e : Env) : AnfAtom → Option (Term × Env)
  | .scalar x => some (.lit x,e)
  | .var x => RcEnv.removeFirst x e

theorem take_eval {e a t g} (h : take e a = some (t,g)) (xs : AbiWords) :
    (env xs e).consumeAtom a = .ok (.scalar (t.eval xs),env xs g) := by
  cases a with
  | scalar x => cases h; rfl
  | var x =>
    rw [take] at h
    rw [RcEnv.consumeAtom,RcEnv.consumeOwned,remove_map,h]
    rfl

def bind (e : Env) : List Nat → List Term → Env
  | x::xs,t::ts => bind ((x,t)::e) xs ts
  | _,_ => e

theorem bind_eval (xs : AbiWords) (e : Env) (ps : List Nat) (ts : List Term) :
    env xs (bind e ps ts) = (env xs e).bindOwnedMany ps (ts.map (rcVal xs)) := by
  induction ps generalizing e ts with
  | nil => cases ts <;> rfl
  | cons p ps ih =>
    cases ts with
    | nil => rfl
    | cons t ts => rw [bind,ih]; rfl

def requireAll (ts : List Term) (b : Tree) :=
  ts.foldr Tree.fits b

theorem require_value (ts : List Term) (b : Tree) (xs : AbiWords) :
    (requireAll ts b).value xs = b.value xs := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem require_valid {ts : List Term} {b : Tree} {xs : AbiWords}
    (h : (requireAll ts b).valid xs) :
    (∀ t ∈ ts, Taggable (t.eval xs)) ∧ b.valid xs := by
  induction ts with
  | nil => exact ⟨by simp,h⟩
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := h
    obtain ⟨fit,valid⟩ := ih tail
    exact ⟨by simpa using And.intro head fit,valid⟩

/-- Check operands in the original environment, consume one owner at
a time, and retain each argument value until the parallel transfer. -/
def collect (base : Env) : (e : Env) → (as : List AnfAtom) →
    Option {p : List Term × Env // ∀ xs,
      (env xs e).consumeAtoms as = .ok (p.1.map (rcVal xs),env xs p.2) ∧
      ((∀ t ∈ p.1, Taggable (t.eval xs)) → FitsAtoms (env xs base) as)}
  | e,[] => some ⟨([],e),fun _ => ⟨rfl,by simp [FitsAtoms]⟩⟩
  | e,a::as => do
    let ⟨(t,g),ht⟩ ← obtainSome (take e a)
    if hp : atom base a = some t then
      let ⟨(ts,r),more⟩ ← collect base g as
      return ⟨(t::ts,r),by
        intro xs
        obtain ⟨next,fit⟩ := more xs
        constructor
        · rw [RcEnv.consumeAtoms,take_eval ht]
          simp only [Bind.bind,Except.bind,next]; rfl
        · intro valid i hi
          rcases List.mem_cons.mp hi with rfl | tail
          · exact fits hp (valid t (List.mem_cons_self ..))
          · exact fit (fun y hy => valid y (List.mem_cons_of_mem _ hy)) i tail⟩
    else none

abbrev Result (f : SinterFunc) (e : Env) (js : List RcJp) (b : AnfExp) (s : State) :=
  {out : Tree // ∀ xs, out.valid xs →
    Plan f (out.value xs) (env xs e) js b (s.cursor xs)}

abbrev Build (f : SinterFunc) :=
  (e : Env) → (js : List RcJp) → (b : AnfExp) → (s : State) → Option (Result f e js b s)

variable {f : SinterFunc}

/-- At a control cut both instruction streams must agree on the
symbolic expression. No branch prediction or argument is supplied. -/
def finish (e : Env) (js : List RcJp) (a : AnfAtom) (s : State)
    (ty : ValTy) (r tok : VReg)
    (get : ∀ xs, Slot f (s.cursor xs) (.ret ty r tok)) :
    Option (Result f e js (.ret a) s) := do
  let ⟨(t,g),ht⟩ ← obtainSome (take e a)
  if hp : atom e a = some t then
    if word : read s.regs r = t.tag then
      return ⟨.ret t,by
        intro xs valid
        refine .ret (take_eval ht xs) (fits hp valid) valid (get xs) ?_
        simp only [State.cursor,read_eval,word,Term.tag_eval,Tree.value]⟩
    else none
  else none

def fork (more : Build f) (e : Env) (js : List RcJp) (a : AnfAtom) (y n : AnfExp)
    (s : State) (r t o : UInt16) (k : UInt8) (u p : UInt16) (q : UInt8) (tok : VReg)
    (get : ∀ xs, Slot f (s.cursor xs) (.brCond r t o k u p q tok)) :
    Option (Result f e js (.ifScalar a y n) s) := do
  let ⟨test,readTest⟩ ← obtainSome (atom e a)
  if agree : read s.regs r = test then
    let ⟨l,lt⟩ ← transfer f s t o k
    let ⟨b,rt⟩ ← transfer f s u p q
    let ⟨yes,hy⟩ ← more e js y l
    let ⟨no,hn⟩ ← more e js n b
    return ⟨.fits test (.test test yes no),by
      intro xs valid
      obtain ⟨bound,valid⟩ := valid
      simp only [Tree.value]
      refine .branch (atom_eval readTest xs) ?_ (get xs) ?_ (lt xs) (rt xs) ?_ ?_
      · cases a with
        | scalar => trivial
        | var => exact fits readTest bound
      · simp only [State.cursor,read_eval,agree]
      · intro nz
        rw [ite_eq_right nz]
        exact hy xs (by simpa only [Tree.valid,ite_eq_right nz] using valid)
      · intro zero
        rw [ite_eq_left zero]
        exact hn xs (by simpa only [Tree.valid,ite_eq_left zero] using valid)⟩
  else none

def matchSlot (more : Build f) (e : Env) (js : List RcJp) (b : AnfExp) (s : State) :
    (i : SinterSlot) → (∀ xs, Slot f (s.cursor xs) i) → Option (Result f e js b s)
  | .ret ty r tok,get =>
    match b with
    | .ret a => finish e js a s ty r tok get
    | _ => none
  | .brCond r t o k u p q tok,get =>
    match b with
    | .ifScalar a y n => fork more e js a y n s r t o k u p q tok get
    | _ => none
  | i,get => do
    let ⟨(d,need),update⟩ ← advance f s i
    let ⟨tree,proof⟩ ← more e js b d
    return ⟨constrain need tree,by
      intro xs h
      obtain ⟨localBound,tail⟩ := constrain_valid h
      rw [constrain_value]
      exact .emit (get xs) (update xs localBound) (proof xs tail)⟩

/-- Read through a single decoded list shared by all successors. -/
structure Code (f : SinterFunc) where
  ops : List SinterSlot
  exact : f.decodeAllSlots = some ops

def lower (code : Code f) (more : Build f) : Build f
  | e,js,.letVal dst (.prim op a b) body rep,s => do
    let ⟨x,l⟩ ← obtainSome (atom e a)
    let ⟨y,r⟩ ← obtainSome (atom e b)
    let t := Term.bin op x y
    let ⟨tree,proof⟩ ← more ((dst,t)::e) js body s
    return ⟨.small x (.small y (.small t tree)),by
      intro xs valid
      obtain ⟨hx,hy,ht,tail⟩ := valid
      exact .prim (atom_eval l xs) (atom_eval r xs) (fun _ => ⟨hx,hy,ht⟩) (proof xs tail)⟩
  | e,js,.letVal dst (.atom a) body rep,s => do
    let ⟨(t,g),ht⟩ ← obtainSome (take e a)
    if hp : atom e a = some t then
      let ⟨tree,proof⟩ ← more ((dst,t)::g) js body s
      return ⟨.fits t tree,by
        intro xs valid
        obtain ⟨fit,tail⟩ := valid
        exact .atom (take_eval ht xs) (fun _ => fits hp fit) (proof xs tail)⟩
    else none
  | e,js,.dup x body,s => do
    let ⟨t,hit⟩ ← obtainSome (lookup e x)
    let ⟨tree,proof⟩ ← more ((x,t)::e) js body s
    return ⟨tree,by
      intro xs valid
      refine .dup (u := t.eval xs) ?_ (proof xs valid)
      rw [lookup_eval,hit]; rfl⟩
  | e,js,.drop x body,s => do
    let ⟨(t,g),ht⟩ ← obtainSome (take e (.var x))
    let ⟨tree,proof⟩ ← more g js body s
    return ⟨tree,fun xs valid => .drop (take_eval ht xs) (proof xs valid)⟩
  | e,js,.jp j ps target body,s => do
    let ⟨tree,proof⟩ ← more e (⟨j,ps,target⟩::js) body s
    return ⟨tree,fun xs valid => .join (proof xs valid)⟩
  | e,js,.jmp j as,s => do
    let ⟨jp,hj⟩ ← obtainSome (js.find? (fun p => p.jpId == j))
    if size : jp.params.length = as.length then
      let ⟨(ts,g),moved⟩ ← collect e e as
      let ⟨tree,proof⟩ ← more (bind g jp.params ts) js jp.jpBody s
      return ⟨requireAll ts tree,by
        intro xs valid
        obtain ⟨fit,tail⟩ := require_valid valid
        rw [require_value]
        refine .jump hj size ((moved xs).2 fit) (moved xs).1 ?_
        have h := proof xs tail
        rw [bind_eval] at h
        exact h⟩
    else none
  | e,js,b,s => do
    let ⟨i,hit⟩ ← obtainSome code.ops[s.pc.toNat]?
    matchSlot more e js b s i fun _ => Slot.of_decode code.exact hit

/-- Fuel bounds static exploration only. Failure to close a loop before
the cutoff yields no certificate, even for an input taking an early exit. -/
def build (code : Code f) : Nat → Build f
  | 0 => fun _ _ _ _ => none
  | n+1 => lower code (build code n)

theorem entry_env (ps : List (Nat × BorrowMode)) (xs : AbiWords) :
    env xs ((ps.map Prod.fst).zip (inputs xs.length)) =
      entryEnv ps (xs.map RcVal.scalar) := by
  have eq : (inputs xs.length).map (rcVal xs) = xs.map RcVal.scalar := by
    unfold rcVal
    simpa [List.map_map,Function.comp_def,rcVal] using
      congrArg (List.map RcVal.scalar) (inputs_eval xs)
  unfold env entryEnv
  rw [← List.zip_map,List.map_id_fun,eq]; rfl

theorem init_regs (n : Nat) (ps : List VReg) (xs : AbiWords) :
    bank xs (assign (Array.replicate n (.lit 0)) ps ((inputs xs.length).map Term.tag)) =
      bindParams (Array.replicate n 0) ps (xs.map tagScalar) := by
  have eq : ((inputs xs.length).map Term.tag).map (Term.eval xs) = xs.map tagScalar := by
    simpa [List.map_map,Function.comp_def,Term.tag_eval] using
      congrArg (List.map tagScalar) (inputs_eval xs)
  rw [assign_eval,eq]
  simp [bank,Term.eval]

/-- Compile a summary once. No argument words, heap, run, validation
assumption or proof script for the particular program are needed. -/
def generate (fuel : Nat) (rc : AnfModule) :
    Option {s : Summary // ∀ xs, s.domain xs → Entry rc xs (s.result xs)} := do
  let m := linked rc
  let ⟨d,src⟩ ← obtainSome rc.funcs[rc.entryFunc]?
  let ⟨f,row⟩ ← obtainSome m.funcs[m.entryFunc.toNat]?
  let ⟨first,hb⟩ ← obtainSome f.blocks[0]?
  let ⟨ps,hp⟩ ← obtainSome (f.getArgs first.paramsOff first.paramsCnt)
  if len : ps.length = d.params.length then
    let ⟨ops,decode⟩ ← obtainSome f.decodeAllSlots
    let vars := inputs d.params.length
    let regs := assign (Array.replicate f.numRegs.toNat (.lit 0)) ps (vars.map Term.tag)
    let ⟨tree,proof⟩ ← build (f := f) ⟨ops,decode⟩ fuel
      ((d.params.map Prod.fst).zip vars) [] (entryBody rc.entryFunc d) ⟨0,first.startOp,regs⟩
    return ⟨⟨d.params.length,tree⟩,by
      intro xs ok
      obtain ⟨arity,small,valid⟩ := ok
      change d.params.length = xs.length at arity
      refine ⟨small,d,f,first,ps,src,arity,row,hb,hp,len.trans arity,?_⟩
      have h := proof xs valid
      dsimp only [State.cursor,regs,vars] at h
      rw [arity,entry_env,init_regs] at h
      exact h⟩
  else none

end Sinter.Assurance.Lowering.ScalarFlow.Generate
