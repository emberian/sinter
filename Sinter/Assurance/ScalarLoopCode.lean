/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarLoopState

/-! Infer one loop transition from the actual RC worker and linked slots.
A backedge is checked against both incoming register windows, then left
as a recurrence rather than unrolled by the static analyzer. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Sinter.Assurance.Lowering.ScalarFlow.Loop
open Ir Perceus Perceus.RcSound Generate

variable {f : SinterFunc} {h : Header f} {j : Join}

abbrev Build (h : Header f) (j : Join) :=
  (e : Env) → (b : AnfExp) → (s : State) → Option (Body h j e b s)

/-- Read the pre-transfer values even when the moves form a cycle.
Require all previous owners to have been consumed. -/
def back (h : Header f) (j : Join) (e : Env) (id : Nat) (as : List AnfAtom)
    (s : State) (target off : UInt16) (n : UInt8) (tok : VReg)
    (get : ∀ xs, Slot f (s.cursor xs) (.br target off n tok)) :
    Option (Body h j e (.jmp id as) s) := do
  let some ⟨([x,y],[]),take⟩ := collect e e as | none
  let ⟨rs,readArgs⟩ ← obtainSome (f.getArgs off n)
  if ok : j.id = id ∧ j.params.length = as.length ∧ h.dest = target ∧
      rs.map (read s.regs) = [x.tag,y.tag] ∧ s.regs.size = f.numRegs.toNat then
    return ⟨.back x y,by
      intro xs v valid next
      obtain ⟨rfl,size,rfl,words,num⟩ := ok
      obtain ⟨sx,sy⟩ := valid
      obtain ⟨consumed,fit⟩ := take xs
      have small : ∀ t ∈ [x,y], Taggable (t.eval xs) := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | rest
        · exact .inl sx
        · obtain rfl := List.mem_singleton.mp rest
          exact .inl sy
      refine .jump (jp := j.rc) ?_ size (fit small) consumed ?_
      · simp [Join.stack,Join.rc]
      refine .emit (get xs) (.jump (.bind h.hit readArgs h.formals)) ?_
      have step : AtHeader h j (x.eval xs) (y.eval xs) v := next
      have bankSize : (bank xs s.regs).size = f.numRegs.toNat := by simp [bank,num]
      have actual : rs.map (rdReg (bank xs s.regs)) =
          [tagScalar (x.eval xs),tagScalar (y.eval xs)] := by
        have eq : rdReg (bank xs s.regs) = Term.eval xs ∘ read s.regs :=
          funext (read_eval xs s.regs)
        rw [eq,← List.map_map,words]
        simp only [List.map_cons,List.map_nil,Term.tag_eval]
      simp only [State.cursor,actual]
      exact step _ bankSize⟩
  else none

def branch (more : Build h j) (e : Env) (a : AnfAtom) (y n : AnfExp)
    (s : State) (r t o : UInt16) (k : UInt8) (u p : UInt16) (q : UInt8) (tok : VReg)
    (get : ∀ xs, Slot f (s.cursor xs) (.brCond r t o k u p q tok)) :
    Option (Body h j e (.ifScalar a y n) s) := do
  let ⟨test,readTest⟩ ← obtainSome (atom e a)
  if agree : read s.regs r = test then
    let ⟨l,lt⟩ ← transfer f s t o k
    let ⟨b,rt⟩ ← transfer f s u p q
    let ⟨yes,hy⟩ ← more e y l
    let ⟨no,hn⟩ ← more e n b
    return ⟨.test test yes no,by
      intro xs v valid next
      obtain ⟨bound,valid⟩ := valid
      simp only [Flow.shape,Shape.eval] at next
      refine .branch (atom_eval readTest xs) ?_ (get xs) ?_ (lt xs) (rt xs) ?_ ?_
      · cases a with
        | scalar => trivial
        | var => exact fits readTest (.inl bound)
      · simp only [State.cursor,read_eval,agree]
      · intro nz
        rw [ite_eq_right nz] at next valid
        exact hy xs v valid next
      · intro zero
        rw [ite_eq_left zero] at next valid
        exact hn xs v valid next⟩
  else none

def terminal : Tree → Flow
  | .ret t => .ret t
  | .fits t b | .small t b => .need t (terminal b)
  | .test a y n => .test a (terminal y) (terminal n)

theorem terminal_ok {t : Tree} {xs : AbiWords} (ok : (terminal t).valid xs) :
    t.valid xs ∧ (terminal t).shape.eval xs = .done (t.value xs) := by
  induction t with
  | ret => exact ⟨.inl ok,rfl⟩
  | fits _ _ ih =>
    obtain ⟨a,b⟩ := ok
    exact ⟨⟨.inl a,(ih b).1⟩,(ih b).2⟩
  | small _ _ ih =>
    obtain ⟨a,b⟩ := ok
    exact ⟨⟨a,(ih b).1⟩,(ih b).2⟩
  | test t y n yes no =>
    simp only [terminal,Flow.valid] at ok
    simp only [terminal,Flow.shape,Shape.eval,Tree.valid,Tree.value]
    split <;> rename_i eq
    · exact no (by simpa only [ite_eq_left eq] using ok.2)
    · exact yes (by simpa only [ite_eq_right eq] using ok.2)

def align (code : Code f) (fuel : Nat) (more : Build h j) (e : Env) (b : AnfExp) (s : State) :
    (i : SinterSlot) → (∀ xs, Slot f (s.cursor xs) i) → Option (Body h j e b s)
  | .br t o n k,get =>
    match b with
    | .jmp id as =>
      if id == j.id then back h j e id as s t o n k get else do
        let ⟨out,proof⟩ ← Generate.build code fuel e j.stack (.jmp id as) s
        return ⟨terminal out,by
          intro xs v ok next
          obtain ⟨valid,eq⟩ := terminal_ok ok
          rw [eq] at next
          have same : out.value xs = v := next
          subst v
          exact proof xs valid⟩
    | _ => none
  | .brCond r t o k u p q tok,get =>
    match b with
    | .ifScalar a y n => branch more e a y n s r t o k u p q tok get
    | _ => none
  | .ret ty r tok,get =>
    match b with
    | .ret a => do
      let some ⟨.ret t,proof⟩ := finish e j.stack a s ty r tok get | none
      return ⟨.ret t,by
        intro xs v valid next
        have eq : t.eval xs = v := next
        subst v
        exact proof xs (.inl valid)⟩
    | _ => none
  | i,get => do
    let ⟨(d,need),update⟩ ← advance f s i
    let ⟨flow,proof⟩ ← more e b d
    return ⟨match need with | some t => .need t flow | none => flow,by
      intro xs v valid next
      cases need with
      | none => exact .emit (get xs) (update xs trivial) (proof xs v valid next)
      | some t =>
        obtain ⟨bound,tail⟩ := valid
        exact .emit (get xs) (update xs bound) (proof xs v tail next)⟩

def step (code : Code f) (fuel : Nat) (more : Build h j) : Build h j
  | e,.letVal dst (.prim op a b) body _,s => do
    let ⟨x,l⟩ ← obtainSome (atom e a)
    let ⟨y,r⟩ ← obtainSome (atom e b)
    let t := Term.bin op x y
    let ⟨flow,proof⟩ ← more ((dst,t)::e) body s
    return ⟨.need x (.need y (.need t flow)),by
      intro xs v valid next
      obtain ⟨hx,hy,ht,tail⟩ := valid
      exact .prim (atom_eval l xs) (atom_eval r xs) (fun _ => ⟨hx,hy,ht⟩)
        (proof xs v tail next)⟩
  | e,.letVal dst (.atom a) body _,s => do
    let ⟨(t,g),ht⟩ ← obtainSome (take e a)
    if hp : atom e a = some t then
      let ⟨flow,proof⟩ ← more ((dst,t)::g) body s
      return ⟨.need t flow,by
        intro xs v valid next
        obtain ⟨fit,tail⟩ := valid
        exact .atom (take_eval ht xs) (fun _ => fits hp (.inl fit)) (proof xs v tail next)⟩
    else none
  | e,.dup x body,s => do
    let ⟨t,hit⟩ ← obtainSome (lookup e x)
    let ⟨flow,proof⟩ ← more ((x,t)::e) body s
    return ⟨flow,by
      intro xs v valid next
      refine .dup (u := t.eval xs) ?_ (proof xs v valid next)
      rw [lookup_eval,hit]; rfl⟩
  | e,.drop x body,s => do
    let ⟨(t,g),ht⟩ ← obtainSome (take e (.var x))
    let ⟨flow,proof⟩ ← more g body s
    return ⟨flow,fun xs v valid next => .drop (take_eval ht xs) (proof xs v valid next)⟩
  | e,b,s => do
    let ⟨i,hit⟩ ← obtainSome code.ops[s.pc.toNat]?
    align code fuel more e b s i fun _ => Slot.of_decode code.exact hit

def build (code : Code f) (h : Header f) (j : Join) : Nat → Build h j
  | 0 => fun _ _ _ => none
  | fuel+1 => step code fuel (build code h j fuel)

/-- Discover the header from the first branch, checking transfers from
the formal argument bank. Constants, moves and observation points before
the branch are allowed, but the loop must take the two inputs in order. -/
abbrev Entrance (f : SinterFunc) (s : State) :=
  {header : Header f // ∀ j x y v, AtHeader header j x y v →
    Plan f v (locals j x y) j.stack j.body (s.cursor [x,y])}

def startSlot (more : (s : State) → Option (Entrance f s)) (s : State) :
    (i : SinterSlot) → (∀ xs, Slot f (s.cursor xs) i) → Option (Entrance f s)
  | .br t o n k,get => do
    let ⟨b,hb⟩ ← obtainSome f.blocks[t.toNat]?
    let ⟨rs,ha⟩ ← obtainSome (f.getArgs o n)
    let ⟨ps,hp⟩ ← obtainSome (f.getArgs b.paramsOff b.paramsCnt)
    if check : rs.map (read s.regs) = [.tagged (.arg 0),.tagged (.arg 1)] ∧
        s.regs.size = f.numRegs.toNat then
      return ⟨⟨t,b,ps,hb,hp⟩,by
        intro j x y v head
        refine .emit (get _) (.jump (.bind hb ha hp)) ?_
        have actual : rs.map (rdReg (bank [x,y] s.regs)) = [tagScalar x,tagScalar y] := by
          have eq : rdReg (bank [x,y] s.regs) = Term.eval [x,y] ∘ read s.regs :=
            funext (read_eval [x,y] s.regs)
          rw [eq,← List.map_map,check.1]; rfl
        simp only [State.cursor,actual]
        exact head (bank [x,y] s.regs) (by simp [bank,check.2])⟩
    else none
  | i,get => do
    let some ⟨(d,none),update⟩ := advance f s i | none
    let ⟨header,tail⟩ ← more d
    return ⟨header,fun j x y v head =>
      .emit (get [x,y]) (update [x,y] trivial) (tail j x y v head)⟩

def enter (code : Code f) : Nat → (s : State) → Option (Entrance f s)
  | 0,_ => none
  | fuel+1,s => do
    let ⟨i,hit⟩ ← obtainSome code.ops[s.pc.toNat]?
    startSlot (enter code fuel) s i fun _ => Slot.of_decode code.exact hit

private theorem beginPlan {j : Join} {x y v : UInt64} {c : Cursor} (sx : x.toNat < 2^63)
    (sy : y.toNat < 2^63) (first : Plan f v (locals j x y) j.stack j.body c) :
    Plan f v (entryEnv j.formals [.scalar x,.scalar y]) [] j.start c := by
  have inner : Plan f v (entryEnv j.formals [.scalar x,.scalar y]) j.outer.toList j.enter c := by
    refine .join (.jump (jp := j.rc) (rest := {}) (xs := [.scalar x,.scalar y]) ?_ rfl ?_ ?_ first)
    · simp [Join.rc]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · intro z read
        simp [entryEnv,Join.formals,RcEnv.peekAtom,RcEnv.peekVar?] at read
        exact .inl (by rw [← read]; exact sx)
      · obtain rfl := List.mem_singleton.mp tail
        intro z read
        simp [entryEnv,Join.formals,RcEnv.peekAtom,RcEnv.peekVar?,j.distinct] at read
        exact .inl (by rw [← read]; exact sy)
    · simp [entryEnv,Join.formals,RcEnv.consumeAtoms,RcEnv.consumeAtom,RcEnv.consumeOwned,
        RcEnv.removeFirst,Bind.bind,Except.bind]
  rw [Join.start]
  cases outer : j.outer <;> rw [outer] at inner
  · exact inner
  · exact .join inner

/-- Static exploration is confined to the entry and one transition.
The induction on Runs traverses as many backedges as the input demands. -/
def generate (fuel : Nat) (rc : AnfModule) :
    Option {flow : Flow // ∀ x y v, Runs flow x y v → Entry rc [x,y] v} := do
  let m := linked rc
  let ⟨d,src⟩ ← obtainSome rc.funcs[rc.entryFunc]?
  let ⟨j,params,body⟩ ← inspect d
  let ⟨f,row⟩ ← obtainSome m.funcs[m.entryFunc.toNat]?
  let ⟨first,hb⟩ ← obtainSome f.blocks[0]?
  let ⟨ps,hp⟩ ← obtainSome (f.getArgs first.paramsOff first.paramsCnt)
  if len : ps.length = 2 then
    let ⟨ops,decode⟩ ← obtainSome f.decodeAllSlots
    let code : Code f := ⟨ops,decode⟩
    let regs := assign (Array.replicate f.numRegs.toNat (.lit 0)) ps ((inputs 2).map Term.tag)
    let ⟨header,start⟩ ← enter code fuel ⟨0,first.startOp,regs⟩
    let proof ← build code header j fuel (symbols j) j.body header.start
    return ⟨proof.val,by
      intro x y v run
      obtain ⟨sx,sy⟩ := run.small
      refine ⟨?_,d,f,first,ps,src,by rw [params]; rfl,row,hb,hp,len,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · exact .inl sx
        · obtain rfl := List.mem_singleton.mp tail
          exact .inl sy
      · have h := start j x y v (Body.iterate proof run)
        have eq : bank [x,y] regs =
            bindParams (Array.replicate f.numRegs.toNat 0) ps [tagScalar x,tagScalar y] :=
          init_regs _ _ [x,y]
        dsimp only [State.cursor] at h
        rw [eq] at h
        have atBody : entryBody rc.entryFunc d = j.start := by
          rw [entryBody,params,body]; rfl
        rw [atBody,params]
        exact beginPlan sx sy h⟩
  else none

end Sinter.Assurance.Lowering.ScalarFlow.Loop
