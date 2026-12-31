/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendArithmetic
import Sinter.Perceus.AnfRegion

/-! Curried calls into optimized production workers. The lexical context of
the source grows at the head, while the PAP appends arguments at the tail. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 400000
namespace Sinter.Assurance
open Frontend Perceus CicErasureSim

/-- A client may project a functional field and invoke it repeatedly.
Each step uses the exact worker table that produced the enclosing record. -/
theorem ReturnedValue.project_calls {ds : Table} {tag np} {i : Nat} {fs w f xs v}
    (rep : ReturnedValue ds (.core (.indCtor tag np fs)) w) (pos : fs[i]? = some f)
    (live : Observed.Live ds f xs v) :
    ∃ g r, evalPureRhs 1 ds [(0,w)] (.projField 0 i) = some g ∧
      Observed.Calls ds g xs r ∧ Observed ds v r := by
  have obs : Observed ds (.indCtor tag np fs) w := by
    cases rep with
    | value h => cases h with | core h => exact .reference h
    | core h => exact h
  obtain ⟨_,g,rfl,read,rel⟩ := obs.field pos
  obtain ⟨r,calls,same⟩ := rel.calls live
  exact ⟨g,r,read,calls,same⟩

namespace Erasure

variable {E : KEnv} {entry : KName} {p rc : AnfModule} {d : AnfFunDecl}
  {e : KExpr} {t : Term} {f : Prefix} {a : AnfAtom} {Δ : Names}

def telescope (n : Nat) (b : Term) := (List.replicate n false).foldr Term.lam b

/-- Arbitrary captured prefixes and positive remaining arities. At each
underapplication the real evaluator returns a larger PAP. On saturation
we run the optimized worker under all arguments in binder order. -/
theorem Plan.pap {ds : Table} {id n : Nat} {xs : List CicVal} {vs : List PureVal}
    (plan : Plan E (d.params.map Prod.fst) ((d.params.map Prod.fst).map AnfAtom.var).reverse e t f a Δ)
    (worker : ds[id]? = some d) (nd : (d.params.map Prod.fst).Nodup)
    (code : d.body = f (.ret a)) (arity : d.params.length = xs.length + n + 1)
    (args : Arguments ds (xs.map BoundaryValue.core) vs) :
    Observed ds (.closure false (telescope n t) xs.reverse) (.pap id d.params.length vs) := by
  induction n generalizing xs vs with
  | zero =>
    have count : xs.length = vs.length := by simpa using argument_length args
    refine .closure worker rfl (by omega) ?_
    intro x q fuel v arg ev
    have more : Arguments ds ((xs ++ [x]).map BoundaryValue.core) (vs ++ [q]) := by
      rw [List.map_append]
      exact append_argument args (.core arg)
    have full : d.params.length = (xs ++ [x]).length := by simp [arity]
    obtain ⟨w,r,k,h⟩ := plan.runKernel (p := ⟨ds,id⟩) worker nd code full
      (fuel := fuel) (v := v) (by simpa [telescope] using ev) more
    exact .done (applyPap (n := k) (by simp [arity,count]) h) (.reference r)
  | succ n ih =>
    have count : xs.length = vs.length := by simpa using argument_length args
    refine .closure worker rfl (by omega) ?_
    intro x q fuel v arg ev
    have more : Arguments ds ((xs ++ [x]).map BoundaryValue.core) (vs ++ [q]) := by
      rw [List.map_append]
      exact append_argument args (.core arg)
    have under : (vs ++ [q]).length < d.params.length := by simp; omega
    have next := ih (by simp [arity]; omega) more
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at next
    cases fuel with
    | zero => contradiction
    | succ =>
      rw [telescope,List.replicate_succ,List.foldr_cons,reduce] at ev
      cases ev
      exact .done (i := 1) (by rw [evalPureApply,ite_eq_left under]) next

namespace Closure

private theorem entry_body {us : List KLevel} {n fuel : Nat} {src : CicErasureSim.Source}
    {xs : List CicVal} {vs : List PureVal} {v : CicVal} {ds : Table}
    (decoded : ∀ ls g, CicErasureSim.decode E (.const entry ls) = .ok g →
      g = ⟨.delta (telescope n t),List.replicate n false⟩)
    (dec : CicErasureSim.decode E (.const entry us) = .ok src) (len : src.mask.length = xs.length)
    (app : evalCicApp fuel E entry xs us = some v)
    (args : Arguments ds (runtimeArgs src.mask xs) vs) :
    n = xs.length ∧ Arguments ds (xs.map BoundaryValue.core) vs ∧
      ∃ k, reduce k xs.reverse t = some v := by
  obtain rfl := decoded _ _ dec
  change (List.replicate n false).length = xs.length at len
  rw [List.length_replicate] at len
  unfold evalCicApp evalCic at app
  rw [dec] at app
  obtain ⟨u,h,r⟩ := Option.bind_eq_some_iff.mp app
  change Arguments ds (runtimeArgs (List.replicate n false) xs) vs at args
  rw [runtimeArgs,len,live_eq] at args
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    obtain ⟨k,ev⟩ := consume (t := t) (σ := []) (i := fuel) len h r
    rw [List.append_nil] at ev
    exact ⟨len,args,k,ev⟩

/-- A lifted lambda captures the surrounding arguments. A named binary
definition can also produce this closure by receiving just its first input. -/
inductive Creation : Nat → Term → Term → Prop where
  | lifted {n b} : Creation n b (.lam false b)
  | pap {b} : Creation 1 b (.app false (.delta (.lam false (.lam false b))) (.var 0))

def pack (tag : UInt16) (b : Term) : Term :=
  .app false (.app true (.lam true (.lam false (.pack tag 1 [0]))) .erased) b

theorem Creation.eval {xs : List CicVal} {b fn tag n}
    (shape : Creation n b fn) (len : n = xs.length) :
    reduce 8 xs.reverse (pack tag fn) =
      some (.indCtor tag 1 [.closure false b xs.reverse]) := by
  cases shape with
  | lifted => rfl
  | pap =>
    obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp len.symm
    rfl

def build (id n dst box : Nat) (tag : UInt16) (ps : Names) : AnfExp :=
  .letVal dst (.mkPap id n (ps.map .var)) (
  .letVal box (.ctorBox tag [.var dst]) (.ret (.var box)))

theorem build_eval {id n dst box tag vs}
    (atEntry : p.funcs[p.entryFunc]? = some d) (nd : (d.params.map Prod.fst).Nodup)
    (code : d.body = build id n dst box tag (d.params.map Prod.fst))
    (len : d.params.length = List.length vs) (k : Nat) :
    evalPureModule (k+3) p vs = some (.ctor tag [.pap id n vs]) := by
  have read := CallArity.readParams [] nd (by rw [List.length_map,len])
  simp only [evalPureModule,atEntry,len,beq_self_eq_true,↓reduceIte,code,build,
    evalPureExp,evalPureRhs,read,Option.map_some]
  simp [evalPureAtoms,evalPureAtom,PureEnv.bind,PureEnv.lookup?]

/-- The final table, source decoder and mathematical declaration align
on a constructor with a functional field. Its one type argument is erased. -/
structure Program (E : KEnv) (entry : KName) (p : AnfModule) : Prop where
  workers : ∃ (main d : AnfFunDecl) (id dst box n : Nat) (tag : UInt16)
      (fn t : Term) (e : KExpr) (f : Prefix) (a : AnfAtom) (Δ : Names),
    p.funcs[p.entryFunc]? = some main ∧ p.funcs[id]? = some d ∧
    d.params.length = main.params.length + n + 1 ∧
    Creation main.params.length (telescope n t) fn ∧
    (∀ us src, CicErasureSim.decode E (.const entry us) = .ok src →
      src = ⟨.delta (telescope main.params.length (pack tag fn)),
        List.replicate main.params.length false⟩) ∧
    (∀ ps ty body, E.findDecl? entry = some (.defn entry ps ty body none) →
      (invokeMask E [] body).length = main.params.length ∧
      ∃ c u us tyArg arg, peel main.params.length body =
        some (.app (.app (.const c (u :: us)) tyArg) arg)) ∧
    Plan E (d.params.map Prod.fst) ((d.params.map Prod.fst).map AnfAtom.var).reverse e t f a Δ ∧
    d.body = f (.ret a) ∧
    main.body = build id d.params.length dst box tag (main.params.map Prod.fst) ∧
    ∀ w ∈ p.funcs, w = main ∨ w = d ∨ Syntax.body p (w.params.map Prod.fst) [] w.body = true

theorem Program.returns (src : Program E entry p)
    (compiled : compileKernelToAnf E entry = .ok (p,rc)) :
    ReturnsEvents E entry p rc := by
  obtain ⟨main,d,id,dst,box,n,tag,fn,t,e,f,a,Δ,atEntry,worker,arity,shape,
    kernel,math,plan,code,make,sc⟩ := src.workers
  obtain ⟨owned,unique⟩ := parameters compiled
  refine ⟨⟨(List.getElem?_eq_some_iff.mp atEntry).choose,fun w hw =>
    ⟨hygienic compiled w hw,?_⟩⟩,owned,?_⟩
  · rcases sc w hw with rfl|rfl|ok
    · rw [make]
      have lt : w.params.length < d.params.length := by omega
      simp [build,Syntax.body,Syntax.rhs,Syntax.arity,Syntax.atom,worker,lt,
        List.all_eq_true]
      exact fun _ b hb => ⟨b,hb⟩
    · rw [code]
      exact (plan.scope p).2.2 _ (by rw [Syntax.body]; exact (plan.scope p).2.1)
    · exact ok
  intro ev vs event args
  cases event with
  | @kernel fuel xs v us g dec len app =>
    obtain ⟨count,inputs,k,run⟩ := entry_body kernel dec len app args
    obtain rfl := reduce_unique run (shape.eval count)
    have rel := plan.pap (n := n) worker (unique d (List.mem_of_getElem? worker)) code
      (by rw [arity,count]) inputs
    have length : main.params.length = vs.length := by
      simpa [count] using argument_length inputs
    exact ⟨_,.core (.box (.cons rel .nil)),_,
      build_eval atEntry (unique main (List.mem_of_getElem? atEntry)) make length 0⟩
  | @math ps ty body xs v decl call =>
    obtain ⟨mask,_,_,_,_,_,strip⟩ := math _ _ _ decl
    obtain ⟨_,eq,eval⟩ := invoke_body call
    rw [← call.mask_length [],mask,strip] at eq
    cases eq
    cases eval

end Closure

namespace Production
open CicErasureSim.Examples Closure

inductive Capture where
  | lifted
  | named

namespace Capture

def method := KName.mkSimple "method"
def fn := piE nat nat
def sum := op2 "Nat" "add" (.bvar 1) (.bvar 0)
def field : Capture → KExpr
  | .lifted => lam nat sum
  | .named => .app (constE method) (.bvar 0)
def body (mode : Capture) := lam nat (call someName [one] [fn,field mode])
def env (mode : Capture) : KEnv :=
  {decls := optionBlock :: .defn root [] (piE nat (opt one fn)) mode.body none ::
    match mode with
    | .lifted => []
    | .named => [.defn method [] (piE nat fn) (lam nat (lam nat sum)) none]}

def addTerm : Term :=
  .app false (.app false (.lam false (.lam false (.natPrim .add))) (.var 1)) (.var 0)

def decodedField : Capture → Term
  | .lifted => .lam false addTerm
  | .named => .app false (.delta (.lam false (.lam false addTerm))) (.var 0)

private def plus : Prefix := fun k =>
  .letVal 4 (.runtimeCall (.numeric .add) [.var 0,.var 2]) k

private def start : AnfFunDecl := {
  name := "entry", params := [(0,.owned)], nextFreshId := 6
  signature := {slots := [(0,.scannedPtr 0,false)]}
  origin := some {decl := root}
  body := build 1 2 2 4 1 [0] }

private def worker (mode : Capture) : AnfFunDecl := {
  name := match mode with | .lifted => "_lam_0" | .named => "method"
  params := [(0,.owned),(2,.owned)], nextFreshId := 6
  signature := {slots := match mode with
    | .lifted => [(2,.scannedPtr 0,false)]
    | .named => [(0,.scannedPtr 0,false),(2,.scannedPtr 0,false)]}
  origin := match mode with
    | .lifted => some {decl := root, path := [("lam",0)]}
    | .named => some {decl := method}
  body := plus (.ret (.var 4)) }

private theorem layout (mode : Capture) : output mode.env = ⟨[start,mode.worker],0⟩ := by
  cases mode <;> witness_refl

theorem compiles (mode : Capture) : ConePure mode.env root ∧ Accepted mode.env := by
  refine ⟨⟨⟨[],piE nat (opt one fn),mode.body,rfl⟩,?_,?_,?_⟩,accept ?_⟩
  · intro d hd
    cases mode <;> simp [env] at hd <;> rcases hd with rfl | rfl | rfl <;> trivial
  · cases mode <;> decide +kernel
  · apply checkRules_sound; cases mode <;> rfl
  · cases mode <;> decide +kernel

theorem program (mode : Capture) : Program mode.env root (output mode.env) := by
  rw [mode.layout]
  refine ⟨start,mode.worker,1,2,4,0,1,mode.decodedField,addTerm,sum,plus,.var 4,[4,0,2],
    rfl,rfl,rfl,?_,?_,?_,?_,rfl,rfl,?_⟩
  · cases mode
    · exact .lifted
    · exact .pap
  · intro us src dec
    cases us with
    | nil =>
      have h : CicErasureSim.decode mode.env (.const root []) =
          .ok ⟨.delta (.lam false (pack 1 mode.decodedField)),[false]⟩ := by
        cases mode <;> witness_refl
      rw [h] at dec
      cases dec
      rfl
    | cons u us =>
      have h : CicErasureSim.decode mode.env (.const root (u::us)) = .error .unsupported := by
        cases mode <;> rfl
      rw [h] at dec
      contradiction
  · intro ps ty b decl
    have h : mode.env.findDecl? root = some (.defn root [] (piE nat (opt one fn)) mode.body none) := rfl
    rw [h] at decl
    cases decl
    exact ⟨by cases mode <;> rfl,someName,one,[],fn,mode.field,rfl⟩
  · exact .binary (d := 4) (Θ := [0,2]) (.var (i := 1) (a := .var 0) rfl rfl)
      (.var (i := 0) (a := .var 2) rfl rfl) .add (by decide)
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    exact hw.imp_right Or.inl

/-- Both ways of producing an escaping addition closure, for every
source event and every argument vector accepted at the boundary. -/
theorem stages (mode : Capture) :
    let p := output mode.env
    let rc := perceusCompileModule p
    ReturnsEvents mode.env root p rc ∧
      ∀ {xs v k}, evalPureModule k p xs = some v → ∃ r h, Owned rc xs v r h := by
  intro p rc
  refine ⟨mode.program.returns mode.compiles.2.2,?_⟩
  intro xs v k run
  exact owned_of_checked (by unfold p rc; cases mode <;> witness_refl) run

def event (x : Nat) : Event :=
  ⟨[.core (.nat x)],.core (.indCtor 1 1 [.closure false addTerm [.nat x]])⟩

theorem source (mode : Capture) (x : Nat) : CicSemantics mode.env root (event x) := by
  exact .kernel (xs := [.nat x]) (fuel := 10) (us := [])
    (fn := ⟨.delta (.lam false (pack 1 mode.decodedField)),[false]⟩)
    (by cases mode <;> witness_refl) rfl (by cases mode <;> witness_refl)

/-- Project and invoke the returned field. The heap and target call
both refer to the function object produced by the entry. The argument
may be an arbitrarily large boxed natural. -/
theorem invoke (mode : Capture) (x y : Nat) :
    let p := output mode.env
    ∃ w f k i r h,
      evalPureModule k p [.nat x] = some w ∧
      Owned (perceusCompileModule p) [.nat x] w r h ∧
      evalPureRhs 1 p.funcs [(0,w)] (.projField 0 0) = some f ∧
      evalPureRhs i p.funcs [(0,f),(1,.nat y)] (.applyN (.var 0) [.var 1]) =
        some (.nat (x+y)) := by
  intro p
  obtain ⟨w,result,k,run⟩ := mode.stages.1.2.2 _ _ (mode.source x) (.cons (.core (.nat x)) .nil)
  have live : Observed.Live p.funcs (.closure false addTerm [.nat x]) [.nat y] (.nat (x+y)) :=
    .cons (fuel := 8) (g := .nat (x+y)) (.nat y) rfl .nil
  obtain ⟨f,v,read,calls,same⟩ := result.project_calls (i := 0) rfl live
  obtain ⟨r,h,own⟩ := mode.stages.2 run
  cases calls with
  | @cons _ _ _ _ _ i call rest =>
    cases rest
    rw [same.nat] at call
    exact ⟨_,f,k,i+1,r,h,run,own,read,call⟩

private theorem wrong_worker {ds : Table} {x : PureVal} {n : Nat}
    (wrong : (ds[1]?).map AnfFunDecl.name ≠ some "cic.1")
    (h : Related ds (.closure false addTerm [.nat 0]) (.pap 1 n [x])) : False := by
  cases h with
  | clos _ loc =>
    rw [addTerm,emit] at loc
    exact wrong (congrArg (Option.map AnfFunDecl.name) loc.head)

/-- The reference eraser places the complete expression tree at the
code address. Both optimized workers have distinct declaration names. -/
theorem obstruction (mode : Capture) :
    let p := output mode.env
    ¬ Realized mode.env root p (perceusCompileModule p) := by
  intro p old
  obtain ⟨w,r,k,ev⟩ := old.2.2 _ _ (mode.source 0) (.cons (.core (.nat 0)) .nil)
  have out : w = .ctor 1 [.pap 1 2 [.nat 0]] := by
    unfold p at ev
    rw [mode.layout] at ev
    match k with
    | 0 | 1 | 2 => contradiction
    | _+3 => cases ev; rfl
  subst w
  cases r with
  | core h =>
    cases h with
    | box fs =>
      cases fs with
      | cons fn _ =>
        apply wrong_worker _ fn
        unfold p
        rw [mode.layout]
        cases mode <;> decide +kernel

theorem reference_obstruction :
    ¬ ∀ {env entry p rc}, ConePure env entry → compileKernelToAnf env entry = .ok (p,rc) →
      Realized env entry p rc :=
  fun sound => obstruction .lifted (sound (compiles .lifted).1 (compiles .lifted).2.2)

end Capture
end Production

namespace Closure

/-- Evaluation of a local function called through its let binder. -/
def localCall (i : Nat) (b : Term) : Term :=
  .app false (.lam false (.app false (.var 0) (.var (i+1)))) (.lam false b)

theorem inline_call {i k : Nat} {ρ : List CicVal} {v : CicVal}
    (ev : reduce k ρ (localCall i t) = some v) :
    ∃ n, reduce n ρ (.app false (.lam false t) (.var i)) = some v := by
  cases k with
  | zero => contradiction
  | succ k =>
    obtain ⟨_,_,_,head,arg,run⟩ := app_inv ev
    cases k with
    | zero => contradiction
    | succ k =>
      cases head
      cases arg
      obtain ⟨_,_,_,fn,input,body⟩ := app_inv run
      cases k with
      | zero => contradiction
      | succ k =>
        cases fn
        refine ⟨k+2,?_⟩
        rw [reduce]
        change ρ[i]? = some _ at input
        simp only [reduce,input]
        exact body

/-- The optimized program may inline the closure and discard the PAP.
Its arithmetic plan consumes the callee's parameter and lexical frame.
The function is let-bound in the actual decoded source. -/
structure Inlined (E : KEnv) (entry : KName) (p : AnfModule) : Prop where
  worker : ∃ (d : AnfFunDecl) (i : Nat) (e ty : KExpr) (name : KName)
      (t : Term) (f : Prefix) (a : AnfAtom) (Δ : Names),
    p.funcs[p.entryFunc]? = some d ∧
    (∀ us src, CicErasureSim.decode E (.const entry us) = .ok src →
      src = ⟨.delta (telescope d.params.length (localCall i t)),
        List.replicate d.params.length false⟩) ∧
    (∀ ps kind body, E.findDecl? entry = some (.defn entry ps kind body none) →
      (invokeMask E [] body).length = d.params.length ∧
      ∃ n ft, peel d.params.length body =
        some (.letE n ft (.lam name ty e) (.app (.bvar 0) (.bvar (i+1))))) ∧
    Plan E (d.params.map Prod.fst) ((d.params.map Prod.fst).map AnfAtom.var).reverse
      (.app (.lam name ty e) (.bvar i)) (.app false (.lam false t) (.var i)) f a Δ ∧
    d.body = f (.ret a) ∧
    ∀ w ∈ p.funcs, w = d ∨ Syntax.body p (w.params.map Prod.fst) [] w.body = true

theorem Inlined.realized (src : Inlined E entry p)
    (compiled : compileKernelToAnf E entry = .ok (p,rc)) : Realized E entry p rc := by
  obtain ⟨d,i,e,ty,name,t,f,a,Δ,atEntry,kernel,math,plan,code,others⟩ := src.worker
  obtain ⟨owned,unique⟩ := parameters compiled
  refine ⟨⟨(List.getElem?_eq_some_iff.mp atEntry).choose,fun w hw =>
    ⟨hygienic compiled w hw,?_⟩⟩,owned,?_⟩
  · rcases others w hw with rfl|ok
    · rw [code]
      exact (plan.scope p).2.2 _ (by rw [Syntax.body]; exact (plan.scope p).2.1)
    · exact ok
  intro ev vs event args
  cases event with
  | @kernel fuel xs v us g dec len app =>
    obtain ⟨len,args,k,ev⟩ := entry_body kernel dec len app args
    obtain ⟨_,call⟩ := inline_call ev
    obtain ⟨w,rep,run⟩ := plan.runKernel atEntry (unique d (List.mem_of_getElem? atEntry))
      code len call args
    exact ⟨w,.core rep,run⟩
  | @math ps kind body xs v decl call =>
    obtain ⟨mask,_,_,strip⟩ := math _ _ _ decl
    obtain ⟨_,eq,eval⟩ := invoke_body call
    rw [← call.mask_length [],mask,strip] at eq
    cases eq
    cases eval with
    | letE lam _ => cases lam

end Closure

namespace Production.Capture
open CicErasureSim.Examples Closure

def localEnv : KEnv := {decls := [.defn root [] (piE nat nat)
  (lam nat (.letE .anonymous fn (lam nat sum) (.app (.bvar 0) (.bvar 1)))) none]}

private def doubled : Prefix := fun k =>
  .letVal 2 (.runtimeCall (.numeric .add) [.var 0,.var 0]) k

private def localWorker : AnfFunDecl := {
  name := "entry", params := [(0,.owned)], nextFreshId := 4
  signature := {slots := [(0,.scannedPtr 0,false)]}
  origin := some {decl := root}
  body := doubled (.ret (.var 2)) }

theorem local_program : Inlined localEnv root (output localEnv) := by
  have layout : output localEnv = ⟨[localWorker],0⟩ := by witness_refl
  rw [layout]
  refine ⟨localWorker,0,sum,nat,.anonymous,addTerm,doubled,.var 2,[2,0],rfl,?_,?_,?_,
    rfl,fun _ hw => .inl (List.mem_singleton.mp hw)⟩
  · intro us src dec
    cases us with
    | nil =>
      have h : CicErasureSim.decode localEnv (.const root []) =
          .ok ⟨.delta (.lam false (localCall 0 addTerm)),[false]⟩ := by witness_refl
      rw [h] at dec
      cases dec
      rfl
    | cons u us =>
      have h : CicErasureSim.decode localEnv (.const root (u::us)) = .error .unsupported := rfl
      rw [h] at dec
      contradiction
  · intro ps kind b decl
    have h : localEnv.findDecl? root = some (.defn root [] (piE nat nat)
        (lam nat (.letE .anonymous fn (lam nat sum) (.app (.bvar 0) (.bvar 1)))) none) := rfl
    rw [h] at decl
    cases decl
    exact ⟨rfl,.anonymous,fn,rfl⟩
  · exact .beta (f := id) (g := doubled) (.var (i := 0) (a := .var 0) rfl rfl)
      (.binary (d := 2) (Θ := [0]) (.var (i := 1) (a := .var 0) rfl rfl)
        (.var (i := 0) (a := .var 0) rfl rfl) .add (by decide))

theorem local_stages :
    let p := output localEnv
    let rc := perceusCompileModule p
    ConePure localEnv root ∧ compileKernelToAnf localEnv root = .ok (p,rc) ∧
    Realized localEnv root p rc ∧
      ∀ {xs v k}, evalPureModule k p xs = some v → ∃ r h, Owned rc xs v r h := by
  intro p rc
  have compiled : Accepted localEnv := accept (by decide +kernel)
  refine ⟨⟨⟨_,_,_,rfl⟩,?_,by decide +kernel,checkRules_sound rfl⟩,
    compiled.2,local_program.realized compiled.2,?_⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    trivial
  · intro xs v k run
    exact owned_of_checked (by witness_refl) run

end Production.Capture
end Erasure
end Sinter.Assurance
