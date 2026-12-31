/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.RcSound

/-! Local RC transitions shared by the scalar domain and the proof
that every successful interpreter evaluation has such a path. -/
set_option autoImplicit false
namespace Sinter.Assurance.Lowering
open Perceus Perceus.RcSound

inductive Saved where
  | caller (dst : Nat) (env : RcEnv) (joins : List RcJp) (body : AnfExp)
  | cleanup (pins rest : List RcVal)

inductive Point where
  | exp (h : RcHeap) (env : RcEnv) (joins : List RcJp) (body : AnfExp) (stack : List Saved)
  | ap (h : RcHeap) (fn : RcVal) (args : List RcVal) (stack : List Saved)
  | done (h : RcHeap) (result : RcVal) (stack : List Saved)

def localRhs : AnfRhs → Bool
  | .directCall .. | .applyN .. | .dispatch .. => false
  | _ => true

def bindResult (e : RcEnv) (x : Nat) (v : RcVal) : AnfRhs → RcEnv
  | .projField .. | .arrayGet .. => { e with borrowed := (x,v) :: e.borrowed }
  | _ => e.bindOwned x v

def fields (e : RcEnv) (xs : List Nat) (vs : List RcVal) : RcEnv :=
  { e with borrowed := (xs.zip vs).foldl (fun acc (x,v) => (x,v)::acc) e.borrowed }

def install (d : AnfFunDecl) (vs : List RcVal) : RcEnv × List RcVal :=
  (d.params.zip vs).foldl (fun (e,pins) ((x,bm),v) =>
    match bm with
    | .owned => (e.bindOwned x v,pins)
    | .borrowed => ({ e with borrowed := (x,v)::e.borrowed },v::pins)) ({},[])

def openPap (h : RcHeap) (a rc i n : Nat) (captured args : List RcVal) :
    Except RcFault (List RcVal × RcHeap) :=
  if rc == 1 then
    .ok (captured ++ args,{ h.setCell a .free with freeCount := h.freeCount + 1 })
  else do
    let g ← (h.setCell a (.live (rc-1) (.pap i n captured))).dupVals captured
    .ok (captured ++ args,g)

/-- No recursive call is hidden in the local RHS rule. In particular
the heap supplied to the caller after a call is the callee's final heap. -/
inductive Edge (ds : List AnfFunDecl) : Point → Point → Prop where
  | ret {h e js a s v rest} (read : RcEnv.consumeAtom e a = .ok (v,rest)) :
      Edge ds (.exp h e js (.ret a) s) (.done h v s)
  | rhs {k h e js x r b rep s v g rest}
      (leaf : localRhs r = true) (eval : evalRcRhs k ds h e r = .ok (v,g,rest)) :
      Edge ds (.exp h e js (.letVal x r b rep) s) (.exp g (bindResult rest x v r) js b s)
  | dup {h e js x b s v g} (peek : RcEnv.peekVar? e x = some v)
      (inc : RcHeap.dupVal h v = .ok g) :
      Edge ds (.exp h e js (.dup x b) s) (.exp g (e.bindOwned x v) js b s)
  | drop {k h e js x b s v rest g} (take : RcEnv.consumeOwned e x = .ok (v,rest))
      (dec : RcHeap.dropVal k h v = .ok g) :
      Edge ds (.exp h e js (.drop x b) s) (.exp g rest js b s)
  | cancel {h e js x b s t rest g} (take : RcEnv.consumeReuse e x = .ok (t,rest))
      (free : RcHeap.dropReuseTok h t = .ok g) :
      Edge ds (.exp h e js (.dropReuse x b) s) (.exp g rest js b s)
  | reset {h e js x y n xs b s v rest t vs g} (arity : List.length xs = n)
      (take : RcEnv.consumeOwned e y = .ok (v,rest)) (openCell : RcHeap.resetCtor h v n = .ok (t,vs,g)) :
      Edge ds (.exp h e js (.reset x y n xs b) s)
        (.exp g ((rest.bindReuse x t).bindOwnedMany xs vs) js b s)
  | branch {h e js a t f s n} (read : RcEnv.peekAtom e a = .ok (.scalar n)) :
      Edge ds (.exp h e js (.ifScalar a t f) s) (.exp h e js (if n != 0 then t else f) s)
  | arm {h e js x alts d s v b} (read : RcEnv.peekVar? e x = some v)
      (pick : findMatchingRcAlt h v alts = .ok (some ([],b))) :
      Edge ds (.exp h e js (.cases x alts d) s) (.exp h e js b s)
  | project {h e js x alts d s a xs b rc tag vs} (read : RcEnv.peekVar? e x = some (.ptr a))
      (pick : findMatchingRcAlt h (.ptr a) alts = .ok (some (xs,b)))
      (cell : h.getCell a = .live rc (.ctor tag vs)) :
      Edge ds (.exp h e js (.cases x alts d) s) (.exp h (fields e xs vs) js b s)
  | miss {h e js x alts b s v} (read : RcEnv.peekVar? e x = some v)
      (pick : findMatchingRcAlt h v alts = .ok none) :
      Edge ds (.exp h e js (.cases x alts (some b)) s) (.exp h e js b s)
  | join {h e js j xs target b s} :
      Edge ds (.exp h e js (.jp j xs target b) s) (.exp h e (⟨j,xs,target⟩::js) b s)
  | jump {h e js j args s jp vs rest}
      (find : List.find? (fun p : RcJp => p.jpId == j) js = some jp)
      (arity : jp.params.length = List.length args)
      (take : RcEnv.consumeAtoms e args = .ok (vs,rest)) :
      Edge ds (.exp h e js (.jmp j args) s) (.exp h (rest.bindOwnedMany jp.params vs) js jp.jpBody s)
  | tail {h e js args s d callee rest} {i : Nat} (find : ds[i]? = some d)
      (take : prepareCallArgs e d.params args = .ok (callee,rest)) :
      Edge ds (.exp h e js (.tailCall i args) s) (.exp h callee [] d.body s)
  | call {h e js x args b rep s d callee rest} {i : Nat} (find : ds[i]? = some d)
      (take : prepareCallArgs e d.params args = .ok (callee,rest)) :
      Edge ds (.exp h e js (.letVal x (.directCall i args) b rep) s)
        (.exp h callee [] d.body (.caller x rest js b::s))
  | resume {h v x rest js b s} :
      Edge ds (.done h v (.caller x rest js b::s)) (.exp h (rest.bindOwned x v) js b s)
  | invoke {h e js x r f args b rep s v mid vs rest}
      (form : r = AnfRhs.applyN f args ∨ ∃ ts, r = .dispatch ts f args)
      (fn : RcEnv.consumeAtom e f = .ok (v,mid)) (take : mid.consumeAtoms args = .ok (vs,rest)) :
      Edge ds (.exp h e js (.letVal x r b rep) s) (.ap h v vs (.caller x rest js b::s))
  | partialApp {k h a args s rc i n cap v g}
      (cell : RcHeap.getCell h a = .live rc (.pap i n cap)) (under : cap.length + List.length args < n)
      (ev : evalRcApply k ds h (.ptr a) args = .ok (v,g)) :
      Edge ds (.ap h (.ptr a) args s) (.done g v s)
  | saturate {h a args s rc i n cap d vs g}
      (cell : RcHeap.getCell h a = .live rc (.pap i n cap)) (live : rc ≠ 0)
      (full : n ≤ cap.length + List.length args) (find : ds[i]? = some d) (arity : d.params.length = n)
      (transfer : openPap h a rc i n cap args = .ok (vs,g)) :
      Edge ds (.ap h (.ptr a) args s)
        (.exp g (install d (vs.take n)).1 [] d.body (.cleanup (install d (vs.take n)).2 (vs.drop n)::s))
  | cleanup {k h v pins rest s g} (drop : RcHeap.dropVals k h pins = .ok g) :
      Edge ds (.done h v (.cleanup pins rest::s))
        (if List.isEmpty rest then .done g v s else .ap g v rest s)

inductive Walk {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl {x} : Walk R x x
  | step {x y z} : R x y → Walk R y z → Walk R x z

def initial (p : AnfModule) (xs : List PureVal) (d : AnfFunDecl) : Point :=
  let (vs,h) := encodeArgs {} xs
  .exp h (entryEnv d.params vs) [] (entryBody p.entryFunc d) []

end Sinter.Assurance.Lowering
