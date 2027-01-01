-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.LeanExpr

/-! The key, type and body must agree under different consumers and
    interleaved dynamic and fixed arguments. -/
set_option autoImplicit false
namespace WorkerRequestTest
open Sinter.Frontend Sinter.Frontend.WorkerRequest

private def lit (n : Nat) := KExpr.lit (.natVal n)
private def nat := KExpr.const (.mkSimple "Nat") []
private def lam := KExpr.lam .anonymous nat
private def pi := KExpr.forallE .anonymous nat
private def erased := KExpr.sort .zero
private def staticLam := KExpr.lam .anonymous erased
private def staticPi := KExpr.forallE .anonymous erased
private def accept : Policy := fun _ _ _ => true

private def term := KExpr.letE .anonymous nat (.bvar 1)
  (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))
private def mixed : Call := ⟨[lit 5,.bvar 0,lit 7],
  pi (pi (pi (.bvar 2))),lam (lam (lam term))⟩
private def pending := (deferred accept).issue mixed
#guard key pending.1 0 == [(0,lit 5),(2,lit 7)]
#guard pending.2 .signature == staticPi (pi (staticPi (lit 5)))
#guard pending.2 .body == staticLam (lam (staticLam
  (.letE .anonymous nat (.bvar 1) (.app (.app (lit 5) (lit 7)) (.bvar 0)))))

-- A variable can expose another binder after substituting a closure.
private def revealed := (deferred accept).issue
  ⟨[lam (.bvar 0),lit 8],pi (pi nat),lam (.bvar 0)⟩
#guard key revealed.1 0 == [(0,lam (.bvar 0)),(1,lit 8)]
#guard revealed.2 .body == staticLam (staticLam (lit 8))

-- The next decision needs the instantiated domain *and* type tail.
private def dependent : Policy := fun dom tail _ =>
  dom == nat || (dom == lit 3 && tail () == .app (lit 3) (.bvar 0))
private def client : Call :=
  ⟨[lit 3,lit 9],pi (.forallE .anonymous (.bvar 0) (.app (.bvar 1) (.bvar 0))),
    lam (lam (.bvar 0))⟩
#guard key (plan dependent client) 0 == [(0,lit 3),(1,lit 9)]
#guard key (plan dependent {client with args := [lit 4,lit 9]}) 0 == [(0,lit 4)]
#guard (plan accept {mixed with args := [.fvar .anonymous,lam (.bvar 1)]}).isEmpty

-- The answer may be requested in either order or repeatedly.
example (policy : Policy) (c : Call) (k : Part) :
    ((deferred policy).issue c).2 k =
      replay k (eager policy c.args c.type c.value) (original c.type c.value k) :=
  (deferred policy).issue_read c k

-- A declaration referenced only by an erased argument can enlarge the
-- symbol table substantially. The same getter must still reduce locally.
private def getter (extra : Nat) : IO Unit := do
  let cls := KName.mkSimple "Methods"
  let ctor := cls.str "make"
  let access := cls.str "run"
  let inst := KName.mkSimple "instance"
  let entry := KName.mkSimple "entry"
  let ref := fun n => KExpr.const n []
  let decls : List KDecl := [
    .indBlock [⟨cls,[],.sort (.succ .zero),[cls],[ctor],0,0,false,0⟩]
      [⟨ctor,[],.forallE .anonymous (pi nat) (ref cls),cls,0,0,1⟩] [],
    .defn access [] (.forallE .anonymous (ref cls) (pi nat))
      (.lam .anonymous (ref cls) (.proj cls 0 (.bvar 0))) none,
    .defn inst [] (ref cls) (.app (ref ctor) (lam (.bvar 0))) none,
    .defn entry [] (pi nat) (lam (KExpr.mkApps (ref access) [ref inst,.bvar 0])) none]
  let more := (List.range extra).map fun i =>
    KDecl.defn (.num (.mkSimple "unrelated") i) [] nat (lit i) none
  let env := CompileEnv.indexed {decls := decls ++ more}
  let .ok (m,_,_,_) := eraseRecording {} env [("entry",entry)] 256 true true {} [] false false
    | throw (IO.userError "getter erasure failed")
  let [f] := m.funcs | throw (IO.userError "unexpected worker for closed getter")
  let [(x,_)] := f.params | throw (IO.userError "wrong getter arity")
  let .ret (.var y) := f.body | throw (IO.userError "getter did not reduce to a variable")
  unless x == y do throw (IO.userError "getter returned the wrong variable")

#eval getter 0
#eval getter 4096

end WorkerRequestTest
