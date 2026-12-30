/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.NatLoopUnswitch
open Sinter.Core Sinter.Core.AlgebraicAnalysis Sinter.Core.NatLoopUnswitch
open Sinter.Perceus Sinter.Perceus.LowerM Sinter.Ir

namespace ApaNatChecks

def index : SRegion :=
  .loop 7 #[0] #[3] (.seq
    (.step (.set {dst := 1,expr := .imm .add64 0 3}))
    (.step (.edge ⟨7,0,#[0],#[1]⟩))) #[]

def nested : SRegion :=
  .loop 3 #[] #[] (.seq (.effect (.trap 0)) (.branch 1 index (.switch 0 #[index] index #[]) #[])) #[]

def guardLoop (test : NumOp) (next : AnfAtom := .var 5) : AnfExp :=
  .letVal 2 (.arrayLen 0) <|
  .letVal 3 (.runtimeCall (.numeric test) [.var 1,.var 2]) <|
  .ifScalar (.var 3)
    (.letVal 4 (.arrayGet 0 (.var 1) (some 37)) <|
     .letVal 5 (.runtimeCall (.numeric .add) [.var 1,.scalar 1]) <|
     .jmp 7 [.var 0,next])
    (.ret (.var 1))

def plan (e : AnfExp) := analyze? {} 7 [0,1] e (.jmp 7 [.var 0,.scalar 0])

-- #tooth. Equality at the stop can reach a real fallback. A second
-- returning edge with zero progress must also prevent specialization.
example : (plan (guardLoop .le)).isNone = true := by decide +kernel
example : (plan (guardLoop .lt (.var 1))).isNone = true := by decide +kernel
example : (plan (guardLoop .lt)).isSome = true := by decide +kernel

def forks (c : UInt64) : AnfExp :=
  .letVal 2 (.arrayLen 0) <|
  .letVal 3 (.runtimeCall (.numeric .lt) [.var 1,.var 2]) <|
  .ifScalar (.var 3)
    (.ifScalar (.var 1)
      (.letVal 4 (.runtimeCall (.numeric .add) [.var 1,.scalar 1]) (.jmp 7 [.var 0,.var 4]))
      (.letVal 5 (.runtimeCall (.numeric .add) [.var 1,.scalar c]) (.jmp 7 [.var 0,.var 5])))
    (.ret (.var 1))

example : (plan (forks 1)).isSome = true := by decide +kernel
example : (plan (forks 2)).isNone = true := by decide +kernel

def altered (r : AnfRhs) : AnfExp :=
  .letVal 2 (.arrayLen 0) <|
  .letVal 3 (.runtimeCall (.numeric .lt) [.var 1,.var 2]) <|
  .ifScalar (.var 3)
    (.letVal 4 r <|
     .letVal 5 (.runtimeCall (.numeric .add) [.var 1,.scalar 1]) <|
     .jmp 7 [.var 4,.var 5])
    (.ret (.var 1))

example : (plan (altered (.arrayPushCow 0 (.scalar 1)))).isNone = true := by decide +kernel
example : (plan (altered (.arraySetCow 0 (.var 1) (.scalar 1)))).isSome = true := by decide +kernel

def byteLoop (a : Nat) : AnfExp :=
  .jp 7 [1]
    (.letVal 3 (.runtimeCall (.numeric .lt) [.var 1,.var 2]) <|
     .ifScalar (.var 3)
       (.letVal 4 (.runtimeCall (.bytes .get) [.var a,.var 1]) <|
        .letVal 5 (.runtimeCall (.numeric .add) [.var 1,.scalar 1]) <|
        .jmp 7 [.var 5])
       (.ret (.var 1)))
    (.jmp 7 [.scalar 0])

def externalBound (a : Nat) : AnfExp :=
  .letVal 2 (.arrayLen 0) (byteLoop a)

def slots (e : AnfExp) : List SinterSlot :=
  let d : AnfFunDecl :=
    {name := "read", params := [(0,.borrowed),(9,.borrowed)], body := e}
  let f := (lowerWithOrigins false [] 160 d 512 Scalar.fuse (join := lowerJoin)).2.1
  (List.range f.numOps.toNat).filterMap f.getSlot?

def emitted (e : AnfExp) := slots (.jp 7 [0,1] e (.jmp 7 [.var 0,.scalar 0]))

def sizes (xs : List SinterSlot) := xs.countP fun
  | .sliceLoad .w64 _ _ 0 _ _ 8 => true
  | _ => false

def mainCheck : IO Unit := do
  let counts := fun (h : UInt16) => if h == 3 then 4 else 5
  let answer := (affine.fold index).bind (· 0)
  let some (0,k) := answer | throw (IO.userError "missing affine closure")
  unless k.eval counts == 15 do throw (IO.userError "wrong affine closure")
  let c := (costs (localCost fun _ => ⟨.const 1,.const 1⟩)).fold nested
  unless c.steps.eval counts == 124 && c.allocs.eval counts == 4 do
    throw (IO.userError "bad nested polynomial")
  let bytes := slots (externalBound 0)
  unless sizes bytes == 1 && sizes (slots (externalBound 9)) ≥ 2 &&
      bytes.any (fun | .sliceLoad .w8 _ _ 0 _ _ 24 => true | _ => false) do
    throw (IO.userError "lost the owner identity on a packed-byte read")
  let separate := slots (.letVal 2 (.atom (.var 9)) (byteLoop 0))
  unless sizes separate == 2 &&
      separate.countP (fun | .cmp .ule false .. => true | _ => false) == 1 do
    throw (IO.userError "expected one stop ≤ length guard and a checked cold copy")
  let fast := emitted (guardLoop .lt)
  let refused := emitted (guardLoop .le)
  unless sizes fast == 1 && sizes refused ≥ 2 do throw (IO.userError "incorrect length hoisting")
  unless fast.any (fun | .sliceLoad .w64 _ _ 0 _ _ 24 => true | _ => false) &&
    fast.any (fun | .aluImm .add64 _ _ 1 => true | _ => false) &&
    fast.countP (fun | .brCond .. => true | _ => false) == 1 &&
    !fast.any (fun | .call .. => true | _ => false) do
    throw (IO.userError "expected one unsigned loop test, a direct load and raw increment")
  IO.println "PASS affine, nested costs, strict guard, length stability and emitted SSA"

end ApaNatChecks

def main := ApaNatChecks.mainCheck
