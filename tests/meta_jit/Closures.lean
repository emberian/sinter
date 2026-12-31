import Lean.Elab.Command

namespace Closures
open Lean

initialize saved : IO.Ref (Nat → Nat) ← IO.mkRef id

@[noinline] def plus (x y : Nat) := x + y

-- Returning the function in a pair prevents eta expansion. Only the raw
-- plus is warmed directly, so its adapter must own both borrowed arguments.
@[noinline] def capture (x : Nat) : (Nat → Nat) × Nat := (plus x, x)

@[noinline, nospecialize] def app2 (f : Nat → Nat → Nat) (x : Nat) :=
  f x 2
@[noinline, nospecialize] def app3 (f : Nat → Nat → Nat → Nat) (x : Nat) :=
  f x 2 3
@[noinline, nospecialize] def app4 (f : Nat → Nat → Nat → Nat → Nat) (x : Nat) :=
  f x 2 3 4
@[noinline, nospecialize] def app5 (f : Nat → Nat → Nat → Nat → Nat → Nat) (x : Nat) :=
  f x 2 3 4 5

@[noinline, nospecialize] def split (f : Nat → Nat → Nat → Nat) (x : Nat) :
    (Nat → Nat → Nat) × Nat := (f x, x)

@[noinline] def digits (x a b c d : Nat) :=
  x + 1000*a + 100*b + 10*c + d

@[noinline] def update (v : Nat) : BaseIO (Nat × Nat × Nat) := do
  let r ← IO.mkRef v
  let old ← r.get
  r.set (old + 3)
  r.modify (· + 4)
  let prev ← r.swap old
  return (old, prev, ← r.get)

mutual
  partial def left (n : Nat) : Nat :=
    if n == 0 then 0 else right (n - 1) + 1
  partial def right (n : Nat) : Nat :=
    if n == 0 then 0 else left (n - 1) + 2
end

@[noinline] def isApp (e : Expr) := e.isApp
@[noinline] def longName (a b : String) := Name.mkStr7 a b a a b a b

def store : IO Unit := do
  for i in [:24] do
    let x := (2^130 : Nat) + i
    unless plus x i == x + i do throw <| IO.userError "raw"
  for i in [:24] do
    let x := (2^130 : Nat) + i
    let (f, original) := capture x
    saved.set f
    unless original == x do throw <| IO.userError "capture"

def check : IO Unit := do
  let big := (2^130 : Nat)
  let fromEarlier ← saved.swap id
  for i in [:32] do
    let x := big + i
    unless fromEarlier x == big + 23 + x do throw <| IO.userError "escaped pap"
    unless app2 plus x == x + 2 do throw <| IO.userError "apply2"
    unless app3 (fun a b c => a + b*10 + c) x == x + 23 do throw <| IO.userError "apply3"
    unless app4 (fun a b c d => a + b*100 + c*10 + d) x == x + 234 do
      throw <| IO.userError "apply4"
    unless app5 digits x == x + 2345 do throw <| IO.userError "applyN"
    let (g, original) := split (fun a b c => a + 10*b + c) x
    unless original == x && g 2 3 == x+23 && g 3 4 == x+34 do throw <| IO.userError "split"
    unless (← update x) == (x, x+7, x) do throw <| IO.userError "refs"
    unless left (2*i) == 3*i && right (2*i + 1) == 3*i + 2 do
      throw <| IO.userError "mutual recursion"
    let e := mkBVar i
    unless isApp (mkApp e e) && !isApp e do throw <| IO.userError "narrow result"
    let a := toString x
    unless longName a "b" == Name.mkStr7 a "b" a a "b" a "b" do
      throw <| IO.userError "stack args"
  IO.println "closure and reference checks passed"

end Closures
