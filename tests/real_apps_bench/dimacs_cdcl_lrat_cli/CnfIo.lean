-- SPDX-License-Identifier: AGPL-3.0-only
abbrev Clause := Array Int
abbrev Database := Array Clause

structure Formula where
  vars : Nat
  clauses : Database

def tokens (s : String) : List String :=
  ((s.replace "\t" " ").trimAscii.toString.splitOn " ").filter (!·.isEmpty)

def readDimacs (path : String) : IO Formula := do
  let mut db := #[]
  let mut current := #[]
  let mut header := none
  for line in (← IO.FS.readFile path).splitOn "\n" do
    match tokens line with
    | [] | "c"::_ => continue
    | ["p","cnf",n,m] =>
      if header.isSome then throw (IO.userError "duplicate header")
      let some nv := n.toNat? | throw (IO.userError "bad variable count")
      let some nc := m.toNat? | throw (IO.userError "bad clause count")
      header := some (nv,nc)
    | fields =>
      let some (n,_) := header | throw (IO.userError "missing header")
      for field in fields do
        let some lit := field.toInt? | throw (IO.userError "bad literal")
        if lit.natAbs > n then throw (IO.userError "literal out of range")
        if lit = 0 then
          db := db.push current
          current := #[]
        else if !current.contains lit then current := current.push lit
  let some (n,m) := header | throw (IO.userError "missing header")
  if !current.isEmpty || db.size != m then throw (IO.userError "incomplete DIMACS")
  return ⟨n,db⟩

def spaced {α : Type} [ToString α] (xs : Array α) : String :=
  String.intercalate " " (xs.toList.map toString)
