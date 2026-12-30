-- SPDX-License-Identifier: AGPL-3.0-only
import Solver

-- Independent checker for the emitted addition-only LRAT fragment.
-- It never calls the solver's propagation, resolution, or trail code.
def checkHints (db : Database) (n : Nat) (lemma : Clause) (ids : List Nat) : Bool := Id.run do
  let mut facts : Array Int := Array.replicate (n+1) 0
  for lit in lemma do
    if lit = 0 || lit.natAbs > n || facts[lit.natAbs]! != 0 then return false
    facts := facts.set! lit.natAbs (-lit)
  let mut contradicted := false
  for id in ids do
    if contradicted || id = 0 || id > db.size then return false
    let mut unknown : Array Int := #[]
    for lit in db[id-1]! do
      let known := facts[lit.natAbs]!
      if known = lit then return false
      if known = 0 then unknown := unknown.push lit
    match unknown.toList with
    | [] => contradicted := true
    | [lit] => facts := facts.set! lit.natAbs lit
    | _ => return false
  return contradicted

def parseAddition (line : String) : Option (Nat × Clause × List Nat) := do
  let id::tail := tokens line | none
  let literals := tail.takeWhile (· != "0")
  let "0"::rest := tail.drop literals.length | none
  guard (rest.getLast? == some "0")
  let clause ← literals.mapM String.toInt?
  let hints ← rest.dropLast.mapM String.toNat?
  return (← id.toNat?,clause.toArray,hints)

def verifyLrat (f : Formula) (path : String) : IO Bool := do
  let mut db := f.clauses
  let mut done := false
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let some (id,lemma,ids) := parseAddition line | return false
    if done || id != db.size+1 then return false
    unless checkHints db f.vars lemma ids do return false
    db := db.push lemma
    done := lemma.isEmpty
  return done

def verifyModel (f : Formula) (m : Clause) : Bool :=
  m.size == f.vars && f.clauses.all (fun c => c.any (fun l => m[l.natAbs-1]! == l))

def runOne (src dst : String) : IO Unit := do
  let f ← readDimacs src
  match ← solve f.clauses (blank f.vars) "" with
  | .sat m =>
    unless verifyModel f m do throw (IO.userError "bad model")
    IO.FS.writeFile dst ("v " ++ spaced m ++ " 0\n")
    IO.println s!"SAT {m.size}"
  | .unsat proof =>
    IO.FS.writeFile dst proof
    unless ← verifyLrat f dst do throw (IO.userError "invalid LRAT")
    IO.println s!"UNSAT verified {proof.length}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["verify",src,proof] =>
    return if ← verifyLrat (← readDimacs src) proof then 0 else 1
  | [src,dst] => runOne src dst
  | [a,b,c,d] =>
    runOne a b
    runOne c d
  | _ =>
    IO.eprintln "usage: sat [verify] input.cnf certificate [input.cnf certificate]"
    return 2
  return 0
