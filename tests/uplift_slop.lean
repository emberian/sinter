/- SPDX-License-Identifier: AGPL-3.0-only -/
def slowBuild : Nat → List Nat → List Nat
  | 0, acc => acc
  | i+1, acc => slowBuild i (acc ++ [i])

def buildList (n : Nat) : List Nat := slowBuild n []

def fourStages (n : Nat) : Nat :=
  List.foldl Nat.add 0
    (List.map (fun x => x * 3)
      (List.filter (fun x => x % 2 == 0)
        (List.map (fun x => x + 1) (List.range n))))

def deepSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + deepSum xs

/-- Control with the same sequence of appends, expressed using the
    ascending Nat recursor so that the step remains a lexical loop. -/
noncomputable def copyControl (n : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) []
    (fun i acc => List.append acc [Nat.sub (Nat.sub n 1) i]) n

def countCopies (n : Nat) : Nat :=
  (List.filter (fun x => x == 7) (List.replicate n 7)).length

def digits (n : Nat) : Nat := List.foldl Nat.sub 100 (List.range n)

def strideSum (n : Nat) : Nat := (List.range' 2 n 3).sum
def hasFour (n : Nat) : Bool := (List.range n).any (fun x => x == 4)
def onlyZero (n : Nat) : Bool := (List.range n).all (fun x => x == 0)
def outputList (n : Nat) : List Nat :=
  ((List.range n).filter (fun x => x % 2 == 0)).map (fun x => x + 1)

def evenCount (xs : List Nat) : Nat :=
  ((xs.map (fun x => x + 1)).filter (fun x => x % 2 == 0)).length

def repeatedBlock (block : List Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | i+1, acc => repeatedBlock block i (acc ++ block)

def blocks (n : Nat) := repeatedBlock [3,4] n [2]
def joined (xs ys zs : List Nat) := (xs ++ ys) ++ zs
