# SPDX-License-Identifier: AGPL-3.0-only
"""Clients of pinned upstream search, simulation and Advent of Code solvers.

Every client constructs its own instance from the numeric input. No puzzle
input files or upstream main programs are used. The smoke results are from
stock Lean 4.37.1 at n=17. Module order follows dependency order.
"""

CASES = {}


def _case(name, repo, rev, digest, n, expected, description, source, *, root=""):
    CASES["puzzle-" + name] = dict(
        repo=repo, rev=rev, root=root, units=list(digest), digest=digest,
        family="puzzle", n=n, small=17, expected=expected,
        description=description, source=source.lstrip(),
    )


_case(
    "forest-squares", "ramipellumbi/advent-of-code-2026",
    "22952eb475d8278a835fd3eef9ab0660b2fd5d71",
    {
        "Advent2026/Day03": "2f4e61f81f0da5ae1fcd878d1147befb23271e1bd3bec9a769dfb12706c1f483",
    },
    57, 8_120,
    "Read a forest map and count axis-aligned and tilted tree squares.",
    r"""
import Advent2026.Day03

def forest (n : Nat) : String :=
  let w := n + 5
  String.intercalate "\n" ((List.range w).map fun r =>
    String.ofList ((List.range w).map fun c =>
      if (r*37 + c*97 + r*c*7 + n) % 19 < 3 then '#' else '.'))

def bench (n : Nat) : Nat :=
  let input := forest n
  Advent2026.Day03.part1 input * 1009 + Advent2026.Day03.part2 input
""",
)


_case(
    "graph-eccentricity", "ramipellumbi/advent-of-code-2026",
    "22952eb475d8278a835fd3eef9ab0660b2fd5d71",
    {
        "Advent2026/Day06": "a3239f2229a38e071fa5d8ffc78bce5fcae88d4cb645b0e9467db0594c7e2a24",
    },
    1_250, 32_004,
    "Build a cyclic graph with shortcuts and find the radius and center vertex by repeated breadth-first search.",
    r"""
import Advent2026.Day06

open Advent2026.Day06

def bench (n : Nat) : Nat := Id.run do
  let size := n+3
  let edges := (List.range size).map fun v => [v, (v+1)%size, (v*31+n/7+3)%size]
  let g := buildGraph edges
  let mut best := size
  let mut center := 0
  let mut total := 0
  for v in [:size] do
    let ecc := (eccentricity g v).getD size
    total := total + ecc
    if ecc < best then
      best := ecc
      center := v
  return (total*size+center)*size+best
""",
)


_case(
    "roll-erosion", "ngrislain/lean-adventofcode-2025",
    "c4272a9fa83cf46136023e3c8a3529e62ef10c44",
    {
        "LeanAdventofcode2025/Day4": "44e1b8dc3ebcde32bebb668830e7452cd450a10b4183c6dfc97d9f59e32d4a5a",
    },
    95, 15_489,
    "Remove all rolls initially reachable by forklift and iterate until no additional roll becomes accessible.",
    r"""
import LeanAdventofcode2025.Day4

def warehouse (n : Nat) : List String :=
  (List.range (n+2)).map fun r =>
    String.ofList ((List.range (n+3)).map fun c =>
      if (r*17 + c*53 + r*c + c*c + n) % 101 < 67 then '@' else '.')

def bench (n : Nat) : Nat :=
  let g := Day4.parseGrid (warehouse n)
  Day4.countSlots g * (g.rows*g.cols+1) + Day4.removeAllAccessible g
""",
)


_case(
    "beam-timelines", "ngrislain/lean-adventofcode-2025",
    "c4272a9fa83cf46136023e3c8a3529e62ef10c44",
    {
        "LeanAdventofcode2025/Day7": "939be401aeb1fa16510ed6ab3b40b27079fcf3c5bca9540c4d159fb98d69554b",
    },
    550, 35_000_305,
    "Propagate, merge and count beams and alternate paths through a changing field of splitters.",
    r"""
import LeanAdventofcode2025.Day7

def grid (n : Nat) : List String :=
  let width := 97
  (List.range (n+1)).map fun r =>
    String.ofList ((List.range width).map fun c =>
      if r == 0 then (if c == width/2 then 'S' else '.')
      else if (r*r*11 + r*71 + c*31 + r*c*113 + n)%101 < 37 then '^' else '.')

def bench (n : Nat) : Nat :=
  let lines := grid n
  Day7.solvePart1 lines * 1000003 + Day7.solvePart2 lines % 1000003
""",
)


_case(
    "sparse-life", "elanroth/life-lean",
    "0c1da2f79c7cfbec3b55e412093ffb3b71fdc681",
    {
        "Life/Basic": "9e93942a04b40cdbd47adf51cacdb0cd51d617c49b847a897746e650c9f04339",
        "Life/Locality": "0f069f2bceeef5bccb2ab3fea956fcf4b118b074a3f408253d6815db6cd6a97f",
        "Life/Finite": "afd0a45e75d3494945adff08efa36743c93685ecb3cfa632dfdf294876ba77d9",
    },
    96, 948,
    "Evolve a finite asymmetric Life pattern, scoring the population and spread at each generation.",
    r"""
import Life.Finite

def bench (n : Nat) : Nat := Id.run do
  let mut board : List Life.Cell := [(0,1), (1,0), (2,0), (1,1), (1,2)]
  let mut total := 0
  for _ in [:n] do
    board := Life.stepF Life.conway board
    total := total + board.foldl (fun acc p => acc + 1 + p.1.natAbs + p.2.natAbs) 0
  return total
""",
)


_case(
    "legal-plies", "theoriclabs/leanchess",
    "fef65101f951c6fe96b8b8794ff3d91eece33a22",
    {
        "domain/Game": "4dcd70f06fe521ab9ccae2c3379286f504ee64821ea67120c24d821f34ca81cf",
    },
    130, 785,
    "Generate legal continuations, count reply subtrees and play a deterministic walk through changing chess positions.",
    r"""
import domain.Game

open LeanChess

def bench (n : Nat) : Nat := Id.run do
  let mut pos := opening
  let mut total := 0
  let mut seed := n+17
  for i in [:n] do
    let moves := legalMoves pos
    if moves.isEmpty then
      pos := opening
    else
      seed := (seed*48271+1)%2147483647
      let some chosen := moves[seed % moves.length]? | return total
      if i % 31 == 0 then total := total + perft pos 2
      total := total + moves.length
      pos := (applyMove pos chosen).getD opening
  return total
""",
)


_case(
    "tile-replay", "Beneficial-AI-Foundation/lean-2048",
    "d5d4f6214893a6d9d87c10e491432c9ec6ef9ebb",
    {
        "CODE/Game": "9e960091bc1b20c5ce8bfb7410436737be88392f77446af53e7c5ebc77e55820",
    },
    9_500, 33_541,
    "Exercise an upstream tile-board state transition including merges, restarts, placement and move effects.",
    r"""
import CODE.Game

open Lean2048

def rollsFor (x : Nat) : Rolls := ⟨⟨x,x/19⟩,⟨x/67,x/761⟩⟩

def bench (n : Nat) : Nat := Id.run do
  let mut seed := n + 71
  let mut s := newGame 0 (rollsFor seed)
  let mut tally := 0
  for _ in [:n] do
    seed := (seed*48271+1)%2147483647
    let dir : Dir := match seed%4 with
      | 0 => .left
      | 1 => .right
      | 2 => .down
      | _ => .up
    let action : Action := if s.over then .newGame else if s.won then .keepGoing else .move dir
    s := step s action (rollsFor seed)
    tally := tally + s.effects.points + s.effects.glides.length
  return tally * 193 + s.score + s.best
""",
    root="SRC/LEAN",
)


_case(
    "reverse-index", "alexvanyo/advent-of-code-lean",
    "f9a5d9d2c3e631b8e3973a0978b9b7fbbfc82e5e",
    {
        "AdventOfCode2026/Day": "9073bdf7222b6c64d922d313b83c7e817b262d57d924e62eadae114fef3626aa",
        "AdventOfCode2026/Day08/Solution": "131656894bd25754fb4b63b279830883a06912e2d139e664aece55de5f145e9c",
    },
    35_000, 236_439,
    "Use the recursive triangular-index solver to read a distant substring of a recursively extended sequence.",
    r"""
import AdventOfCode2026.Day08.Solution

open AdventOfCode2026.Day08

def bench (n : Nat) : Nat :=
  let problem : Problem := ⟨"abcdefghijk", n*n+1, n+1, by decide, Nat.succ_pos _⟩
  (solvePart2 problem).toList.foldl (fun total c => (total*31+c.toNat)%1000003) 0
""",
)
