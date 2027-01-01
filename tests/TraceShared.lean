-- SPDX-License-Identifier: AGPL-3.0-only
/-! A sharing diagnostic is an observable operation. Each client tests the
    returned value too, including a snapshot that must survive a write. -/
set_option autoImplicit false
set_option compiler.extract_closed false
namespace TraceShared

@[noinline] def source (n : Nat) := #[n,n+1]
@[noinline] def probe (xs : Array Nat) :=
  (dbgTraceIfShared "reused α" xs).modify 0 (· + 1)

def shared (n : Nat) : Nat :=
  let old := source n
  let next := probe old
  next[0]! + old[0]!

def exclusive (n : Nat) := (probe (source n))[0]!
def immediate (n : Nat) := dbgTraceIfShared "number" n + 1

def terminated (n : Nat) : Nat :=
  let old := source n
  let next := (dbgTraceIfShared "left\x00right" old).modify 0 (· + 1)
  next[0]! + old[0]!

def dynamic (n : Nat) := (dbgTraceIfShared (toString n) (source n)).size
def unrelated (n : Nat) := (source n)[0]! + 2

@[noinline] def rows (n : Nat) := (Array.range n).map fun _ => Array.range n
@[noinline] def heads (a : Array (Array Nat)) := a.foldl (fun v row => v + row[0]!) 0

-- This callback's proof argument depends on the outer input.
def uniqueRows (n : Nat) :=
  heads ((rows n).mapFinIdx fun i row _ =>
    (dbgTraceIfShared "unique" row).modify 0 (· + i + 1))

def aliases (n : Nat) :=
  let a := Array.replicate n #[n,n+3]
  let b := a.map (fun row => (dbgTraceIfShared "map" row).modify 0 (· + 1))
  heads b + 17 * heads a

def indexed (n : Nat) :=
  let a := Array.replicate n #[n,n+3]
  let b := a.mapIdx (fun i row => (dbgTraceIfShared "index" row).modify 0 (· + i))
  heads b + 17 * heads a

def dependent (n : Nat) :=
  let a := Array.replicate n #[n,n+3]
  let b := a.mapFinIdx fun i row _ => (dbgTraceIfShared "fin" row).modify 0 (· + i)
  heads b + 17 * heads a

end TraceShared
