# SPDX-License-Identifier: AGPL-3.0-only
"""External algorithms driven by deterministic, input-scaled clients.

Pins and SHA-256 digests identify the unmodified files in dependency order.
Each small oracle is for bench 17. No Lean project is fetched on import.
"""

CASES = {}


def _case(name, repo, family, n, expected, description, source, *, one=None, link_libs=None):
    rev, hashes = _REPOS[repo]
    units = list(hashes) if one is None else [one]
    case = dict(
        repo=repo, rev=rev, units=units, digest={u: hashes[u] for u in units},
        family=family, description=description, source=source.lstrip(), n=n,
        small=17, expected=expected,
    )
    if link_libs:
        case["link_libs"] = link_libs
    CASES["data-" + name] = case


_REPOS = {
    "alok/LeanDataStructures": (
        "4089a9a27b8f5fb8137a7b0c8ee494a83ce5befa",
        {
            "Ds/RingDeque": "04959bbbea5e5ddce30b764451a4800d78206c8c46801b96323a47a54a17ab53",
            "Ds/BitSet": "1add9bc1296729fbffd385fb53f6889e8538ce0838be1f13d17d51fe03fd69ea",
        },
    ),
    "leanprover-community/batteries": (
        "18769424d1fbdc9c879be31a1c59d2f3aa5622b1",
        {
            "Batteries/Data/BinaryHeap/Basic": "123b4cce0fb7ebf3cba977e53169a100899e28075be732f914951e4cb2ad58b8",
            "Batteries/Data/RunningStats": "be9da65efb188b168fe398e134f00bb6a78d3bef01dd4bda9764e3b5b9e69b65",
        },
    ),
    "FrankBau/bsdfs_lean": (
        "7e46fb62cfe2e0d544fb8e6c98cc2e9513299b67",
        {
            "Bsdfs/BsdfsExec": "3f4afa658707fb92a79bb5adc6afd55db457c5779c2f0d9c262c16a3fe4d33c2",
        },
    ),
    "misterclayt0n/lean-raytracer": (
        "adeb08939afd6bb0d4d5c47a5d75fcdfc51a8718",
        {
            "Raytracing/Vec": "c4d2b9cb9fa234f485c6808463174bf74449c99bcd7025bef8c9a4fb4a0f6232",
            "Raytracing/Ray": "356ecbc63b2e9b41c572e5aa1f6728b1ed831fc21507e2e5f96cba3e632b64c2",
            "Raytracing/Color": "be958058885b2c0cba0a4db299df31b50d8e80f33c15613629a169ad7f1e07c5",
        },
    ),
    "kmill/lean4-raytracer": (
        "205143b32c006199c914cf6f340004137aaaa72a",
        {
            "Render/Vec3": "1cb43681a2f5f7414522331fbc687638b8c3f594dbbf2641318c3432083def65",
        },
    ),
    "alok/TetraGray": (
        "573f83420aa0f19cb2230c27ca019943ced9541f",
        {
            "TetraGray/Clifford": "c6e9d3d2cdcff210ce61148efb069a796c6a91bd0b17ee0f6651a57838bb7edc",
            "TetraGray/Particle": "b970043608a701a5d7a8b90713702a3d955a04b6b0e68fb1f9a42a7bd79d55bb",
            "TetraGray/ODE": "224fd707adff385163a1c39e75f6c47bf4cf7e61cbcd6f083a9fa4eec7868a72",
        },
    ),
}


_case("barrier-dfs", "FrankBau/bsdfs_lean", "graph", 1240, 35352213,
      "Enumerate bounded simple paths in varying circulant digraphs and digest the paths in order.", """
import Bsdfs.BsdfsExec

def vertex (i : Nat) : Fin 23 := ⟨i % 23, Nat.mod_lt _ (by decide)⟩

def circulant (stride : Nat) : Graph 23 where
  succ v := [vertex (v.val+1), vertex (v.val+5), vertex (v.val+stride)]
  pred v := [vertex (v.val+22), vertex (v.val+18), vertex (v.val+23-stride)]

def bench (n : Nat) : Nat := Id.run do
  let mut z := 0
  for i in [:n] do
    let s := vertex (7*i)
    let t := vertex (s.val+1+i%22)
    let paths := outputs (bsdfs (circulant (7+i%13)) s t (5+i%2))
    for path in paths do
      z := path.foldl (fun a v => (a*29 + v.val + 1) % 1000000007) z
    z := (z*97 + paths.length) % 1000000007
  return z
""")


_case("ring-window", "alok/LeanDataStructures", "containers", 1550000, 52842569,
      "Slide a 257-sample maximum window over a stream using a monotone circular deque.", """
import Ds.RingDeque

abbrev Window := Ds.RingDeque (Nat × Nat)

def trim (v : Nat) : Nat → Window → Window
  | 0, q => q
  | fuel+1, q =>
    if (q.back?.map Prod.snd).getD (v+1) > v then q else
    match q.popBack? with
    | none => q
    | some (_, rest) => trim v fuel rest

def bench (n : Nat) : Nat := Id.run do
  let mut q : Window := .empty
  let mut h := 0
  for i in [:n] do
    let v := (i * 173 + (i / 29)*257) % 4099
    if (q.front?.map Prod.fst).getD i + 257 ≤ i then
      if let some (_,rest) := q.popFront? then q := rest
    q := (trim v q.size q).pushBack (i,v)
    h := (h*31 + (q.front?.map Prod.snd).getD 0) % 1000000007
  return h
""", one="Ds/RingDeque")


_case("bitset", "alok/LeanDataStructures", "containers", 1200000, 809918383,
      "Compute overlap, exclusion and parity of packed event sets, then enumerate survivors.", """
import Ds.BitSet

def bench (n : Nat) : Nat := Id.run do
  let mut a := Ds.BitSet.empty
  let mut b := Ds.BitSet.empty
  let mut c := Ds.BitSet.empty
  let size := n*2+31
  for i in [:n] do
    let x := (i*613 + 9) % size
    a := a.insert x
    b := b.insert ((x*73+41) % size)
    if i%7 == 0 then c := c.insert ((x+111) % size)
  let only := (a.xor b).sdiff c
  let both := (a.inter b).count
  return only.foldl (fun h i => (37*h+i)%1000000007) both
""", one="Ds/BitSet")


_case("priority-paths", "leanprover-community/batteries", "graph", 12500, 15744476,
      "Dijkstra frontier with lazy decrease-key and distance probes across a sparse weighted graph.", """
import Batteries.Data.BinaryHeap.Basic

local instance : Ord (Nat × Nat) := lexOrd

def bench (n : Nat) : Nat := Id.run do
  if n == 0 then return 0
  let top := n*32+1
  let mut dist := (Array.replicate n top).set! 0 0
  let mut queue := (Batteries.BinaryHeap.empty : Batteries.BinaryHeap (Nat × Nat)).insert (top,0)
  -- Each successful improvement creates one new queue entry. All weights
  -- are positive, so at most three outgoing arcs per vertex can improve.
  for _ in [:3*n+1] do
    let (some (key,u),rest) := queue.extractMax | break
    queue := rest
    let du := top-key
    if dist[u]! == du then
      for (v,w) in [((u+1)%n,5+u%17), ((u*89+37)%n,1+u%3), ((u+109)%n,2+u%7)] do
        let alt := du+w
        if alt < dist[v]! then
          dist := dist.set! v alt
          queue := queue.insert (top-alt,v)
  return dist.foldl (fun z x => (z*31+x)%1000000007) 0
""", one="Batteries/Data/BinaryHeap/Basic")


_case("stats", "leanprover-community/batteries", "numerics", 5900000, 248099158303,
      "Stream sensor readings through Welford's running mean and sample standard deviation.", """
import Batteries.Data.RunningStats

def bench (n : Nat) : Nat := Id.run do
  let mut stats : Batteries.RunningStats := {}
  for i in [:n] do
    let sample := ((i * 48271 + 173) % 65521).toFloat / 128.0
    stats := stats.push sample
  let m := (stats.mean * 1000.0).toUInt32.toNat
  let s := (stats.sampleStandardDeviation * 1000.0).toUInt32.toNat
  return m*1000000+s
""", one="Batteries/Data/RunningStats")


_case("ray-shade", "misterclayt0n/lean-raytracer", "geometry", 220000, 401371951,
      "Cast camera rays through a sphere and sky scene and quantize the resulting colors.", """
import Raytracing.Color

def bench (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [:n] do
    let a := ((i * 197 + 11) % 1021).toFloat
    let b := ((i * 421 + 19) % 1019).toFloat
    let dir : Vec3 := ⟨(a-510.5)/512.0, (b-509.5)/512.0, -1⟩
    let (r,g,b) := (Color.ray_color ⟨Vec3.zero, dir⟩).toBytes
    s := (31*s + r.toNat*65536 + g.toNat*256 + b.toNat) % 1000000007
  return s
""", link_libs=["m"])


_case("mesh-normal", "kmill/lean4-raytracer", "geometry", 660000, 468097,
      "Measure dihedral variation between adjacent triangles of an integer height field.", """
import Render.Vec3

def point (x y : Nat) : Vec3 Int :=
  let z := (x*x + y*y*11 + x*y*13) % 241
  ⟨Int.ofNat x, Int.ofNat y, Int.ofNat z⟩

def bench (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [:n] do
    let x := i%509
    let y := i/509
    let a := point x y
    let b := point (x+1) y
    let c := point x (y+1)
    let d := point (x+1) (y+1)
    let u := (b-a).cross (c-a)
    let v := (c-d).cross (b-d)
    s := (s + (u.dot v).natAbs + (u-v).lengthSquared.natAbs) % 1000000007
  return s
""")


_case("rk4", "alok/TetraGray", "numerics", 11800, 95167632,
      "Integrate a harmonic oscillator using four Runge–Kutta stages on dense multivectors.", """
import TetraGray.ODE
open MultiVector

def bench (n : Nat) : Nat := Id.run do
  let mut p : Particle.Particle Float := ⟨MV4.e1, MV4.e2, 0, 0.01⟩
  let mut h := 0
  for i in [:n] do
    p := ODE.rk4 (fun q => (-1.0 : Float) * q.position) p
    if i%23 == 0 then
      let scaled := (p.position.x + 2.0) * 1000000.0
      h := (31*h + scaled.toUInt32.toNat) % 1000000007
  let y := (p.position.y + 2.0) * 1000000.0
  return (31*h + y.toUInt32.toNat) % 1000000007
""")
