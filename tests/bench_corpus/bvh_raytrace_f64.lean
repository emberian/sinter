-- SPDX-License-Identifier: AGPL-3.0-only
structure Vec where
  x : Float
  y : Float
  z : Float
  deriving Inhabited

instance : Add Vec := ⟨fun a b => ⟨a.x+b.x, a.y+b.y, a.z+b.z⟩⟩
instance : Sub Vec := ⟨fun a b => ⟨a.x-b.x, a.y-b.y, a.z-b.z⟩⟩

namespace Vec

def scale (a : Vec) (s : Float) : Vec := ⟨a.x*s, a.y*s, a.z*s⟩
def dot (a b : Vec) := a.x*b.x + a.y*b.y + a.z*b.z
def unit (a : Vec) := a.scale (1 / Float.sqrt (a.dot a))
def axis (a : Vec) (i : Nat) := if i == 0 then a.x else if i == 1 then a.y else a.z

end Vec

structure Sphere where
  center : Vec
  radius : Float
  albedo : Float
  deriving Inhabited

structure Ray where
  origin : Vec
  dir : Vec

structure Hit where
  t : Float
  point : Vec
  normal : Vec
  albedo : Float
  deriving Inhabited

def intersect (r : Ray) (s : Sphere) (limit : Float) : Option Hit := do
  let oc := r.origin - s.center
  let b := oc.dot r.dir
  let disc := b*b - (oc.dot oc - s.radius*s.radius)
  guard (disc ≥ 0)
  let d := Float.sqrt disc
  let t := if -b-d > 0.0001 then -b-d else -b+d
  guard (t > 0.0001 && t < limit)
  let p := r.origin + r.dir.scale t
  return ⟨t,p,(p-s.center).scale (1/s.radius),s.albedo⟩

structure Box where
  lo : Vec
  hi : Vec
  deriving Inhabited

def bound (xs : Array Sphere) : Box := Id.run do
  let mut l : Vec := ⟨1e9,1e9,1e9⟩
  let mut h := l.scale (-1)
  for s in xs do
    let p := s.center
    let r := s.radius
    l := ⟨min l.x (p.x-r), min l.y (p.y-r), min l.z (p.z-r)⟩
    h := ⟨max h.x (p.x+r), max h.y (p.y+r), max h.z (p.z+r)⟩
  return ⟨l,h⟩

def crosses (r : Ray) (box : Box) (limit : Float) : Bool := Id.run do
  let mut near := 0.0
  let mut far := limit
  for axis in [:3] do
    let d := r.dir.axis axis
    let l := box.lo.axis axis - r.origin.axis axis
    let h := box.hi.axis axis - r.origin.axis axis
    if d == 0 then
      if l > 0 || h < 0 then return false
    else
      near := max near (min (l/d) (h/d))
      far := min far (max (l/d) (h/d))
      if far < near then return false
  return true

inductive BVH where
  | leaf (bounds : Box) (objects : Array Sphere)
  | split (bounds : Box) (axis : Nat) (low high : BVH)
  deriving Inhabited

partial def build (xs : Array Sphere) : BVH :=
  let box := bound xs
  if xs.size ≤ 4 then .leaf box xs else
  let d := box.hi - box.lo
  let axis := if d.x ≥ max d.y d.z then 0 else if d.y ≥ d.z then 1 else 2
  let sorted := xs.qsort fun a b => a.center.axis axis < b.center.axis axis
  let mid := xs.size/2
  .split box axis (build (sorted.extract 0 mid)) (build (sorted.extract mid xs.size))

partial def traceRay (tree : BVH) (ray : Ray) (limit : Float) : Option Hit := Id.run do
  match tree with
  | .leaf box objects =>
    if !crosses ray box limit then return none
    let mut best := none
    let mut dist := limit
    for obj in objects do
      if let some hit := intersect ray obj dist then
        best := some hit
        dist := hit.t
    return best
  | .split box axis l r =>
    if !crosses ray box limit then return none
    let (first,second) := if ray.dir.axis axis ≥ 0 then (l,r) else (r,l)
    let a := traceRay first ray limit
    let b := traceRay second ray (a.map (·.t) |>.getD limit)
    return b <|> a

def shade (tree : BVH) (ray : Ray) (depth seed : Nat) : Float :=
  match depth with
  | 0 => 0
  | d+1 => Id.run do
    let some hit := traceRay tree ray 1e6 | return 0.2 + 0.1*ray.dir.y
    let p := hit.point + hit.normal.scale 0.0005
    let light := (Vec.mk 3 6 0) - p
    let dist := Float.sqrt (light.dot light)
    let shadow : Ray := ⟨p,light.unit⟩
    let direct := if (traceRay tree shadow dist).isSome then 0.0
                  else max 0.0 (hit.normal.dot shadow.dir)
    -- A reproducible cosine-weighted bounce from a point on the unit sphere.
    let z := Float.ofNat ((seed*7919+11)%2048) / 1024 - 1
    let phi := Float.ofNat (seed%997) * 6.283185307179586 / 997
    let radius := Float.sqrt (1-z*z)
    let offset : Vec := ⟨radius * Float.cos phi, radius * Float.sin phi, z⟩
    let bounce : Ray := ⟨p,(hit.normal+offset).unit⟩
    return hit.albedo*(direct + 0.55*shade tree bounce d (seed*73+17))

def scene (seed : Nat) : Array Sphere := Id.run do
  let mut xs : Array Sphere := #[⟨⟨0,-1001,5⟩,1000,0.55⟩]
  for i in [:120] do
    let x := Float.ofNat (i%12) - 5.5
    let z := Float.ofNat (i/12) + 2.0
    let r := 0.18 + Float.ofNat ((seed+i*31)%29)/100
    xs := xs.push ⟨⟨x,r-1,z⟩,r,0.25 + Float.ofNat (i%11)/20⟩
  return xs

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let tree := build (scene n)
  let mut h : UInt64 := 17
  for j in [:n] do
    for i in [:n] do
      let x := (Float.ofNat i + 0.5)/Float.ofNat n - 0.5
      let y := (Float.ofNat j + 0.5)/Float.ofNat n - 0.82
      let ray : Ray := ⟨⟨0,1,-2⟩,(Vec.mk x y 1).unit⟩
      let radiance := shade tree ray 3 (j*n+i)
      h := h*65599 + (radiance*65535).toUInt64
  return h
