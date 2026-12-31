/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.GraphIdentity
import Sinter.Assurance.Arm64Infer

/-! Recognize source telescopes and production output at installation.
The checks operate on decoded data, including ordinary Lean module files.
No preselected declaration names or source expressions enter the proof. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Project
open Frontend Perceus Ir Cert Erasure
open CicErasureSim (Mask Term)

private def selects (i : Nat) : Mask → Term → Bool
  | [], .var j => i == j
  | z::zs, .lam t b => z == t && selects i zs b
  | _, _ => false

private theorem selects_sound {i ms t} (ok : selects i ms t = true) :
    t = List.foldr Term.lam (.var i) ms := by
  induction ms generalizing t with
  | nil =>
    cases t <;> simp [selects] at ok
    rw [ok]; rfl
  | cons z zs ih =>
    cases t <;> simp [selects] at ok
    rw [ok.1,ih ok.2]; rfl

private def same (ms : Mask) (i : Nat) : CicErasureSim.Source → Bool
  | ⟨.delta b,ns⟩ => ms == ns && selects i ms b
  | _ => false

private theorem same_sound {ms i f} (ok : same ms i f = true) :
    f = ⟨.delta (ms.foldr Term.lam (.var i)),ms⟩ := by
  obtain ⟨t,ns⟩ := f
  cases t <;> simp [same] at ok
  rw [← ok.1,selects_sound ok.2]

/-- Inspect both semantics independently. Only monomorphic declarations
are admitted, so every nonempty level substitution must be rejected. -/
def recognizes (env : KEnv) (entry : KName) (l r : Mask) : Bool :=
  let ms := l ++ false :: r
  (match CicErasureSim.lookup env entry with
   | .delta [] .. => true
   | _ => false) &&
  ((CicErasureSim.decode env (.const entry [])).toOption.any (same ms r.length)) &&
  match env.findDecl? entry with
  | some (.defn _ _ _ body none) =>
    invokeMask env [] body == ms &&
      match peel ms.length body with
      | some (.bvar i) => r.length == i
      | _ => false
  | _ => false

theorem recognizes_sound {env entry l r} (ok : recognizes env entry l r = true) :
    ProjectionBody env entry l r := by
  unfold recognizes at ok
  dsimp only at ok
  obtain ⟨⟨kind,core⟩,math⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  constructor
  · intro us f dec
    cases us with
    | nil =>
      rw [dec] at core
      exact same_sound core
    | cons =>
      change CicErasureSim.resolveAt env (CicErasureSim.lookup env) (env.decls.length+2) entry _ = _ at dec
      rw [CicErasureSim.resolveAt] at dec
      dsimp only at dec
      split at kind
      · rename_i _ _ h
        rw [h] at dec
        contradiction
      · contradiction
  · intro ps ty body decl
    rw [decl] at math
    simp only [Bool.and_eq_true,beq_iff_eq] at math
    refine ⟨math.1,?_⟩
    have h := math.2
    split at h
    · rename_i i eq
      rw [eq,beq_iff_eq.mp h]
    · contradiction

def Decoded (env : KEnv) (entry : KName) (l r : Mask) :=
  CicErasureSim.decode env (.const entry []) =
    .ok ⟨.delta ((l ++ false :: r).foldr Term.lam (.var r.length)),l ++ false :: r⟩

theorem decoded {env entry l r} (ok : recognizes env entry l r = true) :
    Decoded env entry l r := by
  have good := recognizes_sound ok
  have hit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  unfold Decoded
  cases h : CicErasureSim.decode env (.const entry []) with
  | error => rw [h] at hit; contradiction
  | ok f => exact congrArg Except.ok (good.kernel _ f h)

def inspect (env : KEnv) (entry : KName) :
    Option {ms : Mask × Mask // ProjectionBody env entry ms.1 ms.2 ∧
      ms.1.count false = 0 ∧ ms.2.count false = 0 ∧ Decoded env entry ms.1 ms.2} := do
  let some (.defn _ _ _ body none) := env.findDecl? entry | none
  let mask := invokeMask env [] body
  let l := mask.takeWhile id
  let r := mask.drop (l.length+1)
  if h : recognizes env entry l r = true ∧ l.count false = 0 ∧ r.count false = 0 then
    return ⟨(l,r),recognizes_sound h.1,h.2.1,h.2.2,decoded h.1⟩
  else none

def extract : (p : AnfModule) → Option {d : Metadata // p = program d}
  | ⟨[⟨name,[(0,.owned)],.ret (.var 0),fresh,sig,origin⟩],0⟩ =>
    let d := Metadata.mk name fresh origin
    if h : sig = (program d).funcs.head!.signature then
      some ⟨d,by subst sig; rfl⟩
    else none
  | _ => none

/-- The validators replay the proposed graphs against the actual bytes. -/
def inferImages (m : SinterModule) :
    Option {b // Built m b Identity.format ∧
      (∃ g, graphs m b g = true) ∧ Identity.fits b} := do
  let ⟨b,built⟩ ← buildNumericImages m
  if h : Native.RegGraph.validate m b.xCode b.xWitness = true ∧
      Native.ArmLoader.validate m b.aCode b.aWitness = true ∧
      b.elf.size ≤ 2^30 ∧ b.xCode.size ≤ 2^30 ∧ b.mach.size ≤ 2^30 ∧ b.aCode.size ≤ 2^30 then
    return ⟨b,built,by
      obtain ⟨g,arm⟩ := Native.ArmLoader.validate_graph h.2.1
      rw [← built.aEntry] at arm
      exact ⟨g,Bool.and_eq_true_iff.mpr ⟨h.1,arm⟩⟩,h.2.2⟩
  else none

structure Package (src : Source) (entry : KName) where
  env : KEnv
  metaData : Metadata
  files : Images
  read : src.read entry = some env
  decoded : ∃ l r, l.count false = 0 ∧ r.count false = 0 ∧ Decoded env entry l r
  cone : ConePure env entry
  compiled : src.compile entry = some (program metaData,rc metaData)
  proof : Realized env entry (program metaData) (rc metaData)
  built : Built (optimized (rc metaData)) files Identity.format
  checked : ∃ g, graphs (optimized (rc metaData)) files g = true
  room : Identity.fits files

/-- Decode once and recover RC equality from the compiler. -/
def install (src : Source) (entry : KName) : Option (Package src entry) := do
  match read : src.read entry with
  | none => none
  | some env =>
    if cone : checkCone env entry then
      let ⟨ms,projection,left,right,dec⟩ ← inspect env entry
      match h : compileKernelToAnf env entry with
      | .error _ => none
      | .ok (p,worker) =>
        let ⟨d,eq⟩ ← extract p
        have pair : (p,worker) = (program d,rc d) := by
          have e := (parameters h).1
          rw [e,eq]; rfl
        let ⟨b,built,checked,room⟩ ← inferImages (optimized worker)
        return ⟨env,d,b,read,⟨ms.1,ms.2,left,right,dec⟩,checkCone_sound cone,by
          rw [Source.compile,read]
          change (compileKernelToAnf env entry).toOption = _
          rw [h,pair]; rfl,
          realized projection left right (h.trans (congrArg Except.ok pair)),
          by rw [← show worker = rc d from congrArg Prod.snd pair]; exact built,
          by rw [← show worker = rc d from congrArg Prod.snd pair]; exact checked,room⟩
    else none

theorem Package.replay {src entry} (pkg : Package src entry) (calls : List Call)
    (valid : ∀ c ∈ calls, c.valid pkg.env entry (program pkg.metaData))
    (placed : ∀ c ∈ calls, c.ready pkg.files) :
    Installation (optimized (rc pkg.metaData)) pkg.files Identity.format ∧
    ∃ runs, Replay (fun c z => Delivered (program pkg.metaData) (rc pkg.metaData) pkg.files c z ∧
      SameRoot c z) calls runs := by
  obtain ⟨g,ok⟩ := pkg.checked
  refine ⟨(pkg.built.scalarExecution (Bool.and_eq_true_iff.mp ok).1).1,replay_map ?_⟩
  intro c hc
  obtain ⟨z,run,same⟩ := execute pkg.proof (valid c hc)
  obtain ⟨_,_,im,_⟩ := (valid c hc).2.2.packed
  exact ⟨z,run.graphs_deliver pkg.built ok im.valid.spatial (placed c hc),same⟩


open CicErasureSim (reduce applyArgs CicVal evalCicApp evalCic)

private theorem feed (ms : Mask) (x : CicVal) (i : Nat) (ρ : List CicVal) (k : Nat) :
    (reduce (k+1) ρ (ms.foldr Term.lam (.var i))).bind
      (fun f => applyArgs 2 f (List.replicate ms.length x)) =
    ((ms.map (fun z => if z then CicVal.erasedTypeOrProp else x)).reverse ++ ρ)[i]? := by
  induction ms generalizing ρ k with
  | nil => simp [reduce,applyArgs]
  | cons z ms ih =>
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih _ 1

private theorem erased (ms : Mask) (h : ms.count false = 0) (x : CicVal) :
    runtimeArgs ms (List.replicate ms.length x) = [] := by
  induction ms with
  | nil => rfl
  | cons z ms ih =>
    cases z
    · simp at h
    · exact ih (by simpa [List.count_cons] using h)

theorem Package.event {src entry} (pkg : Package src entry) (x : CicVal) :
    CicSemantics pkg.env entry ⟨[.core x],.core x⟩ := by
  obtain ⟨l,r,hl,hr,dec⟩ := pkg.decoded
  let ms := l ++ false :: r
  let xs := List.replicate ms.length x
  have live : runtimeArgs ms xs = [.core x] := by
    have go (u : Mask) (hu : u.count false = 0) :
        runtimeArgs (u ++ false :: r) (List.replicate (u ++ false :: r).length x) =
          [.core x] := by
      induction u with
      | nil => exact congrArg (List.cons (.core x)) (erased r hr x)
      | cons z u ih =>
        cases z
        · simp at hu
        · exact ih (by simpa [List.count_cons] using hu)
    exact go _ hl
  rw [← live]
  refine .kernel (fuel := 2) (xs := xs) dec (List.length_replicate.symm) ?_
  unfold evalCicApp evalCic
  rw [dec]
  change (reduce (0+1) [] (ms.foldr Term.lam (.var r.length))).bind
    (fun f => applyArgs 2 f (List.replicate ms.length x)) = _
  rw [feed,List.append_nil]
  rw [List.getElem?_reverse (by simp [ms]; omega)]
  simp only [ms,List.length_map,List.length_append,List.length_cons]
  rw [show l.length + (r.length+1) - 1 - r.length = l.length by omega]
  simp

/-- Discharge both caller premises on the formatted example heap for
any sequence of small naturals, without choosing the erased positions. -/
theorem Package.trace {src entry} (pkg : Package src entry) (ns : List (Fin (2^62))) :
    Installation (optimized (rc pkg.metaData)) pkg.files Identity.format ∧
    ∃ runs, Replay (fun c z => Delivered (program pkg.metaData) (rc pkg.metaData) pkg.files c z ∧
      SameRoot c z) (ns.map Identity.call) runs := by
  apply pkg.replay
  · intro c hc
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨pkg.event (.nat n.val),.cons (.core (.nat n.val)) .nil,(Identity.valid n).2.2⟩
  · intro c hc
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hc
    exact Identity.ready pkg.room n

end Sinter.Assurance.Project
