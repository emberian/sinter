/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.FipModal
import Sinter.Foundry.ZeroAlloc

/-! Machine and human views of the same residual sites. Slab accounting
uses the borrowed program, before the reset pass rewrites matches. The
unconditional check and closure inventory use the actual managed program. -/
set_option autoImplicit false
namespace Sinter.Foundry.GlassBox
open Sinter.Perceus Sinter.Perceus.CallArity Sinter.Core Sinter.Core.FipModal

namespace Json
private def digit (n : Nat) := Char.ofNat (if n < 10 then 48+n else 87+n)
def quote (s : String) : String :=
  (s.foldl (fun a c =>
    if c == '"' || c == '\\' then (a.push '\\').push c
    else if c.toNat < 32 then ((a ++ "\\u00").push (digit (c.toNat/16))).push (digit (c.toNat%16))
    else a.push c) "\"").push '"'
def arr (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"
def obj (xs : List (String × String)) :=
  "{" ++ String.intercalate "," (xs.map fun (k,v) => quote k ++ ":" ++ v) ++ "}"
def nums (xs : List Nat) := arr (xs.map toString)
def opt {α : Type} [ToString α] (x : Option α) := (x.map toString).getD "null"
end Json
open Json

structure Path where
  arms : List (Option UInt16) := []
  joins : List Nat := []
  deriving Inhabited

def Path.arm (p : Path) (tag : Option UInt16) := {p with arms := tag :: p.arms}
def Path.join (p : Path) (j : Nat) := {p with joins := j :: p.joins}
def Path.labels (p : Path) := p.arms.reverse.map fun
  | some t => s!"tag {t}"
  | none => "default"
def Path.fields (p : Path) :=
  [("arms",arr (p.labels.map quote)),("branchPath",arr (p.arms.reverse.map opt)),("joins",nums p.joins.reverse)]

structure Site where
  path : Path
  dst : Option Nat
  kind : String
  fields : Option Nat := none
  detail : String := ""
  closure : Bool := false
  callee : Option Nat := none
  operand : Option Nat := none
  captures : List Nat := []
  constructorTag : Option UInt16 := none
  deriving Inhabited

def Site.cls (s : Site) := s.fields.bind slabClass

def Site.message (fn : String) (s : Site) : String :=
  let loc := String.join (s.path.labels.map (" on arm " ++ ·))
  let dst := (s.dst.map fun x => s!" v{x}").getD ""
  let slab := (s.cls.map fun i => s!" +1 class-{i.val} {slabBytes i}B").getD ""
  let fix := if s.closure then "specialize the function argument or inline the callee"
    else if s.kind == "reuseCtor" then "prove uniqueness or unbox the result to avoid shared fallback"
    else if s.kind == "ctorBox" then "add a matching reset/reuse source or unbox the result"
    else if s.kind.startsWith "array" || s.kind == "mkArray" then "pass a unique preallocated buffer"
    else "inline the call or supply a checked allocation summary"
  s!"Function {fn}:{dst} {s.kind}{s.detail}{slab}{loc}. Try to {fix}"

def Site.json (fn : String) (s : Site) :=
  obj ([("declaration",quote fn),("kind",quote s.kind),("dst",opt s.dst),
        ("fields",opt s.fields),("class",opt (s.cls.map Fin.val)),("bytes",opt (s.cls.map slabBytes)),
        ("constructorTag",opt s.constructorTag),("callee",opt s.callee),("operand",opt s.operand),
        ("captures",nums s.captures),("detail",quote s.detail),("suggestion",quote (s.message fn))] ++ s.path.fields)

private def describeAtom : AnfAtom → String
  | .var i => s!"v{i}"
  | .scalar n => s!"literal {n}"

private def describe (p : Path) (x : Nat) (r : AnfRhs) : List Site :=
  let site : Site := {path := p, dst := some x, kind := ""}
  match r with
  | .ctorBox t xs =>
    [{site with kind := "ctorBox", fields := some xs.length, constructorTag := some t, detail := s!" tag {t}"}]
  | .reuseCtor y t xs =>
    [{site with kind := "reuseCtor", fields := some xs.length,
                constructorTag := some t, operand := some y, detail := s!" tag {t} on shared reset v{y}"}]
  | .mkPap f a xs =>
    [{site with kind := "mkPap", fields := some (xs.length+1), closure := true,
                callee := some f, captures := fv xs, detail := s!" f{f} captures {xs.map describeAtom} of {a}"}]
  | .papData t _ _ xs =>
    [{site with kind := "papData", fields := some (xs.length+1),
                closure := true, captures := fv xs, detail := s!" label {t}"}]
  | .applyN fn xs =>
    [{site with kind := "applyN", closure := true,
                operand := (av fn).head?, detail := s!" on {describeAtom fn} with {xs.length} arguments"}]
  | .dispatch _ fn _ => [{site with kind := "dispatch", closure := true, detail := " on " ++ describeAtom fn}]
  | .directCall f _ => [{site with kind := "directCall", callee := some f, detail := s!" f{f}"}]
  | .runtimeCall op _ => [{site with kind := "runtimeCall", detail := " " ++ reprStr op}]
  | .mkArray .. => [{site with kind := "mkArray"}]
  | .arrayReserve .. => [{site with kind := "arrayReserve"}]
  | .arrayReplicate .. => [{site with kind := "arrayReplicate"}]
  | .arraySwapCow .. => [{site with kind := "arraySwapCow"}]
  | .arrayPushCow .. => [{site with kind := "arrayPushCow"}]
  | .arraySetCow .. => [{site with kind := "arraySetCow"}]
  | _ => []

mutual
def sites (p : Path) : AnfExp → List Site
  | .letVal x r b _ => describe p x r ++ sites p b
  | .tailCall i _ => [{path := p, dst := none, kind := "tailCall", callee := some i, detail := s!" f{i}"}]
  | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => sites p b
  | .ifScalar _ a b => sites (p.arm (some 1)) a ++ sites (p.arm (some 0)) b
  | .cases _ as d => altSites p as ++ (match d with | some e => sites (p.arm none) e | none => [])
  | .jp j _ a b => sites (p.join j) a ++ sites p b
  | _ => []
def altSites (p : Path) : List AnfAlt → List Site
  | [] => []
  | .mk t _ _ e :: as => sites (p.arm (some t)) e ++ altSites p as
end

/-- Count all prefixes, continuing after a deficit. Use unbounded lanes
so 256 allocations cannot wrap to zero. Unknown costs are flagged. -/
structure Balance where
  deficit : Array Nat := Array.replicate 9 0
  surplus : Array Nat := Array.replicate 9 0
  known : Bool := true
  firstMiss : Option Site := none
  path : Path := {}

def Balance.event (b : Balance) : Cost → Balance
  | .release .uniq i _ => {b with surplus := b.surplus.modify i.val (·+1)}
  | .spend i _ _ =>
    if b.surplus[i.val]! > 0 then {b with surplus := b.surplus.modify i.val (·-1)}
    else {b with deficit := b.deficit.modify i.val (·+1)}
  | .reject _ => {b with known := false}
  | _ => b

def Balance.arm (b : Balance) (s : Option UInt16) := {b with path := b.path.arm s}

mutual
def balances (us : Vars) (b : Balance) : AnfExp → List Balance
  | .ret _ | .jmp .. => [b]
  | .tailCall .. => [{b with known := false}]
  | .letVal x r e _ =>
    let cost := match r with
      | .mkPap _ _ xs => allocate (xs.length+1) none .done
      | _ => step us none x r .done
    let next := b.event cost
    let out := match cost with
      | .spend i .. =>
        if b.firstMiss.isNone && b.surplus[i.val]! == 0 then
          {next with firstMiss := (describe b.path x r).head?}
        else next
      | _ => next
    balances (minus us (x :: reads r)) out e
  | .ifScalar c l r =>
    let u := minus us (av c)
    balances u (b.arm (some 1)) l ++ balances u (b.arm (some 0)) r
  | .cases x as d =>
    altBalances us x b as ++ (match d with
      | none => if as.isEmpty then [b] else []
      | some e => balances (us.erase x) (b.arm none) e)
  | .jp j _ a e =>
    balances (us.filter fun x => !expMentionsVar x a) b e ++ balances [] {path := b.path.join j} a
  | .reset tok x n ys e =>
    let cost := credit (us.contains x && !expMentionsVar x e && n == ys.length) n .done
    balances (minus us (tok::x::ys)) (b.event cost) e
  | .dup x e | .drop x e | .dropReuse x e => balances (us.erase x) b e
def altBalances (us : Vars) (x : Nat) (b : Balance) : List AnfAlt → List Balance
  | [] => []
  | .mk t sc ps e :: as =>
    let cost := credit (!sc && us.contains x && !expMentionsVar x e) ps.length .done
    balances (minus us (x::ps)) ((b.arm (some t)).event cost) e ++ altBalances us x b as
end

def creditJson (bs : List Balance) :=
  let classes := List.finRange 9
  let maxNeed := classes.map fun i => bs.foldl (fun n b => max n b.deficit[i.val]!) 0
  let guaranteed := classes.map fun i => ((bs.map fun b => b.surplus[i.val]!).min?).getD 0
  obj [("slabBytes",nums (classes.map slabBytes)),("deficits",nums maxNeed),("surpluses",nums guaranteed),
    ("complete",toString (bs.all (·.known))),("paths",arr (bs.map fun b =>
      obj (b.path.fields ++ [("deficits",nums b.deficit.toList),("surpluses",nums b.surplus.toList),
                            ("complete",toString b.known)])))]

inductive Contract where
  | zero_alloc | fip | no_pap
  deriving BEq, Repr

def Contract.label : Contract → String
  | .zero_alloc => "zero_alloc"
  | .fip => "fip"
  | .no_pap => "no_pap"

def Contract.parse : String → Option Contract
  | "zero_alloc" => some .zero_alloc
  | "fip" => some .fip
  | "no_pap" => some .no_pap
  | _ => none

def grade (pureFn managed : AnfFunDecl) : String :=
  if freeExp managed.body then "zero_alloc"
  else if (analyzeFip pureFn).isFip then "fip" else "allocating"

/-- FIP is conditional on the unique supply of owned inputs. An
accepted check bounds every prefix, including a prefix inside a loop. -/
def verifyFip (d : AnfFunDecl) : Except FipBlame Unit :=
  match (analyzeFip d).blame with
  | some why => .error why
  | none => .ok ()

theorem checkFipContract_sound {fn : AnfFunDecl} (ok : verifyFip fn = .ok ())
    {i : SlabClass} {released allocated : Nat}
    (path : Prefix i (costs (owned fn) none fn.body) released allocated) :
    allocated ≤ released := by
  apply analyzeFip_zero_net fn _ path
  unfold verifyFip at ok
  split at ok <;> try contradiction
  simp [FipCertificate.isFip, *]

def check (c : Contract) (pureFn managed : AnfFunDecl) : Except String Unit := do
  let reason := fun (s : Option Site) =>
    (s.map fun a => a.message managed.name).getD ("Function " ++ managed.name)
  match c with
  | .zero_alloc =>
    if let .error _ := verifyZeroAlloc managed then throw (reason (sites {} managed.body).head?)
  | .no_pap =>
    if let some s := (sites {} managed.body).find? (·.closure) then throw (reason (some s))
  | .fip =>
    if let .error why := verifyFip pureFn then
      let ss := sites {} pureFn.body
      let hit := match why with
        | .creditDeficit .. => (balances (owned pureFn) {} pureFn.body).findSome? (·.firstMiss)
        | .unknownCost x => ss.find? (·.dst == some x)
        | .oversized n => ss.find? (·.fields == some n)
        | .closureCapture x => ss.find? (fun s => s.closure && s.captures.contains x)
        | .overflow _ => none
      throw (reason hit ++ " (" ++ reprStr why ++ ")")

def enforce (requests : List (String × Contract)) (pureFns managed : List AnfFunDecl) :
    Except String Unit := do
  if requests.isEmpty then return
  let ds := pureFns.zip managed
  for (name,c) in requests do
    let matchesName := ds.filter (fun (d,_) => d.name == name)
    if matchesName.isEmpty then throw s!"{c.label} contract: no compiled declaration {name}"
    for (d,r) in matchesName do
      if let .error why := check c d r then throw s!"{c.label} contract failed: {why}"

end Sinter.Foundry.GlassBox
