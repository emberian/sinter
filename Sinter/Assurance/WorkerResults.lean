/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-! Ownership protocol for the lowered multiple-result convention.
A worker creates a snapshot with `returnFields` or returns an immediate
tag. Discriminant reads borrow the snapshot. Each payload read transfers
one owner and the last read frees the logical cell. -/
set_option autoImplicit false
namespace Sinter.Assurance.WorkerResults
open Sinter.Perceus

def shapeAt (p : AnfModule) (i : Nat) : Option ResultShape :=
  p.funcs[i]?.bind (·.signature.returns)

def validShape (s : ResultShape) : Bool :=
  !s.arms.isEmpty && decide (s.arms.map ResultArm.tag).Nodup &&
    (s.tagged || (s.arms.length == 1 && s.arms.head!.size > 0))

/-- Follow the exact transfer order emitted by CprUnbox.unpack. Once
the last field is claimed, the old snapshot name must be dead. -/
def lanes (x : AnfVar) : Nat → List SlotRep → AnfExp → Bool
  | _, [], b => !expMentionsVar x b
  | i, rep::rs, .letVal _ (.readResult y (some j) raw) b _ =>
    x == y && i == j && raw == rep.wide && lanes x (i+1) rs b
  | _, _, _ => false

-- Distributing a sum over a product can leave the same payload layout
-- on every arm. The consumer may read those common lanes before branching.
def tagged (x tag : AnfVar) (s : ResultShape) (b : AnfExp) : Bool :=
  s.arms.all fun a =>
    lanes x 0 a.fields b ||
    match b with
    | .cases y as fb =>
      y == tag && match findMatchingPureAlt (.scalar a.tag.toUInt64) as with
        | some (_,_,body) => lanes x 0 a.fields body
        | none => fb.any (lanes x 0 a.fields)
    | _ => false

/-- Cross independent lets and joins on the way to a result consumer.
A conditional preceding the first read must consume on both paths.
The join step cannot capture the snapshot and replay a transfer. -/
def consumes (x : AnfVar) (s : ResultShape) : AnfExp → Bool
  | e@(.letVal y r b _) =>
    if !rhsTouchesVar x r then consumes x s b
    else if !s.tagged then lanes x 0 s.arms.head!.fields e
    else match r with
      | .readResult _ none false => tagged x y s b
      | _ => false
  | .jp _ _ step b => !expMentionsVar x step && consumes x s b
  | .ifScalar c l r => !atomTouchesVar x c && consumes x s l && consumes x s r
  | _ => false

/-- A tail forwarding edge may return a subset of its caller's arms.
A product-to-sum conversion must be explicit in the lowered program. -/
def forwards (src dst : ResultShape) : Bool :=
  src.tagged == dst.tagged && src.arms.all fun a => dst.arms.contains a

mutual
def body (p : AnfModule) (dst : Option ResultShape) : AnfExp → Bool
  | .letVal x (.returnFields t xs) (.ret (.var y)) _ =>
    dst.all fun s => x == y && !xs.isEmpty && s.arms.any fun a => a.tag == t && a.size == xs.length
  | .letVal x (.directCall i _) b _ =>
    (shapeAt p i).all (fun s => consumes x s b) && body p dst b
  | .letVal _ _ b _ => body p dst b
  | .ret (.scalar n) => dst.all fun s => s.tagged && s.arms.any fun a =>
      a.tag.toUInt64 == n && a.fields.isEmpty
  | .ret (.var _) => dst.isNone
  | .tailCall i _ => dst.all fun s => (shapeAt p i).any fun src => forwards src s
  | .jmp .. => true
  | .jp _ _ l r | .ifScalar _ l r => body p dst l && body p dst r
  | .cases _ as fb => arms p dst as && fb.all (body p dst)
  | _ => false
def arms (p : AnfModule) (dst : Option ResultShape) : List AnfAlt → Bool
  | [] => true
  | .mk _ _ _ b :: bs => body p dst b && arms p dst bs
end

def check (p : AnfModule) (d : AnfFunDecl) : Bool :=
  !(p.funcs.any (·.signature.returns.isSome)) ||
    (d.signature.returns.all validShape && body p d.signature.returns d.body)

end Sinter.Assurance.WorkerResults
