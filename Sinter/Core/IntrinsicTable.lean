-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ArenaAnf
import Sinter.Refine.InternTable

/-! A rule is specialized at registration time. Templates use the local
calling convention of a worker, with retained arguments in slots 0,1,...
and lexical join IDs. All obligations concern the emitted code. -/
set_option autoImplicit false
namespace Sinter.Core
open Perceus Frontend

namespace Intrinsic

inductive Exit where
  | done (v : PureVal)
  | jump (j : Nat) (vs : List PureVal)
  deriving Inhabited

/-- The pure evaluator has no clause for byte-get. Interpret just this
borrowed read on the logical array of bytes. Code generation still sees
the packed primitive. All other operations use the ordinary RHS semantics. -/
def rhs (ρ : PureEnv) : AnfRhs → Option PureVal
  | .runtimeCall (.bytes .get) [.var x,i] => evalPureRhs 1 [] ρ (.arrayGet x i)
  | r => evalPureRhs 1 [] ρ r

def block (ρ : PureEnv) : AnfExp → Option Exit
  | .ret a => (evalPureAtom ρ a).map Exit.done
  | .jmp j as => (evalPureAtoms ρ as).map (Exit.jump j)
  | .letVal x r b _ => (rhs ρ r).bind fun v => block (ρ.bind x v) b
  | .ifScalar c t f => match evalPureAtom ρ c with
    | some (.scalar n) => if n != 0 then block ρ t else block ρ f
    | _ => none
  | _ => none

/-- Big-step semantics of a tail-recursive register loop. A jump binds
all values at once, in the declaration environment. -/
inductive Drive (ρ : PureEnv) (j : Nat) (ps : List Nat) (b : AnfExp) :
    Option Exit → PureVal → Prop
  | done (v) : Drive ρ j ps b (some (.done v)) v
  | next {vs : List PureVal} {v} (arity : ps.length = vs.length)
      (tail : Drive ρ j ps b (block (ρ.bindMany ps vs) b) v) :
      Drive ρ j ps b (some (.jump j vs)) v

inductive Runs : PureEnv → AnfExp → PureVal → Prop
  | blockDone {ρ e v} (h : block ρ e = some (.done v)) : Runs ρ e v
  | bind {ρ : PureEnv} {x r e v w rep} (h : rhs ρ r = some w) (tail : Runs (ρ.bind x w) e v) :
      Runs ρ (.letVal x r e rep) v
  | loop {ρ j ps b e v} (h : Drive ρ j ps b (block ρ e) v) : Runs ρ (.jp j ps b e) v

abbrev Spec := PureEnv → PureVal → Prop
def Sound (code : AnfExp) (spec : Spec) := ∀ ρ v, spec ρ v → Runs ρ code v

end Intrinsic

structure IntrinsicRule where
  arity : UInt8
  eraseMask : UInt64
  result : SlotRep
  template : AnfExp
  spec : Intrinsic.Spec
  sound : Intrinsic.Sound template spec

def IntrinsicRule.emit (r : IntrinsicRule) : AnfArenaM NodeId := packExp r.template

theorem IntrinsicRule.emit_sound (r : IntrinsicRule) {a b : AnfArena} {i : NodeId}
    (h : r.emit.run a = some (i,b)) :
    ∃ e, DenotesExp b i e ∧ ∀ ρ v, r.spec ρ v → Intrinsic.Runs ρ e v :=
  ⟨r.template,pack_denotes h,r.sound⟩

namespace Intrinsic

/-- The standalone worker and the eraser use the same operation. The
    function and its proof are parameters, so emitting a RHS needs only
    the opcode and the two arguments. -/
structure Word (f : UInt64 → UInt64 → UInt64) where
  op : AnfPrimOp
  eq : ∀ x y, evalAnfPrim op x y = f x y

def add64 : Word (· + ·) := ⟨.add, fun _ _ => rfl⟩
def xor64 : Word (· ^^^ ·) := ⟨.bitXor, fun _ _ => rfl⟩

@[inline] def Word.rhs {f} (w : Word f) (a b : AnfAtom) : AnfRhs := .prim w.op a b

def Word.rule {f} (w : Word f) (arity : UInt8) (mask : UInt64) : IntrinsicRule where
  arity := arity
  eraseMask := mask
  result := .rawWord 64
  template := .letVal 2 (w.rhs (.var 0) (.var 1)) (.ret (.var 2)) (.rawWord 64)
  spec ρ v := ∃ x y, ρ = [(0,.scalar x),(1,.scalar y)] ∧ v = .scalar (f x y)
  sound := by
    rintro _ _ ⟨x,y,rfl,rfl⟩
    rw [← w.eq]
    exact .blockDone rfl

def byteSize : IntrinsicRule where
  arity := 1
  eraseMask := 0
  result := .tagged63
  template := .letVal 1 (.arrayLen 0) (.ret (.var 1)) .tagged63
  spec ρ v := ∃ xs, ρ = [(0,.array xs)] ∧ v = .scalar xs.length.toUInt64
  sound := by rintro _ _ ⟨xs,rfl,rfl⟩; exact .blockDone rfl

def byteGet : IntrinsicRule where
  arity := 3
  eraseMask := 4
  result := .rawWord 8
  template := .letVal 2 (.runtimeCall (.bytes .get) [.var 0,.var 1]) (.ret (.var 2)) (.rawWord 8)
  spec ρ v := ∃ xs, ∃ i : UInt64, ρ = [(0,.array xs),(1,.scalar i)] ∧ xs[i.toNat]? = some v
  sound := by
    rintro _ v ⟨xs,i,rfl,h⟩
    apply Runs.blockDone
    change ((xs[i.toNat]? <|> (none : Option PureVal)).bind fun w => some (Exit.done w)) = _
    rw [h]; rfl

def optionVal : Option PureVal → PureVal
  | none => .scalar 0
  | some v => .ctor 1 [v]

def getD : IntrinsicRule where
  arity := 3
  eraseMask := 1
  result := .scannedPtr 0
  template := .letVal 2 (.readResult 0 none false)
    (.ifScalar (.var 2) (.letVal 3 (.projField 0 0) (.ret (.var 3))) (.ret (.var 1))) .tagged63
  spec ρ v := ∃ o d, ρ = [(0,optionVal o),(1,d)] ∧ v = o.getD d
  sound := by rintro _ _ ⟨o,d,rfl,rfl⟩; cases o <;> exact .blockDone rfl

def isSome : IntrinsicRule where
  arity := 2
  eraseMask := 1
  result := .tagged63
  template := .letVal 1 (.readResult 0 none false) (.ret (.var 1)) .tagged63
  spec ρ v := ∃ o, ρ = [(0,optionVal o)] ∧ v = .scalar (if o.isSome then 1 else 0)
  sound := by rintro _ _ ⟨o,rfl,rfl⟩; cases o <;> exact .blockDone rfl

namespace Utf8

/-- The callback is specialized to a binary word operation with an
optional early exit on a codepoint. Both step constructors disappear. -/
structure Callback where
  update : AnfPrimOp
  stop : Option UInt64 := none
  deriving Inhabited

structure State where
  acc : UInt64
  partialCode : UInt64 := 0
  need : UInt64 := 0
  deriving Inhabited, Repr

inductive Action where
  | yield (s : State)
  | done (value : UInt64)
  deriving Inhabited

def consume (f : Callback) (acc cp : UInt64) : Action :=
  let v := evalAnfPrim f.update acc cp
  if f.stop = some cp then .done v else .yield ⟨v,0,0⟩

/-- UTF-8 transition specification on valid String bytes. -/
def feed (f : Callback) (s : State) (b : UInt64) : Action :=
  if s.need != 0 then
    let cp := (s.partialCode <<< 6) ||| (b &&& 63)
    let left := s.need - 1
    if left != 0 then .yield ⟨s.acc,cp,left⟩ else consume f s.acc cp
  else if b < 128 then consume f s.acc b
  else if b < 224 then .yield ⟨s.acc,b &&& 31,1⟩
  else if b < 240 then .yield ⟨s.acc,b &&& 15,2⟩
  else .yield ⟨s.acc,b &&& 7,3⟩

def fold (f : Callback) : Action → List UInt8 → UInt64
  | .done v, _ => v
  | .yield s, [] => s.acc
  | .yield s, b::bs => fold f (feed f s b.toUInt64) bs

def prim (x : Nat) (op : AnfPrimOp) (a b : AnfAtom) (k : AnfExp) :=
  AnfExp.letVal x (.prim op a b) k (.rawWord 64)

/-- Slots 0 and 1 are the string and seed. The four loop registers
are offset, accumulator, unfinished codepoint and remaining byte count. -/
def back (acc cp left : AnfAtom) := AnfExp.jmp 0 [.var 9,acc,cp,left]

def finish (f : Callback) (cp : AnfAtom) : AnfExp :=
  let go := back (.var 16) (.scalar 0) (.scalar 0)
  prim 16 f.update (.var 4) cp (match f.stop with
    | none => go
    | some c => prim 17 .eq cp (.scalar c) (.ifScalar (.var 17) (.ret (.var 16)) go))

def lead (mask left : UInt64) : AnfExp :=
  prim 10 .bitAnd (.var 8) (.scalar mask) (back (.var 4) (.var 10) (.scalar left))

def test (dst : Nat) (bound : UInt64) (yes no : AnfExp) :=
  prim dst .lt (.var 8) (.scalar bound) (.ifScalar (.var dst) yes no)

def start (f : Callback) :=
  utf8Lead (fun i => test (18+i)) (finish f (.var 8)) (fun m n => lead m n.toUInt64)

def more (f : Callback) :=
  utf8Continue (fun i op a b k => prim (11+i) op a b (k (.var (11+i))))
    (.var 5) (.var 8) fun cp =>
  prim 14 .sub64 (.var 6) (.scalar 1) <|
  .ifScalar (.var 14) (back (.var 4) cp (.var 14)) (finish f cp)

def body (f : Callback) : AnfExp :=
  prim 7 .lt (.var 3) (.var 2) <|
  .ifScalar (.var 7)
    (.letVal 8 (.runtimeCall (.bytes .get) [.var 0,.var 3])
      (prim 9 .add (.var 3) (.scalar 1)
        (.ifScalar (.var 6) (more f) (start f))) (.rawWord 8))
    (.ret (.var 4))

def params := [3,4,5,6]
def entry := AnfExp.jmp 0 [.scalar 0,.var 1,.scalar 0,.scalar 0]
def template (f : Callback) : AnfExp :=
  .letVal 2 (.arrayLen 0) (.jp 0 params (body f) entry) .tagged63

def bytes (xs : List UInt8) := PureVal.array (xs.map fun b => .scalar b.toUInt64)
def input (xs : List UInt8) (z : UInt64) : PureEnv := [(0,bytes xs),(1,.scalar z)]
def env (xs : List UInt8) (z : UInt64) :=
  (input xs z).bind 2 (.scalar xs.length.toUInt64)

def registers (pos : UInt64) (s : State) :=
  [PureVal.scalar pos,.scalar s.acc,.scalar s.partialCode,.scalar s.need]

def exit (i : UInt64) : Action → Option Exit
  | .yield s => some (.jump 0 (registers i s))
  | .done w => some (.done (.scalar w))

theorem finish_ok (ρ : PureEnv) (f : Callback) (p : AnfAtom) (i acc cp : UInt64)
    (h₁ : ρ.lookup? 9 = some (.scalar i)) (h₂ : ρ.lookup? 4 = some (.scalar acc))
    (h₃ : evalPureAtom ρ p = some (.scalar cp))
    (safe : p = .var 8 ∨ p = .var 13) :
    block ρ (finish f p) = exit i (consume f acc cp) := by
  obtain ⟨op,_|stop⟩ := f <;> rcases safe with rfl|rfl <;>
    simp only [evalPureAtom] at h₃ <;>
    simp [block,finish,prim,back,rhs,evalPureRhs,evalPureAtoms,evalPureAtom,CallArity.lookup,
      h₁,h₂,h₃,consume,evalAnfPrim,exit,registers] <;>
    by_cases h : cp = stop <;> simp [h,Ne.symm, *] <;> grind

def frame (xs : List UInt8) (z pos : UInt64) (s : State) :=
  (env xs z).bindMany params (registers pos s)

def ready (xs : List UInt8) (z pos : UInt64) (s : State) (b : UInt64) :=
  (((frame xs z pos s).bind 7 (.scalar 1)).bind 8 (.scalar b)).bind 9 (.scalar (pos+1))

theorem read_ok (xs : List UInt8) (z i : UInt64) (s : State) (b : UInt8)
    (lt : i < xs.length.toUInt64) (get : xs[i.toNat]? = some b) (f : Callback) :
    block (frame xs z i s) (body f) =
      (if s.need != 0 then block (ready xs z i s b.toUInt64) (more f)
       else block (ready xs z i s b.toUInt64) (start f)) := by
  have cmp : evalAnfPrim .lt i xs.length.toUInt64 = 1 := by simp [evalAnfPrim,lt]
  let ρ := frame xs z i s
  have testEq : rhs ρ (.prim .lt (.var 3) (.var 2)) = some (.scalar 1) := by
    change some (PureVal.scalar (evalAnfPrim .lt i xs.length.toUInt64)) = _
    rw [cmp]
  have readEq : rhs (ρ.bind 7 (.scalar 1)) (.runtimeCall (.bytes .get) [.var 0,.var 3]) =
      some (.scalar b.toUInt64) := by
    change ((xs.map fun x => PureVal.scalar x.toUInt64)[i.toNat]? <|> none) = _
    simp [get]
  rw [body,prim,block,testEq]
  change (rhs (ρ.bind 7 (.scalar 1)) (.runtimeCall (.bytes .get) [.var 0,.var 3])).bind _ = _
  rw [readEq]
  rfl

set_option maxHeartbeats 800000 in
theorem byte_ok (xs : List UInt8) (z i : UInt64) (s : State) (b : UInt8)
    (lt : i < xs.length.toUInt64) (get : xs[i.toNat]? = some b) (f : Callback) :
    block (frame xs z i s) (body f) = exit (i+1) (feed f s b.toUInt64) := by
  rw [read_ok xs z i s b lt get f,feed]
  split
  · let cp := (s.partialCode <<< 6) ||| (b.toUInt64 &&& 63)
    let left := s.need - 1
    let r := ((((ready xs z i s b.toUInt64).bind 11 (.scalar (s.partialCode <<< 6))).bind 12
      (.scalar (b.toUInt64 &&& 63))).bind 13 (.scalar cp)).bind 14 (.scalar left)
    change (if left != 0 then block r (back (.var 4) (.var 13) (.var 14))
      else block r (finish f (.var 13))) = exit _ (if left != 0 then _ else _)
    split
    · rfl
    · exact finish_ok r f (.var 13) (i+1) s.acc cp rfl rfl rfl (.inr rfl)
  · let r := ready xs z i s b.toUInt64
    let a := evalAnfPrim .lt b.toUInt64 128
    let c := evalAnfPrim .lt b.toUInt64 224
    let d := evalAnfPrim .lt b.toUInt64 240
    let r₁ := r.bind 18 (.scalar a)
    let r₂ := r₁.bind 19 (.scalar c)
    let r₃ := r₂.bind 20 (.scalar d)
    change (if a != 0 then block r₁ (finish f (.var 8))
      else if c != 0 then block r₂ (lead 31 1)
      else if d != 0 then block r₃ (lead 15 2) else block r₃ (lead 7 3)) = _
    have cmp (n : UInt64) : (evalAnfPrim .lt b.toUInt64 n != 0) = true ↔ b.toUInt64 < n := by
      simp [evalAnfPrim]
    simp only [a,c,d,cmp]
    split
    · exact finish_ok r₁ f (.var 8) (i+1) s.acc b.toUInt64 rfl rfl rfl (.inl rfl)
    · split <;> first | rfl | split <;> rfl

theorem atEnd (xs : List UInt8) (z : UInt64) (s : State) (f : Callback) :
    block (frame xs z xs.length.toUInt64 s) (body f) = some (.done (.scalar s.acc)) := by
  have cmp : evalAnfPrim .lt xs.length.toUInt64 xs.length.toUInt64 = 0 := by simp [evalAnfPrim]
  rw [body,prim,block]
  have h : rhs (frame xs z xs.length.toUInt64 s) (.prim .lt (.var 3) (.var 2)) =
      some (.scalar 0) := by
    change some (PureVal.scalar (evalAnfPrim .lt xs.length.toUInt64 xs.length.toUInt64)) = _
    rw [cmp]
  rw [h]; rfl

theorem drive (f : Callback) (xs : List UInt8) (z : UInt64) (bound : xs.length < 2^64)
    (s : Action) (i : Nat) (suffix : List UInt8) (pos : i + suffix.length = xs.length)
    (rest : xs.drop i = suffix) :
    Drive (env xs z) 0 params (body f) (exit i.toUInt64 s) (.scalar (fold f s suffix)) := by
  induction suffix generalizing i s with
  | nil =>
    cases s with
    | done => exact .done _
    | yield s =>
      simp only [List.length_nil,Nat.add_zero] at pos
      subst i
      apply Drive.next rfl
      rw [show (env xs z).bindMany params (registers xs.length.toUInt64 s) =
        frame xs z xs.length.toUInt64 s by rfl,atEnd]
      exact .done _
  | cons b bs ih =>
    cases s with
    | done => exact .done _
    | yield s =>
      simp only [List.length_cons] at pos
      have hi : i.toUInt64.toNat = i := Nat.mod_eq_of_lt (by omega)
      have lt : i.toUInt64 < xs.length.toUInt64 := by
        rw [UInt64.lt_iff_toNat_lt,hi,Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt bound]
        omega
      have atI : xs[i.toUInt64.toNat]? = some b := by
        have e := congrArg List.head? rest
        simpa [hi] using e
      have next : xs.drop (i+1) = bs := by rw [← List.drop_drop,rest]; rfl
      apply Drive.next rfl
      change Drive _ _ _ _ (block (frame xs z i.toUInt64 s) (body f)) _
      have inc : i.toUInt64 + 1 = (i+1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add,hi]; rfl
      rw [byte_ok _ _ _ _ _ lt atI,fold,inc]
      exact ih _ _ (by omega) next

theorem loop_sound (f : Callback) (xs : List UInt8) (z : UInt64) (bound : xs.length < 2^64) :
    Runs (input xs z) (template f) (.scalar (fold f (.yield ⟨z,0,0⟩) xs)) := by
  apply Runs.bind (w := .scalar xs.length.toUInt64)
  · change some (PureVal.scalar (xs.map fun b => PureVal.scalar b.toUInt64).length.toUInt64) = _
    rw [List.length_map]
  apply Runs.loop
  exact drive f xs z bound (.yield ⟨z,0,0⟩) 0 xs (Nat.zero_add _) rfl

/-- A closed interpreter for exercising the emitted template, including
the actual back edge and the byte read. Fuel counts branch transfers. -/
def runBlock (ρ : PureEnv) (j : Nat) (ps : List Nat) (b : AnfExp) :
    Nat → Option Exit → Option PureVal
  | _, some (.done v) => some v
  | k+1, some (.jump t vs) =>
    if t = j ∧ vs.length = ps.length then runBlock ρ j ps b k (block (ρ.bindMany ps vs) b)
    else none
  | _, _ => none

def execute (ρ : PureEnv) (fuel : Nat) : AnfExp → Option PureVal
  | .letVal x r e _ => (rhs ρ r).bind fun v => execute (ρ.bind x v) fuel e
  | .jp j ps b e => runBlock ρ j ps b fuel (block ρ e)
  | e => match block ρ e with
    | some (.done v) => some v
    | _ => none

private theorem nextBits (q : Nat) (h : q < 2^32) :
    ((q / 64).toUInt64 <<< 6 ||| ((UInt8.ofNat (q%64+128)).toUInt64 &&& 63)) = q.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or,UInt64.toNat_shiftLeft,UInt64.toNat_and,UInt8.toNat_toUInt64,
    show (63 : UInt64).toNat = 2^6-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,
    show (6 : UInt64).toNat % 64 = 6 by rfl]
  have e : ((UInt8.ofNat (q%64+128)).toNat % 2^6) = q%64 := by
    change (q%64+128)%256%64 = _; omega
  rw [e,Nat.mod_eq_of_lt (by simp [Nat.shiftLeft_eq]; omega :
    (q/64).toUInt64.toNat <<< 6 < 2^64),← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  simp only [Nat.shiftLeft_eq,Nat.toUInt64_eq,UInt64.toNat_ofNat']
  omega

private theorem leadBits (x k base : Nat) (mask : UInt64) (small : x < 2^k)
    (hm : mask.toNat = 2^k-1) (hb : base % 2^k = 0) (fit : x + base < 256) :
    ((UInt8.ofNat (x%2^k + base)).toUInt64 &&& mask) = x.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,hm,Nat.and_two_pow_sub_one_eq_mod,UInt8.toNat_toUInt64,
    Nat.mod_eq_of_lt small]
  change (x+base)%256%2^k = x%2^64
  rw [Nat.mod_eq_of_lt fit,Nat.add_mod,hb,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (by omega : x < 2^64)]

set_option maxHeartbeats 1200000 in
theorem fold_char (f : Callback) (z : UInt64) (c : Char) (rest : List UInt8) :
    fold f (.yield ⟨z,0,0⟩) (String.utf8EncodeChar c ++ rest) =
      fold f (consume f z c.val.toUInt64) rest := by
  let n := c.val.toNat
  have bound : n < 1114112 := by
    have h := c.valid
    unfold Nat.isValidChar at h
    omega
  have wide : c.val.toUInt64 = n.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt32.toNat_toUInt64]
    exact (Nat.mod_eq_of_lt (by omega : n < 2^64)).symm
  rw [wide,String.utf8EncodeChar]
  dsimp only
  let b := fun (x : Nat) => (UInt8.ofNat x).toUInt64
  have cmp (x y : Nat) (hx : x < 256) (hy : y < 256) : b x < y.toUInt64 ↔ x < y := by
    rw [UInt64.lt_iff_toNat_lt]
    change x%256 < y%2^64 ↔ _
    rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt (by omega : y < 2^64)]
  split
  · have le : n ≤ 127 := by assumption
    have lt : b n < 128 := (cmp n 128 (by omega) (by decide)).mpr (by omega)
    have eq : b n = n.toUInt64 := by
      apply UInt64.toNat_inj.mp
      change n%256 = n%2^64; omega
    change fold f (feed f ⟨z,0,0⟩ (b n)) rest = _
    simp only [feed,bne_self_eq_false,Bool.false_eq_true,ite_false,lt,ite_true,eq] at *
    rw [ite_eq_left lt]
  · split
    · have le : n ≤ 2047 := by assumption
      let x := n/64%32+192
      have a : ¬b x < 128 := fun h => by have := (cmp x 128 (by omega) (by decide)).mp h; omega
      have d : b x < 224 := (cmp x 224 (by omega) (by decide)).mpr (by omega)
      have m : b x &&& 31 = (n/64).toUInt64 :=
        leadBits (n/64) 5 192 31 (by omega) rfl rfl (by omega)
      have first : feed f ⟨z,0,0⟩ (b x) = .yield ⟨z,(n/64).toUInt64,1⟩ := by simp [feed,a,d,m]
      change fold f (feed f ⟨z,0,0⟩ (b x)) (_ :: rest) = _
      rw [first,fold]
      simp only [feed,show (1:UInt64)-1 = 0 by rfl,show ((1:UInt64) != 0) = true by rfl,
        bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true]
      change fold f (consume f z ((n/64).toUInt64 <<< 6 ||| (b (n%64+128) &&& 63))) rest = _
      dsimp only [b]
      rw [nextBits n (by omega)]
    · split
      · have le : n ≤ 65535 := by assumption
        let x := n/4096%16+224
        have a : ¬b x < 128 := fun h => by have := (cmp x 128 (by omega) (by decide)).mp h; omega
        have d : ¬b x < 224 := fun h => by have := (cmp x 224 (by omega) (by decide)).mp h; omega
        have e : b x < 240 := (cmp x 240 (by omega) (by decide)).mpr (by omega)
        have m : b x &&& 15 = (n/4096).toUInt64 :=
          leadBits (n/4096) 4 224 15 (by omega) rfl rfl (by omega)
        have first : feed f ⟨z,0,0⟩ (b x) = .yield ⟨z,(n/4096).toUInt64,2⟩ := by simp [feed,a,d,e,m]
        change fold f (feed f ⟨z,0,0⟩ (b x)) (_ :: _ :: rest) = _
        rw [first,show n/4096 = n/64/64 by omega]
        simp only [fold,feed,show (3:UInt64)-1 = 2 by rfl,show (2:UInt64)-1 = 1 by rfl,
          show (1:UInt64)-1 = 0 by rfl,show ((3:UInt64) != 0) = true by rfl,
          show ((2:UInt64) != 0) = true by rfl,show ((1:UInt64) != 0) = true by rfl,
          bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true]
        change fold f (consume f z ((((n/64/64).toUInt64 <<< 6 ||| (b (n/64%64+128) &&& 63)) <<< 6)
          ||| (b (n%64+128) &&& 63))) rest = _
        dsimp only [b]
        rw [nextBits (n/64) (by omega),nextBits n (by omega)]
      · let x := n/262144%8+240
        have a : ¬b x < 128 := fun h => by have := (cmp x 128 (by omega) (by decide)).mp h; omega
        have d : ¬b x < 224 := fun h => by have := (cmp x 224 (by omega) (by decide)).mp h; omega
        have e : ¬b x < 240 := fun h => by have := (cmp x 240 (by omega) (by decide)).mp h; omega
        have m : b x &&& 7 = (n/262144).toUInt64 :=
          leadBits (n/262144) 3 240 7 (by omega) rfl rfl (by omega)
        have first : feed f ⟨z,0,0⟩ (b x) = .yield ⟨z,(n/262144).toUInt64,3⟩ := by simp [feed,a,d,e,m]
        change fold f (feed f ⟨z,0,0⟩ (b x)) (_ :: _ :: _ :: rest) = _
        rw [first,show n/262144 = n/64/64/64 by omega,show c.val.toNat/4096 = n/64/64 by omega]
        simp only [fold,feed,show (3:UInt64)-1 = 2 by rfl,show (2:UInt64)-1 = 1 by rfl,
          show (1:UInt64)-1 = 0 by rfl,show ((3:UInt64) != 0) = true by rfl,
          show ((2:UInt64) != 0) = true by rfl,show ((1:UInt64) != 0) = true by rfl,
          bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true]
        change fold f (consume f z ((((((n/64/64/64).toUInt64 <<< 6 ||| (b (n/64/64%64+128) &&& 63))
          <<< 6) ||| (b (n/64%64+128) &&& 63)) <<< 6) ||| (b (n%64+128) &&& 63))) rest = _
        dsimp only [b]
        rw [nextBits (n/64/64) (by omega),nextBits (n/64) (by omega),nextBits n (by omega)]

/-- Source semantics. The callback receives each codepoint exactly once,
including the codepoint at which it signals completion. -/
def chars (f : Callback) (z : UInt64) : List Char → UInt64
  | [] => z
  | c::cs =>
    let w := evalAnfPrim f.update z c.val.toUInt64
    if f.stop = some c.val.toUInt64 then w else chars f w cs

theorem fold_chars (f : Callback) (z : UInt64) (cs : List Char) :
    fold f (.yield ⟨z,0,0⟩) (cs.flatMap String.utf8EncodeChar) = chars f z cs := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,fold_char,consume,chars]
    split
    · simp [fold]
    · exact ih _

def octets (s : String) := s.toUTF8.data.toList

theorem string_sound (f : Callback) (s : String) (z : UInt64)
    (bound : (octets s).length < 2^64) :
    Runs (input (octets s) z) (template f) (.scalar (chars f z s.toList)) := by
  have eq : octets s = s.toList.flatMap String.utf8EncodeChar := by
    rw [octets,String.toUTF8_eq_toByteArray,← String.utf8Encode_toList,List.utf8Encode_eq_toByteArray]
    exact List.toList_data_toByteArray
  rw [← fold_chars,← eq]
  exact loop_sound _ _ _ bound

def rule (f : Callback) : IntrinsicRule where
  arity := 8
  eraseMask := 0x1f
  result := .rawWord 64
  template := template f
  spec ρ v := ∃ s z, (octets s).length < 2^64 ∧ ρ = input (octets s) z ∧ v = .scalar (chars f z s.toList)
  sound := by rintro _ _ ⟨s,z,h,rfl,rfl⟩; exact string_sound _ _ _ h

end Utf8
end Intrinsic

/-- The input is a specialized call. Width and dictionary checks precede
selection of a worker. The name alone does not identify a String loop. -/
inductive Specialization where
  | plain
  | bitVec (width : Nat)
  | stringLoop (body : Intrinsic.Utf8.Callback)

abbrev Family := Specialization → Option IntrinsicRule

structure IntrinsicTable where
  syms : InternTable := {}
  rules : FlatSymMap Family := {}

namespace IntrinsicTable
open Intrinsic

/-- A closed registry can store its buckets literally. This avoids interning
every spelling when the compiler itself is compiled, and permits reduction
in the kernel. The bucket ID only selects candidates. The full key, including
the namespace, must compare equal before any rule fires. -/
structure Static (α : Type) where
  buckets : Array (List (String × α))

namespace Static
variable {α : Type}

def slot (key : String) (size : Nat) : SymId :=
  let bytes := key.toUTF8
  let n := bytes.size
  let atByte := fun (i : Nat) => (bytes[i]?.getD 0).toNat
  ((n * 101 + atByte 0 * 43 + atByte 4 * 29 + atByte (n-4) * 13 + atByte (n / 2) * 17 +
    atByte (n-3) * 7 + atByte (n-2) * 5 + atByte (n-1)) % size).toUInt32

def find? (t : Static α) (key : String) : Option α := do
  let id := slot key t.buckets.size
  let bucket ← t.buckets[id.toNat]?
  bucket.lookup key

/-- Registration check for the regression suite. No lookup runs it. -/
def valid (t : Static α) : Bool := Id.run do
  for i in [:t.buckets.size] do
    let some rows := t.buckets[i]? | return false
    if rows.length > 6 then return false
    let mut seen := []
    for (key,_) in rows do
      if seen.contains key || (slot key t.buckets.size).toNat != i then return false
      seen := key :: seen
  return true
end Static

def insert (t : IntrinsicTable) (name : KName) (rule : Family) : IntrinsicTable :=
  let (id,syms) := t.syms.intern name
  ⟨syms,t.rules.insert id rule⟩

@[inline] def find? (t : IntrinsicTable) (id : SymId) (kind : Specialization := .plain) :
    Option IntrinsicRule := do
  let family ← t.rules.find? id
  family kind

def plain (r : IntrinsicRule) : Family
  | .plain => some r
  | _ => none

def bv64 (r : IntrinsicRule) : Family
  | .bitVec 64 => some r
  | _ => none

def foundation (syms : InternTable := {}) : IntrinsicTable :=
  let t : IntrinsicTable := { syms }
  let t := t.insert (.mkStr2 "ByteArray" "size") (plain byteSize)
  let t := t.insert (.mkStr2 "ByteArray" "get") (plain byteGet)
  let t := t.insert (.mkStr2 "UInt64" "add") (plain (add64.rule 2 0))
  let t := t.insert (.mkStr2 "UInt64" "xor") (plain (xor64.rule 2 0))
  let t := t.insert (.mkStr2 "BitVec" "add") (bv64 (add64.rule 3 1))
  let t := t.insert (.mkStr2 "BitVec" "xor") (bv64 (xor64.rule 3 1))
  let t := t.insert (.mkStr2 "Option" "getD") (plain getD)
  let t := t.insert (.mkStr2 "Option" "isSome") (plain isSome)
  t.insert (.mkStr2 "ForIn" "forIn") fun
    | .stringLoop f => some (Utf8.rule f)
    | _ => none

/-- Frontend boundary. Retain unmasked arguments in order. A specialized
callback occupies the last retained slot and is compiled into the body. -/
def resolve? (t : IntrinsicTable) (e : KExpr) (kind : Specialization) :
    Option (IntrinsicRule × Array KExpr) := do
  let (.const name _,args) := e.getAppFnArgs | none
  let id ← t.syms.find? name
  let r ← t.find? id kind
  let args := args.toArray
  guard (args.size = r.arity.toNat ∧ args.size ≤ 64)
  let mut out := #[]
  for i in [:args.size] do
    if r.eraseMask &&& (1 <<< i.toUInt64) == 0 then out := out.push args[i]!
  return (r,out)

end IntrinsicTable
end Sinter.Core
