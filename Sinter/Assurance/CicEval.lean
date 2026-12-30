/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.TypedCore

/-! Computational semantics of saturated, type-checked exports. The declaration
telescope determines which arguments have no computational content. Universe
instances are substituted when unfolding. No machine bounds on Nat or Int. -/
set_option autoImplicit false
set_option warningAsError true

namespace Sinter.Assurance
open Frontend Perceus

inductive Value where
  | erased
  | nat (n : Nat)
  | int (z : Int)
  | bool (b : Bool)
  | word (n : UInt64)
  | bits (width : Nat) (n : BitVec width)
  | chars (cs : List Char)
  | array (xs : List Value)
  | ctor (name : KName) (index : Nat) (fs : List Value)
  | closure (dom body : KExpr) (locals : List Value)

abbrev Scope := List Value

def call (n : KName) (us : List KLevel) (args : List KExpr) :=
  KExpr.mkApps (.const n us) args

/-- Source-level operations. Keeping the name and arity in the graph prevents
proving the add instruction against the meaning of another primitive. -/
inductive Prim : KName → List Value → Value → Prop where
  | natAdd (x y) : Prim (.mkStr2 "Nat" "add") [.nat x,.nat y] (.nat (x+y))
  | natSub (x y) : Prim (.mkStr2 "Nat" "sub") [.nat x,.nat y] (.nat (x-y))
  | natMul (x y) : Prim (.mkStr2 "Nat" "mul") [.nat x,.nat y] (.nat (x*y))
  | natDiv (x y) : Prim (.mkStr2 "Nat" "div") [.nat x,.nat y] (.nat (x/y))
  | natMod (x y) : Prim (.mkStr2 "Nat" "mod") [.nat x,.nat y] (.nat (x%y))
  | natLand (x y) : Prim (.mkStr2 "Nat" "land") [.nat x,.nat y] (.nat (x &&& y))
  | natLor (x y) : Prim (.mkStr2 "Nat" "lor") [.nat x,.nat y] (.nat (x ||| y))
  | natXor (x y) : Prim (.mkStr2 "Nat" "xor") [.nat x,.nat y] (.nat (x ^^^ y))
  | natShiftLeft (x y) : Prim (.mkStr2 "Nat" "shiftLeft") [.nat x,.nat y] (.nat (x <<< y))
  | natShiftRight (x y) : Prim (.mkStr2 "Nat" "shiftRight") [.nat x,.nat y] (.nat (x >>> y))
  | natBeq (x y) : Prim (.mkStr2 "Nat" "beq") [.nat x,.nat y] (.bool (x == y))
  | natDecLt (x y) : Prim (.mkStr2 "Nat" "decLt") [.nat x,.nat y] (.bool (decide (x < y)))
  | natDecLe (x y) : Prim (.mkStr2 "Nat" "decLe") [.nat x,.nat y] (.bool (decide (x ≤ y)))
  | intAdd (x y) : Prim (.mkStr2 "Int" "add") [.int x,.int y] (.int (x+y))
  | intSub (x y) : Prim (.mkStr2 "Int" "sub") [.int x,.int y] (.int (x-y))
  | intMul (x y) : Prim (.mkStr2 "Int" "mul") [.int x,.int y] (.int (x*y))
  | intTdiv (x y) : Prim (.mkStr2 "Int" "tdiv") [.int x,.int y] (.int (x.tdiv y))
  | intTmod (x y) : Prim (.mkStr2 "Int" "tmod") [.int x,.int y] (.int (x.tmod y))
  | intEdiv (x y) : Prim (.mkStr2 "Int" "ediv") [.int x,.int y] (.int (x/y))
  | intEmod (x y) : Prim (.mkStr2 "Int" "emod") [.int x,.int y] (.int (x%y))
  | intBeq (x y) : Prim (.mkStr2 "Int" "beq") [.int x,.int y] (.bool (x == y))
  | intDecLt (x y) : Prim (.mkStr2 "Int" "decLt") [.int x,.int y] (.bool (decide (x < y)))
  | intDecLe (x y) : Prim (.mkStr2 "Int" "decLe") [.int x,.int y] (.bool (decide (x ≤ y)))
  | wordAdd (x y) : Prim (.mkStr2 "UInt64" "add") [.word x,.word y] (.word (x+y))
  | wordSub (x y) : Prim (.mkStr2 "UInt64" "sub") [.word x,.word y] (.word (x-y))
  | wordMul (x y) : Prim (.mkStr2 "UInt64" "mul") [.word x,.word y] (.word (x*y))
  | wordDiv (x y) : Prim (.mkStr2 "UInt64" "div") [.word x,.word y] (.word (if y == 0 then 0 else x/y))
  | wordMod (x y) : Prim (.mkStr2 "UInt64" "mod") [.word x,.word y] (.word (if y == 0 then x else x%y))
  | wordLand (x y) : Prim (.mkStr2 "UInt64" "land") [.word x,.word y] (.word (x &&& y))
  | wordLor (x y) : Prim (.mkStr2 "UInt64" "lor") [.word x,.word y] (.word (x ||| y))
  | wordXor (x y) : Prim (.mkStr2 "UInt64" "xor") [.word x,.word y] (.word (x ^^^ y))
  | wordShiftLeft (x y) : Prim (.mkStr2 "UInt64" "shiftLeft") [.word x,.word y] (.word (x <<< (y &&& 63)))
  | wordShiftRight (x y) : Prim (.mkStr2 "UInt64" "shiftRight") [.word x,.word y] (.word (x >>> (y &&& 63)))
  | wordBeq (x y) : Prim (.mkStr2 "UInt64" "beq") [.word x,.word y] (.bool (x == y))
  | wordDecLt (x y) : Prim (.mkStr2 "UInt64" "decLt") [.word x,.word y] (.bool (decide (x < y)))
  | wordDecLe (x y) : Prim (.mkStr2 "UInt64" "decLe") [.word x,.word y] (.bool (decide (x ≤ y)))
  | intOfNat (x) : Prim (.mkStr2 "Int" "ofNat") [.nat x] (.int (Int.ofNat x))
  | intNegSucc (x) : Prim (.mkStr2 "Int" "negSucc") [.nat x] (.int (Int.negSucc x))
  | intNeg (x) : Prim (.mkStr2 "Int" "neg") [.int x] (.int (-x))
  | intNatAbs (x) : Prim (.mkStr2 "Int" "natAbs") [.int x] (.nat (x.natAbs))
  | succ (x) : Prim (.mkStr2 "Nat" "succ") [.nat x] (.nat (x+1))
  | size (xs) : Prim (.mkStr2 "Array" "size") [.erased,.array xs] (.nat xs.length)
  | get {xs : List Value} {i : Nat} {v} (atI : xs[i]? = some v) :
      Prim (.mkStr2 "Array" "get") [.erased,.array xs,.nat i] v
  | set {xs : List Value} {i : Nat} {v} (lt : i < xs.length) :
      Prim (.mkStr2 "Array" "set") [.erased,.array xs,.nat i,v,.erased] (.array (xs.set i v))
  | push (xs v) : Prim (.mkStr2 "Array" "push") [.erased,.array xs,v] (.array (xs ++ [v]))
  | utf8 (cs) : Prim (.mkStr2 "String" "toUTF8") [.chars cs]
      (.array ((String.ofList cs).toUTF8.data.toList.map fun b => .bits 8 b.toBitVec))
  | append (cs ds) : Prim (.mkStr2 "String" "append") [.chars cs,.chars ds] (.chars (cs ++ ds))
  | bitVec (w n) : Prim (.mkStr2 "BitVec" "ofNat") [.nat w,.nat n] (.bits w (BitVec.ofNat w n))
  | bitAdd (w x y) : Prim (.mkStr2 "BitVec" "add") [.nat w,.bits w x,.bits w y] (.bits w (x+y))
  | bitSub (w x y) : Prim (.mkStr2 "BitVec" "sub") [.nat w,.bits w x,.bits w y] (.bits w (x-y))
  | bitMul (w x y) : Prim (.mkStr2 "BitVec" "mul") [.nat w,.bits w x,.bits w y] (.bits w (x*y))
  | narrow {ty : String} {w : Nat} (width : (ty,w) ∈ [("UInt8",8),("UInt16",16),("UInt32",32)])
      (n : Nat) : Prim (.mkStr2 ty "ofNat") [.nat n] (.bits w (BitVec.ofNat w n))
  | narrowAdd {ty : String} {w : Nat} (width : (ty,w) ∈ [("UInt8",8),("UInt16",16),("UInt32",32)])
      (x y) : Prim (.mkStr2 ty "add") [.bits w x,.bits w y] (.bits w (x+y))
  | narrowSub {ty : String} {w : Nat} (width : (ty,w) ∈ [("UInt8",8),("UInt16",16),("UInt32",32)])
      (x y) : Prim (.mkStr2 ty "sub") [.bits w x,.bits w y] (.bits w (x-y))
  | narrowMul {ty : String} {w : Nat} (width : (ty,w) ∈ [("UInt8",8),("UInt16",16),("UInt32",32)])
      (x y) : Prim (.mkStr2 ty "mul") [.bits w x,.bits w y] (.bits w (x*y))
  | wordOfNat (n : Nat) : Prim (.mkStr2 "UInt64" "ofNat") [.nat n] (.word n.toUInt64)

/-- The order of the major premise differs between rec and casesOn. -/
inductive Eliminator where
  | inductionRec | cases | majorFirst

def elimExpr (ty : String) (kind : Eliminator) (us : List KLevel)
    (motive major left right : KExpr) (extra : List KExpr) : KExpr :=
  match kind with
  | .inductionRec => call (.mkStr2 ty "rec") us (motive :: left :: right :: major :: extra)
  | .cases => call (.mkStr2 ty "casesOn") us (motive :: major :: left :: right :: extra)
  | .majorFirst => call (.mkStr2 ty "recOn") us (motive :: major :: left :: right :: extra)

def intMinor (left right : KExpr) (extra : List KExpr) : Int → KExpr
  | .ofNat n => betaApps left (.lit (.natVal n) :: extra)
  | .negSucc n => betaApps right (.lit (.natVal n) :: extra)

def natMinor (zero step : KExpr) (extra : List KExpr) : Nat → KExpr
  | 0 => betaApps zero extra
  | n+1 => betaApps step (.lit (.natVal n) :: extra)

/-- Exported recursors contain the actual RHS (including recursive calls).
Instantiate all parameters, motives and minors, then the constructor fields.
Indices locate the major but are not arguments to the iota RHS. -/
structure Iota (E : KEnv) (rv : KRecVal) (us : List KLevel) (pre indices : List KExpr)
    (cv : KCtorVal) (r : KRecRule) : Prop where
  recFound : E.findRec? rv.name = some rv
  levels : us.length = rv.levelParams.length
  arity : pre.length = rv.numParams + rv.numMotives + rv.numMinors
  indexCount : indices.length = rv.numIndices
  ctorFound : E.findCtor? cv.name = some cv
  selected : rv.rules.find? (·.ctor == cv.name) = some r
  fields : r.nfields = cv.numFields

def iotaRhs (rv : KRecVal) (us : List KLevel) (pre : List KExpr) (cv : KCtorVal)
    (r : KRecRule) (major : KExpr) (extra : List KExpr) : KExpr :=
  betaApps (r.rhs.instLevels (rv.levelParams.zip us))
    (pre ++ (List.range r.nfields).map (fun i => .proj cv.induct i major) ++ extra)

def primMask (n : KName) (arity : Nat) : List Bool :=
  match n with
  | .str (.str .anonymous "Array") "set" => [true,false,false,false,true]
  | .str (.str .anonymous "Array") _ => true :: List.replicate (arity-1) false
  | _ => List.replicate arity false

mutual
inductive CicEval (E : KEnv) : Scope → KExpr → Value → Prop where
  | var {Γ : Scope} {i : Nat} {v} (h : Γ[i]? = some v) : CicEval E Γ (.bvar i) v
  | nat {Γ} (n) : CicEval E Γ (.lit (.natVal n)) (.nat n)
  | string {Γ} (s) : CicEval E Γ (.lit (.strVal s)) (.chars s.toList)
  | sort {Γ} (u) : CicEval E Γ (.sort u) .erased
  | pi {Γ} (n t b) : CicEval E Γ (.forallE n t b) .erased
  | zero {Γ us} : CicEval E Γ (.const (.mkStr2 "Nat" "zero") us) (.nat 0)
  | bool {Γ us} (b : Bool) :
      CicEval E Γ (.const (.mkStr2 "Bool" (if b then "true" else "false")) us) (.bool b)
  | lam {Γ} (n t b) : CicEval E Γ (.lam n t b) (.closure t b Γ)
  | app {Γ f t body Δ arg a v} (fn : CicEval E Γ f (.closure t body Δ))
      (argEval : CicArgs E Γ [isErasedParamType E t] [arg] [a])
      (bodyEval : CicEval E (a :: Δ) body v) : CicEval E Γ (.app f arg) v
  | letE {Γ x t b a v} (n) (arg : CicArgs E Γ [isErasedParamType E t] [x] [a])
      (body : CicEval E (a :: Γ) b v) : CicEval E Γ (.letE n t x b) v
  | delta {Γ n ps t b v} {us : List KLevel} (decl : E.findDecl? n = some (.defn n ps t b none))
      (levels : ps.length = us.length) (body : CicEval E [] (b.instLevels (ps.zip us)) v) :
      CicEval E Γ (.const n us) v
  | prim {Γ n us vs v} {args : List KExpr} (argsEval : CicArgs E Γ (primMask n args.length) args vs)
      (op : Prim n vs v) : CicEval E Γ (call n us args) v
  | ctor {Γ us vs} {params fields : List KExpr} {cv : KCtorVal}
      (found : E.findCtor? cv.name = some cv) (arity : params.length = cv.numParams)
      (count : fields.length = cv.numFields)
      (args : CicArgs E Γ ((ctorErasureMask E [] cv.type).drop cv.numParams) fields vs) :
      CicEval E Γ (call cv.name us (params ++ fields)) (.ctor cv.name cv.cidx vs)
  | proj {Γ obj fs i v} {cv : KCtorVal} (found : E.findCtor? cv.name = some cv)
      (major : CicEval E Γ obj (.ctor cv.name cv.cidx fs)) (field : fs[i]? = some v) :
      CicEval E Γ (.proj cv.induct i obj) v
  | iota {Γ rv us pre indices cv r major fs extra v}
      (rule : Iota E rv us pre indices cv r) (scrut : CicEval E Γ major (.ctor cv.name cv.cidx fs))
      (arity : fs.length = cv.numFields)
      (body : CicEval E Γ (iotaRhs rv us pre cv r major extra) v) :
      CicEval E Γ (call rv.name us (pre ++ indices ++ major :: extra)) v
  | intElim {Γ k us mot major l r extra z v} (scrut : CicEval E Γ major (.int z))
      (body : CicEval E Γ (intMinor l r extra z) v) :
      CicEval E Γ (elimExpr "Int" k us mot major l r extra) v
  | boolElim {Γ k us mot major l r extra b v} (scrut : CicEval E Γ major (.bool b))
      (body : CicEval E Γ (betaApps (if b then r else l) extra) v) :
      CicEval E Γ (elimExpr "Bool" k us mot major l r extra) v
  | natCases {Γ us mot major l r extra n v} (scrut : CicEval E Γ major (.nat n))
      (body : CicEval E Γ (natMinor l r extra n) v) :
      CicEval E Γ (elimExpr "Nat" .cases us mot major l r extra) v
  | natRec {Γ us mot major l r n v} (scrut : CicEval E Γ major (.nat n))
      (body : CicFold E Γ l r n v) : CicEval E Γ (elimExpr "Nat" .inductionRec us mot major l r []) v

inductive CicArgs (E : KEnv) : Scope → List Bool → List KExpr → List Value → Prop where
  | nil {Γ} : CicArgs E Γ [] [] []
  | erase {Γ ms xs vs} (x) (rest : CicArgs E Γ ms xs vs) :
      CicArgs E Γ (true :: ms) (x :: xs) (.erased :: vs)
  | keep {Γ ms xs vs x v} (arg : CicEval E Γ x v) (rest : CicArgs E Γ ms xs vs) :
      CicArgs E Γ (false :: ms) (x :: xs) (v :: vs)

inductive CicFold (E : KEnv) : Scope → KExpr → KExpr → Nat → Value → Prop where
  | zero {Γ z s v} (base : CicEval E Γ z v) : CicFold E Γ z s 0 v
  | succ {Γ z s n ih v} (prev : CicFold E Γ z s n ih)
      (body : CicEval E (ih :: Γ) (betaApps (liftBVar 0 1 s) [.lit (.natVal n),.bvar 0]) v) :
      CicFold E Γ z s (n+1) v
end

end Sinter.Assurance
