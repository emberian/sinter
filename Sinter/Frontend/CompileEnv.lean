/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.KernelAst
import Sinter.Frontend.OperationalBodies
import Std.Data.HashMap.Basic
import Sinter.Refine.InternTable

set_option autoImplicit false
namespace Sinter.Frontend

/-- Preserve the independent first hits of the kernel projections, even
when a declaration shadows just one alias of an inductive block. -/
structure SymbolInfo where
  decl : Option KDecl := none
  ctor : Option KCtorVal := none
  ind : Option (KIndTypeVal × List KCtorVal) := none
  recursor : Option KRecVal := none

/-- Immutable lookup view. Building a fresh view after a merge or an
    executable overlay prevents stale entries in the kernel environment. -/
structure CompileEnv where
  findDecl? : KName → Option KDecl := fun _ => none
  findCtor? : KName → Option KCtorVal := fun _ => none
  findIndType? : KName → Option KIndTypeVal := fun _ => none
  findRec? : KName → Option KRecVal := fun _ => none
  findCtorListForInd : KName → List KCtorVal := fun _ => []
  prepareBody : KExpr → KExpr → KExpr := fun _ v => v
  reduceApp? : KName → List KExpr → Option KExpr := fun _ _ => none
  symbols : Option (NameMap SymbolInfo) := none

/-- Preserve structural reduction for small proof fixtures. -/
instance : Coe KEnv CompileEnv where
  coe e := ⟨e.findDecl?, e.findCtor?, e.findIndType?, e.findRec?, e.findCtorListForInd, fun _ v => v, fun _ _ => none, none⟩

/-- One name probe for the ctor / recursor / definition decision tree. -/
@[inline] def CompileEnv.symbol (e : CompileEnv) (n : KName) : SymbolInfo :=
  match e.symbols with
  | some m => (m.find? n).getD {}
  | none =>
    { decl := e.findDecl? n, ctor := e.findCtor? n, recursor := e.findRec? n
      ind := (e.findIndType? n).map fun i => (i,e.findCtorListForInd n) }

private abbrev Index := NameMap SymbolInfo

@[inline] private def update (t : Index) (n : KName) (f : SymbolInfo → SymbolInfo) : Index :=
  let (i,ids) := t.ids.intern n
  let values := if i.toNat == t.values.size then t.values.push (f {})
    else t.values.modify i.toNat f
  ⟨ids,values⟩

private def addDecl (t : Index) (d : KDecl) : Index :=
  match d with
  | .defn n .. | .thm n .. | .quotDecl n .. | .axiomDecl n .. | .opaqueDecl n .. =>
    update t n fun x => {x with decl := some d}
  | .auxRec rv => update t rv.name fun x => {x with decl := some d, recursor := some rv}
  | .indBlock ts cs rs =>
    let t := ts.foldr (fun i m => update m i.name fun x =>
      {x with decl := some d, ind := some (i,cs)}) t
    let t := cs.foldr (fun c m => update m c.name fun x =>
      {x with decl := some d, ctor := some c}) t
    rs.foldr (fun r m => update m r.name fun x =>
      {x with decl := some d, recursor := some r}) t

private def view (t : Index) : CompileEnv :=
  { symbols := some t
    findDecl? := fun n => (t.find? n).bind (·.decl)
    findCtor? := fun n => (t.find? n).bind (·.ctor)
    findIndType? := fun n => ((t.find? n).bind (·.ind)).map Prod.fst
    findRec? := fun n => (t.find? n).bind (·.recursor)
    findCtorListForInd := fun n => match (t.find? n).bind (·.ind) with
      | some (_,cs) => cs.filter (·.induct == n)
      | none => [] }

def CompileEnv.indexed (env : KEnv) : CompileEnv :=
  view (env.decls.reverse.foldl addDecl (.reserve env.decls.length))

/-- Kernel and executable views share all existing symbol numbers. -/
def CompileEnv.overlay (kernel : CompileEnv) (decls : List KDecl) : CompileEnv :=
  match kernel.symbols with
  | some t => view (decls.reverse.foldl addDecl t)
  | none =>
    let top := view (decls.reverse.foldl addDecl {})
    { findDecl? := fun n => top.findDecl? n <|> kernel.findDecl? n
      findCtor? := fun n => top.findCtor? n <|> kernel.findCtor? n
      findIndType? := fun n => top.findIndType? n <|> kernel.findIndType? n
      findRec? := fun n => top.findRec? n <|> kernel.findRec? n
      findCtorListForInd := fun n =>
        if (top.findIndType? n).isSome then top.findCtorListForInd n else kernel.findCtorListForInd n }

/-- Operational bodies remain separate from proof lookup. -/
structure OpLookup where
  implementedBy : KName → Option KName := fun _ => none
  hasBody : KName → Bool := fun _ => false
  erasedTheorem : KName → Bool := fun _ => false
  fastPanic : Bool := false
  foreignSlots : List (KName × Nat) := []

instance : Coe OperationalBodies OpLookup where
  coe ops := ⟨fun n => ops.implementedBy.lookup n,
    fun n => ops.bodies.any (fun | .defn d .. => d == n | _ => false),
    ops.erasedTheorems.contains, ops.fastPanic, ops.foreignSlots⟩

/-- Return concrete data so eta expansion cannot move the index build
inside each lookup. The singleton form also reduces without hashing. -/
inductive AliasIndex where
  | empty
  | single (src dst : KName)
  | many (table : NameMap KName)

def AliasIndex.find? (idx : AliasIndex) (n : KName) : Option KName :=
  match idx with
  | .empty => none
  | .single src dst => if src == n then some dst else none
  | .many table => table.find? n

/-- The kernel body can justify opening this definition only if the
    executable lookup does not redirect it or supply its own body. -/
def OpLookup.keepsBody (ops : OpLookup) (aliases : AliasIndex) (n : KName) : Bool :=
  (aliases.find? n).isNone && (ops.implementedBy n).isNone &&
  !ops.hasBody n && !ops.hasBody (.str n "_unsafe_rec") &&
  !(ops.foreignSlots.any fun p => p.1 == n)

/-- Only used for inspecting methods. All runtime calls still use the
    original environment, including its operational implementations. -/
def CompileEnv.methodView (env : CompileEnv) (ops : OpLookup) (aliases : AliasIndex) : CompileEnv :=
  { env with symbols := none, findDecl? := fun n =>
      if ops.keepsBody aliases n then env.findDecl? n else none }

/-- Reverse insertion preserves the first hit of ordered rewrite tables. -/
def indexAliases (rules : List (KName × KName)) : AliasIndex :=
  match rules with
  | [] => .empty
  | [(src,dst)] => .single src dst
  | _ => .many (rules.reverse.foldl (init := NameMap.reserve rules.length)
      fun m p => m.insert p.1 p.2)

def OpLookup.indexed (ops : OperationalBodies) : OpLookup :=
  let impl := indexAliases ops.implementedBy
  let bodies := ops.bodies.foldl (init := ({} : InternTable)) fun m d =>
    match d with
    | .defn n .. => (m.intern n).2
    | _ => m
  let erased := ops.erasedTheorems.foldl (fun (m : InternTable) n => (m.intern n).2) {}
  ⟨impl.find?, bodies.contains, erased.contains, ops.fastPanic, ops.foreignSlots⟩

end Sinter.Frontend
