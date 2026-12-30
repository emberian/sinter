/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.OperationalBodies
import Std.Data.HashMap.Basic

set_option autoImplicit false
namespace Sinter.Frontend

/-- The index uses structural equality to resolve collisions. Use the same
    word operations for bucket selection in both compilers, with separate
    markers for numeric and string components. No hash is serialized. -/
private def mixName (h x : UInt64) : UInt64 := (h ^^^ x) * 1099511628211

private def mixChars (h : UInt64) : List Char → UInt64
  | [] => h
  | c :: cs => mixChars (mixName h c.toNat.toUInt64) cs

def KName.indexHash : KName → UInt64
  | .anonymous => 14695981039346656037
  | .num p n => mixName (mixName p.indexHash 0x110000) n.toUInt64
  | .str p s => mixChars (mixName p.indexHash 0x110001) s.toList

instance : Hashable KName := ⟨KName.indexHash⟩

#trjitt_verify_axioms KName.indexHash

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

/-- Preserve structural reduction for small proof fixtures. -/
instance : Coe KEnv CompileEnv where
  coe e := ⟨e.findDecl?, e.findCtor?, e.findIndType?, e.findRec?, e.findCtorListForInd, fun _ v => v, fun _ _ => none⟩

private structure Index where
  decl : Std.HashMap KName KDecl := {}
  ctor : Std.HashMap KName KCtorVal := {}
  ind : Std.HashMap KName (KIndTypeVal × List KCtorVal) := {}
  recs : Std.HashMap KName KRecVal := {}

/-- Insert in reverse order to match first-hit lookup, including aliases
    for every member of an inductive block. -/
def CompileEnv.indexed (env : KEnv) : CompileEnv :=
  let idx := env.decls.reverse.foldl (init := ({} : Index)) fun t d =>
    match d with
    | .defn n .. | .thm n .. | .quotDecl n .. | .axiomDecl n .. | .opaqueDecl n .. =>
      { t with decl := t.decl.insert n d }
    | .auxRec rv =>
      { t with decl := t.decl.insert rv.name d, recs := t.recs.insert rv.name rv }
    | .indBlock ts cs rs =>
      let names := ts.map (·.name) ++ cs.map (·.name) ++ rs.map (·.name)
      { decl := names.foldl (fun m n => m.insert n d) t.decl
        ctor := cs.reverse.foldl (fun m c => m.insert c.name c) t.ctor
        ind := ts.reverse.foldl (fun m i => m.insert i.name (i,cs)) t.ind
        recs := rs.reverse.foldl (fun m r => m.insert r.name r) t.recs }
  { findDecl? := fun n => idx.decl[n]?
    findCtor? := fun n => idx.ctor[n]?
    findIndType? := fun n => idx.ind[n]?.map Prod.fst
    findRec? := fun n => idx.recs[n]?
    findCtorListForInd := fun n => match idx.ind[n]? with
      | some (_,cs) => cs.filter (·.induct == n)
      | none => [] }

/-- Operational bodies remain separate from proof lookup. -/
structure OpLookup where
  implementedBy : KName → Option KName := fun _ => none
  hasBody : KName → Bool := fun _ => false

instance : Coe OperationalBodies OpLookup where
  coe ops := ⟨fun n => ops.implementedBy.lookup n,
    fun n => ops.bodies.any (fun | .defn d .. => d == n | _ => false)⟩

def OpLookup.indexed (ops : OperationalBodies) : OpLookup :=
  let impl := ops.implementedBy.reverse.foldl (init := ({} : Std.HashMap KName KName))
    fun m p => m.insert p.1 p.2
  let bodies := ops.bodies.foldl (init := ({} : Std.HashMap KName Unit)) fun m d =>
    match d with
    | .defn n .. => m.insert n ()
    | _ => m
  ⟨fun n => impl[n]?, bodies.contains⟩

end Sinter.Frontend
