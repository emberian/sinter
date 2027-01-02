/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.UnboxContify
import Sinter.Frontend.OleanCursor
import Sinter.Frontend.OleanLower
import Sinter.Cert.EmitCorrect
import Sinter.Object.DebugSym
import Sinter.Object.MachO64Host

set_option autoImplicit false
namespace Sinter.Frontend.OleanPlugin
open Sinter.Perceus Sinter.Ir Sinter.Backend Sinter.Cert

def cursorInput (path : String) (explicit : Bool) (snapshot : Option ByteArray := none)
    (compileRules := true) : IO Cursor.Input := do
  let bin ← match snapshot with
    | some b => pure b
    | none => IO.FS.readBinFile path
  if explicit || (← hasCompanions path) then
    let siblings := #[← IO.FS.readBinFile (path ++ ".server"), ← IO.FS.readBinFile (path ++ ".private")]
    let publicRules ← if !compileRules then pure (some []) else if explicit then pure none else
      match visibleRules bin with
      | .ok rules => pure (some rules)
      | .error e => throw (IO.userError e.describe)
    return {bin,siblings,publicRules}
  return {bin}

private def contractTags (path : String) (input : Cursor.Input) : IO (List (KName × KName)) := do
  if isToolchain path then return []
  match Cursor.contracts input with
  | .ok tags => return tags
  | .error e => throw (IO.userError s!"{path}: failed to read contracts: {e.describe}")

/-- Check all project extensions, including modules outside the demanded
cone. Keep their exact public and private buffers for the lazy walk.
The toolchain still opens companions on demand. -/
def compileCone (ref : IO.Ref ToolchainOleanCatalog) (opts : CatalogOptions)
    (inputs required : List String) (roots : List KName) (snapshots : Array ByteArray)
    (discovered : Option (String × Cursor.Input) := none) (library : Option (Array String) := none) (early : Option PublicPrefix := none) :
    IO (DecodedCone × List (KName × KName)) := do
  if let some libs := library then
    unless opts.enabled == some false && opts.libList.isNone && snapshots.isEmpty &&
        libs.all isToolchain do throw (IO.userError "invalid in-memory library manifest")
  let lazyIndex := library.isSome || inputs.length > 16 || !required.isEmpty || !opts.compileRules ||
      opts.enabled == some true || opts.libList.isSome
  let localFiles := (inputs.zipIdx.filter fun (path,_) => !lazyIndex || !isToolchain path).toArray
  let scan := fun (lo hi : Nat) => do
    let mut rows := #[]
    for j in [lo:hi] do
      let (path,i) := localFiles[j]!
      let input ← match discovered with
        | some (p,x) => if p == path then pure x else
            cursorInput path (required.contains path) snapshots[i]? (!lazyIndex)
        | none => cursorInput path (required.contains path) snapshots[i]? (!lazyIndex)
      rows := rows.push (path,input,← contractTags path input)
    pure rows
  -- Return chunks in path order, including the first failing extension.
  -- No task modifies the catalog or reopens a project input.
  let n := min (min 64 opts.workers) (localFiles.size / 8)
  let rows ← if n ≤ 1 then scan 0 localFiles.size else do
    let mut tasks := #[]
    for j in [:n] do
      tasks := tasks.push (← IO.asTask (scan (j * localFiles.size / n) ((j+1) * localFiles.size / n))
        (prio := .dedicated))
    let mut rows := #[]
    for task in tasks do rows := rows ++ (← IO.ofExcept task.get)
    pure rows
  let mut bins := #[]
  let mut project : ProjectInputs := {}
  let mut tags := #[]
  for (path,input,found) in rows do
    tags := tags ++ found.toArray
    if lazyIndex then project := project.insert path (input.bin,input.siblings)
    else bins := bins.push input
  if lazyIndex then
    let paths := match library with
      | some libs => libs.toList ++ inputs
      | none => inputs
    return (← decodeOleanConeLazy ref opts paths required roots snapshots (project := project) (early := early), tags.toList)
  let forest ← match OleanForest.build bins true with
    | .ok f => pure f
    | .error e => throw (IO.userError e.describe)
  match pullReachableCone forest roots true opts.fastPanic with
  | .ok cone =>
    if opts.profile then
      let proofs := cone.kenv.decls.countP fun | .thm .. => true | _ => false
      IO.eprintln s!"CONE cursor inputs={cone.inputCount} demanded={cone.decoded} signatures={cone.operational.erasedTheorems.length} proofs={proofs}"
    return (cone,tags.toList)
  | .error err => throw (IO.userError err.describe)

/-! Lean's C symbol spelling. String components use fixed-width hexadecimal
    escapes of Unicode scalar values. A leading 00 distinguishes a string
    from an index or escape and separates adjacent underscore sequences. -/
namespace Symbol

abbrev Text := List Char
abbrev Part := Sum String Nat

def parts : KName → List Part
  | .anonymous => []
  | .num p n => parts p ++ [.inr n]
  | .str p s => parts p ++ [.inl s]

def nibble (n : Nat) := Char.ofNat (if n < 10 then n+48 else n+87)

def hex : Nat → Nat → Text
  | 0, _ => []
  | k+1, n => hex k (n/16) ++ [nibble (n%16)]

def digit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 97 ≤ c.toNat && c.toNat ≤ 102 then some (c.toNat - 87)
  else none

def readHex : Nat → Nat → Text → Option (Nat × Text)
  | 0, n, cs => some (n,cs)
  | _+1, _, [] => none
  | k+1, n, c::cs => (digit? c).bind fun v => readHex k (16*n+v) cs

def escaped : Text → Option (Nat × Text)
  | 'x'::cs => readHex 2 0 cs
  | 'u'::cs => readHex 4 0 cs
  | 'U'::cs => readHex 8 0 cs
  | _ => none

def danger : Text → Bool
  | [] => true
  | c::cs => if c == '_' then danger cs else c.isDigit || (escaped (c::cs)).isSome

def encodeChar (c : Char) : Text :=
  if c.isAlphanum then [c]
  else if c == '_' then ['_','_']
  else if c.toNat < 256 then '_'::'x'::hex 2 c.toNat
  else if c.toNat < 65536 then '_'::'u'::hex 4 c.toNat
  else '_'::'U'::hex 8 c.toNat

def raw (cs : Text) := cs.flatMap encodeChar

def trailing : Text → Bool
  | [] => false
  | c::cs => if cs.isEmpty then c == '_' else trailing cs

def spelling (force : Bool) : Part → Text
  | .inl s =>
    let cs := raw s.toList
    if force || danger cs then '0'::'0'::cs else cs
  | .inr n => Nat.toDigits 10 n ++ ['_']

def ends : Part → Bool
  | .inl s => trailing s.toList
  | .inr _ => false

def join : Text → Text
  | [] => []
  | c::cs => '_'::c::cs

def encode : Bool → List Part → Text
  | _, [] => []
  | force, p::ps => spelling force p ++ join (encode (ends p) ps)

end Symbol

def mangleLeanSymbol (n : KName) : String :=
  String.ofList ('l'::'_'::Symbol.encode false (Symbol.parts n))

namespace Symbol

private theorem digit_nibble (n : Nat) (h : n < 16) : digit? (nibble n) = some n := by
  have hn : ∀ i : Fin 16, digit? (nibble i.val) = some i.val := by decide +kernel
  exact hn ⟨n,h⟩

private theorem read_extra (k n : Nat) (cs : Text) :
    readHex (k+1) n cs = (readHex k n cs).bind fun p => readHex 1 p.1 p.2 := by
  induction k generalizing n cs with
  | zero => rfl
  | succ k ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [readHex]
      cases digit? c with
      | none => rfl
      | some d => exact ih _ _

private theorem hex_ok (k n : Nat) (cs : Text) (h : n < 16^k) :
    readHex k 0 (hex k n ++ cs) = some (n,cs) := by
  induction k generalizing n cs with
  | zero => have : n = 0 := by omega
            subst n; rfl
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [read_extra, hex, List.append_assoc,ih _ _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)]
    change (digit? (nibble (n%16))).bind (fun v => some (16*(n/16)+v,cs)) = _
    rw [digit_nibble _ (Nat.mod_lt _ (by decide)),Option.bind_some,Nat.div_add_mod]

def even : Text → Bool
  | [] => true
  | c::cs => if c == '_' then !even cs else true

def readChar : Text → Option (Char × Text)
  | [] => none
  | c::cs =>
    if c != '_' then some (c,cs)
    else if even cs && !danger cs then none
    else if cs.head? == some '_' then some ('_',cs.tail)
    else (escaped cs).map fun (n,t) => (Char.ofNat n,t)

private def Good (xs : Text) := even xs = true ∨ danger xs = true

private theorem escape_ok (c : Char) (tail : Text) (h : c.isAlphanum = false) (hu : c ≠ '_') :
    ∃ d cs, encodeChar c ++ tail = '_'::d::cs ∧ d ≠ '_' ∧ escaped (d::cs) = some (c.toNat,tail) := by
  simp only [encodeChar,h,Bool.false_eq_true,beq_eq_false_iff_ne.mpr hu,ite_false]
  split
  next h1 => exact ⟨'x',_,rfl,by decide,hex_ok 2 _ _ h1⟩
  next =>
    split
    next h2 => exact ⟨'u',_,rfl,by decide,hex_ok 4 _ _ h2⟩
    next => exact ⟨'U',_,rfl,by decide,hex_ok 8 _ _ c.val.toNat_lt⟩

private theorem char_ok (c : Char) (tail : Text) (h : c = '_' → Good tail) :
    readChar (encodeChar c ++ tail) = some (c,tail) := by
  by_cases hu : c = '_'
  · subst c
    rcases h rfl with he|he <;>
      simp [encodeChar,show '_'.isAlphanum = false by rfl,readChar,even,danger,he]
  · cases ha : c.isAlphanum
    · obtain ⟨d,cs,he,hd,hs⟩ := escape_ok c tail ha hu
      rw [he]
      simp [readChar,even,danger,hd,hs]
    · simp [encodeChar,ha,readChar,hu]

private theorem hex_stop (k n : Nat) (a b : Text) (h : readHex k n a = none) :
    readHex k n (a ++ join b) = none := by
  induction k generalizing n a with
  | zero => contradiction
  | succ k ih =>
    cases a with
    | nil => cases b <;> rfl
    | cons c cs =>
      rw [List.cons_append,readHex]
      rw [readHex] at h
      cases hd : digit? c with
      | none => rfl
      | some d => rw [hd] at h; exact ih _ _ h

private theorem no_escape (c : Char) (a b : Text) (h : escaped (c::a) = none) :
    escaped (c::(a ++ join b)) = none := by
  by_cases hx : c = 'x'
  · subst c; exact hex_stop 2 0 a b h
  by_cases hu : c = 'u'
  · subst c; exact hex_stop 4 0 a b h
  by_cases hU : c = 'U'
  · subst c; exact hex_stop 8 0 a b h
  simp [escaped,hx,hu,hU]

private theorem clean_append (cs tail : Text) (h : danger cs = false) :
    danger (cs ++ join tail) = false ∧ even (cs ++ join tail) = even cs := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    by_cases hu : c = '_'
    · subst c
      simp only [danger,beq_self_eq_true,ite_true] at h
      simp [danger,even,(ih h).1,(ih h).2]
    · simp [danger,hu] at h
      simp [danger,even,hu,h.1,no_escape c cs tail h.2]

private theorem raw_good (cs tail : Text) (h : trailing cs = true → Good tail)
    (hn : cs ≠ []) : Good (raw cs ++ tail) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rw [raw,List.flatMap_cons,List.append_assoc]
    by_cases hu : c = '_'
    · subst c
      have hg : Good (raw cs ++ tail) := by
        cases cs with
        | nil => exact h rfl
        | cons d ds => exact ih h (by simp)
      simpa [Good,raw,encodeChar,show '_'.isAlphanum = false by rfl,even,danger] using hg
    · cases ha : c.isAlphanum
      · obtain ⟨d,us,he,hd,hs⟩ := escape_ok c (cs.flatMap encodeChar ++ tail) ha hu
        rw [he]
        exact .inr (by simp [danger,hd,hs])
      · exact .inl (by simp [encodeChar,ha,even,hu])

private theorem unguarded (cs tail : Text) (h : danger (raw cs) = false) :
    danger (raw cs ++ join tail) = false ∧ even (raw cs ++ join tail) = true := by
  obtain ⟨hd,he⟩ := clean_append _ tail h
  have hn : cs ≠ [] := by intro he; subst cs; contradiction
  have hg := raw_good cs [] (fun _ => .inl rfl) hn
  simp only [List.append_nil,Good,h,Bool.false_eq_true,or_false] at hg
  exact ⟨hd,he.trans hg⟩

private def StartsDigit (xs : Text) := ∃ c cs, xs = c::cs ∧ c.isDigit = true

private theorem digit_special {c : Char} (h : c.isDigit = true) :
    c ≠ '_' ∧ c ≠ 'x' ∧ c ≠ 'u' ∧ c ≠ 'U' := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro e <;> subst c <;> contradiction

private theorem num_lead (n : Nat) :
    ∃ d ds, Nat.toDigits 10 n = d::ds ∧ d.isDigit = true ∧ (d = '0' → ds = []) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · exact ⟨_,[],Nat.toDigits_of_lt_base h,by simp [Nat.isDigit_digitChar,h],fun _ => rfl⟩
    · rw [Nat.toDigits_of_base_le (by decide) (Nat.le_of_not_lt h)]
      obtain ⟨d,ds,he,hd,hz⟩ := ih (n/10) (by omega)
      refine ⟨d,ds ++ [(n%10).digitChar],by rw [he,List.cons_append],hd,?_⟩
      intro e
      have hv := Nat.ofDigitChars_ten_toDigits (n := n/10)
      rw [he,hz e,e] at hv
      have : n/10 = 0 := hv.symm.trans rfl
      omega

private theorem num_digits (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · simp [Nat.toDigits_of_lt_base h,Nat.isDigit_digitChar,h]
    · rw [Nat.toDigits_of_base_le (by decide) (Nat.le_of_not_lt h)]
      intro c hc
      rcases List.mem_append.mp hc with hm | hm
      · exact ih _ (show n/10 < n by omega) c hm
      · obtain rfl := List.mem_singleton.mp hm
        simp [Nat.isDigit_digitChar,Nat.mod_lt _ (show 0 < 10 by decide)]

private theorem sep (force : Bool) (ps : List Part) :
    readChar (join (encode force ps)) = none ∧
    (force = true → Good (join (encode force ps))) := by
  have num (xs : Text) (h : StartsDigit xs) :
      readChar (join xs) = none ∧ (force = true → Good (join xs)) := by
    obtain ⟨c,cs,rfl,hc⟩ := h
    obtain ⟨a,b,d,e⟩ := digit_special hc
    simp [Good,readChar,danger,escaped,a,b,d,e,hc,join]
  cases ps with
  | nil => exact ⟨rfl,fun _ => .inl rfl⟩
  | cons p ps =>
    rw [encode]
    cases p with
    | inr n =>
      obtain ⟨d,ds,he,hd,_⟩ := num_lead n
      apply num
      rw [spelling,he]
      exact ⟨_,_,rfl,hd⟩
    | inl s =>
      simp only [spelling]
      split
      · exact num _ ⟨_,_,rfl,rfl⟩
      next hh =>
        simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at hh
        obtain ⟨h₁,h₂⟩ := unguarded s.toList (encode (ends (.inl s)) ps) hh.2
        generalize raw s.toList ++ join (encode (ends (.inl s)) ps) = ys at *
        cases ys with
        | nil => contradiction
        | cons c cs =>
          simp only [join,readChar,h₁,h₂,hh.1]
          exact ⟨rfl,by simp⟩

def scan : Nat → Text → Text × Text
  | 0, xs => ([],xs)
  | k+1, xs =>
    match readChar xs with
    | none => ([],xs)
    | some (c,ys) =>
      let (ds,zs) := scan k ys
      (c::ds,zs)

private theorem scan_ok (cs tail : Text) (hf : trailing cs = true → Good tail)
    (stop : readChar tail = none) (k : Nat) (hk : cs.length ≤ k) :
    scan k (raw cs ++ tail) = (cs,tail) := by
  induction cs generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => change scan (k+1) tail = _; rw [scan,stop]
  | cons c cs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have ha : trailing cs = true → Good tail := by
        cases cs with
        | nil => simp [trailing]
        | cons => exact hf
      have hg : c = '_' → Good (raw cs ++ tail) := by
        intro e
        cases cs with
        | nil => subst c; exact hf rfl
        | cons d ds => exact raw_good _ _ ha (by simp)
      change scan (k+1) ((encodeChar c ++ raw cs) ++ tail) = _
      rw [List.append_assoc,scan,char_ok c _ hg]
      simp only [ih ha k (Nat.le_of_succ_le_succ hk)]

private theorem raw_length (cs : Text) : cs.length ≤ (raw cs).length := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    change cs.length + 1 ≤ (encodeChar c ++ raw cs).length
    have hg : 0 < (encodeChar c).length := by
      unfold encodeChar
      repeat' first | split | solve | simp
    rw [List.length_append]; omega

private def asString (cs : Text) : Part × Text :=
  let (s,t) := scan cs.length cs
  (.inl (String.ofList s),t.tail)

private def readPart (cs : Text) : Part × Text :=
  if cs.head?.any Char.isDigit then
    if cs.take 2 == ['0','0'] then asString (cs.drop 2)
    else (.inr (Nat.ofDigitChars 10 (cs.takeWhile Char.isDigit) 0),
      ((cs.dropWhile Char.isDigit).tail).tail)
  else asString cs

private theorem splitDigits (cs tail : Text) (h : ∀ c ∈ cs, c.isDigit = true) :
    (cs ++ '_'::tail).takeWhile Char.isDigit = cs ∧
    (cs ++ '_'::tail).dropWhile Char.isDigit = '_'::tail := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun d hd => h d (by simp [hd]))
    simp [h c (by simp),h₁,h₂]

private theorem join_tail (tail : Text) : (join tail).tail = tail := by cases tail <;> rfl

private theorem read_num (n : Nat) (tail : Text) :
    readPart (Nat.toDigits 10 n ++ '_'::join tail) = (.inr n,tail) := by
  obtain ⟨d,ds,he,hd,hz⟩ := num_lead n
  have h₁ : (Nat.toDigits 10 n ++ '_'::join tail).head?.any Char.isDigit = true := by
    rw [he]; exact hd
  have h₂ : ((Nat.toDigits 10 n ++ '_'::join tail).take 2 == ['0','0']) = false := by
    rw [he]
    by_cases e : d = '0'
    · rw [hz e,e]; rfl
    · simp [e]
  obtain ⟨ht,hb⟩ := splitDigits _ (join tail) (num_digits n)
  simp only [readPart,h₁,h₂,ite_true,Bool.false_eq_true,ite_false,ht,hb,
    Nat.ofDigitChars_ten_toDigits,List.tail_cons,join_tail]

private theorem read_str (s : String) (force : Bool) (ps : List Part) :
    readPart (spelling force (.inl s) ++ join (encode (trailing s.toList) ps)) =
      (.inl s,encode (trailing s.toList) ps) := by
  let rest := encode (trailing s.toList) ps
  have ht : asString (raw s.toList ++ join rest) = (.inl s,rest) := by
    unfold asString
    obtain ⟨h₁,h₂⟩ := sep (trailing s.toList) ps
    rw [scan_ok _ _ h₂ h₁ _ (by rw [List.length_append]; have := raw_length s.toList; omega)]
    simp [join_tail,rest]
  simp only [spelling]
  split
  · exact ht
  next h =>
    have hn : danger (raw s.toList) = false := by simp at h; exact h.2
    have hx := (unguarded s.toList rest hn).1
    have h₀ : ∀ cs, danger cs = false → cs.head?.any Char.isDigit = false := by
      intro cs he
      cases cs with
      | nil => rfl
      | cons c cs =>
        by_cases h : c = '_'
        · subst c; rfl
        · have := he
          simp [danger,h] at this
          exact this.1
    rw [readPart, h₀ _ hx]
    exact ht

private theorem read_ok (p : Part) (force : Bool) (ps : List Part) :
    readPart (encode force (p::ps)) = (p,encode (ends p) ps) := by
  cases p with
  | inl s => exact read_str s force ps
  | inr n =>
    rw [encode,spelling,List.append_assoc]
    exact read_num _ _

private theorem nonempty (force : Bool) (p : Part) : spelling force p ≠ [] := by
  cases p with
  | inr n => simp [spelling]
  | inl s =>
    simp only [spelling]
    split
    · simp
    next h => intro e; rw [e] at h; exact h (by cases force <;> rfl)

private theorem encoded_len (force : Bool) (ps : List Part) :
    ps.length ≤ (encode force ps).length := by
  induction ps generalizing force with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have h₁ : 0 < (spelling force p).length :=
      Nat.pos_of_ne_zero fun h => nonempty _ _ (List.length_eq_zero_iff.mp h)
    have h₂ (xs : Text) : xs.length ≤ (join xs).length := by cases xs <;> simp [join]
    have := Nat.le_trans (ih (ends p)) (h₂ _)
    rw [encode,List.length_append,List.length_cons]
    omega

def decode : Nat → Text → List Part
  | 0, _ => []
  | k+1, cs =>
    if cs.isEmpty then [] else
    let (p,rest) := readPart cs
    p::decode k rest

private theorem decode_encode (ps : List Part) (force : Bool) (k : Nat) (hk : ps.length ≤ k) :
    decode k (encode force ps) = ps := by
  induction ps generalizing force k with
  | nil => cases k <;> rfl
  | cons p ps ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hn : (encode force (p::ps)).isEmpty = false := by simp [encode,nonempty]
      simp only [decode,hn,Bool.false_eq_true,ite_false,read_ok,
        ih _ k (Nat.le_of_succ_le_succ hk)]

def rebuild (xs : List Part) : KName :=
  xs.foldl (fun n p => match p with | .inl s => .str n s | .inr i => .num n i) .anonymous

private theorem rebuild_parts (n : KName) : rebuild (parts n) = n := by
  unfold rebuild
  induction n <;> simp_all [parts]

end Symbol

/-- Re-encode to reject noncanonical spellings and truncated escapes. -/
def unmangleLeanSymbol (sym : String) : Option KName :=
  let cs := sym.toList.drop 2
  let n := Symbol.rebuild (Symbol.decode cs.length cs)
  if mangleLeanSymbol n == sym then some n else none

private theorem sample_symbol_encoding : mangleLeanSymbol (.str (.num (.mkStr2 "A_" "foo!") 12) "x42") =
    "l_A___00foo_x21_12__00x42" := by decide +kernel

theorem unmangleLeanSymbol_mangleLeanSymbol (n : KName) :
    unmangleLeanSymbol (mangleLeanSymbol n) = some n := by
  have hx := Symbol.decode_encode (Symbol.parts n) false _ (Symbol.encoded_len false (Symbol.parts n))
  simp only [unmangleLeanSymbol,mangleLeanSymbol,String.toList_ofList,List.drop_succ_cons,
    List.drop_zero,hx,Symbol.rebuild_parts,beq_self_eq_true,ite_true]

theorem mangleLeanSymbol_injective {m n : KName} (h : mangleLeanSymbol m = mangleLeanSymbol n) :
    m = n := by
  have eq := congrArg unmangleLeanSymbol h
  rw [unmangleLeanSymbol_mangleLeanSymbol,unmangleLeanSymbol_mangleLeanSymbol] at eq
  exact Option.some.inj eq

/-- #tooth. A superfluous disambiguator cannot round-trip. -/
theorem tooth_malformed_symbol : unmangleLeanSymbol "l_A_00foo" = none := by decide +kernel

/-! The Mach calling convention reserves the first integer register for
    arenas. For an arena-free tagged-scalar export, prepend a register shift
    in descending order. The checked code follows by fallthrough at offset
    zero in its own coordinate system. Internal PC-relative offsets stay
    unchanged. No frame or return address is added. -/

def x64Adapter (arity : Nat) : Encoding :=
  (List.range arity).reverse.encode fun i =>
    X64.encMov64rr (X64.abiArgReg i) (if i == 0 then X64.rdi else X64.abiArgReg (i-1))

def arm64Adapter (arity : Nat) : Encoding :=
  (List.range arity).reverse.encode fun i =>
    Arm64.encMov64 (Arm64.abiArgReg i) i.toUInt8

private theorem x64Adapter_unary : (x64Adapter 1).view = [0x48,0x89,0xfe] := by decide +kernel
private theorem arm64Adapter_unary : (arm64Adapter 1).view = [0xe1,0x03,0x00,0xaa] := by decide +kernel

/-- This adapter moves tagged object words unchanged. Lean's enum ABI uses
    unboxed integers for ordinary multi-constructor enums, including Bool.
    Recognize only a monomorphic nullary singleton with matching metadata. -/
private def taggedObject (env : KEnv) : KExpr → Bool
  | .const name [] =>
    if name == KName.mkSimple "Nat" then true
    else if ["UInt8", "UInt16", "UInt32", "UInt64", "USize", "Bool", "Float", "Float32"].any
        (fun s => name == KName.mkSimple s) then false
    else
      match env.findIndType? name, env.findCtorListForInd name with
      | some ind, [ctor] =>
        ind.levelParams.isEmpty && ind.numParams == 0 && ind.numIndices == 0 &&
        ind.type == .sort (.succ .zero) && ind.ctors == [ctor.name] &&
        ctor.levelParams.isEmpty && ctor.numParams == 0 && ctor.numFields == 0 &&
        ctor.cidx == 0 && ctor.type == .const name []
      | _, _ => false
  | _ => false

private def taggedSignature (env : KEnv) : Nat → KExpr → Bool
  | 0, result => taggedObject env result
  | n + 1, .forallE _ arg rest => taggedObject env arg && taggedSignature env n rest
  | _, _ => false

private def taggedEntry (env : KEnv) (arity : Nat) (entry : KName) : Bool :=
  match env.findDecl? entry with
  | some (.defn _ [] ty _ none) | some (.opaqueDecl _ [] ty (some _)) =>
    taggedSignature env arity ty
  | _ => false

/-- Validate both the named C export and any implementation selected
    by the frontend's already checked rewrite table. -/
def taggedABI (env : KEnv) (entry : KName) (arity : Nat) : Bool :=
  taggedEntry env arity entry &&
    match env.csimpRules.find? (fun rule => rule.srcConst == entry) with
    | none => true
    | some rule => taggedEntry env arity rule.targetConst

/-- The runtime-free lowerer has no allocator. Refuse residual heap
    operations, including any in a helper or an untaken branch. -/
def scalarBody : AnfExp → Bool
  | .ret _ | .jmp .. | .tailCall .. => true
  | .letVal _ r body _ =>
    (match r with
     | .prim .. | .atom .. | .directCall .. => true
     | .runtimeCall (.numeric op) _ =>
       [.add,.sub,.mul,.div,.mod,.eq,.lt,.le,.shl,.shr,.band,.bor,.bxor].contains op
     | _ => false) && scalarBody body
  | .jp _ _ b e | .ifScalar _ b e => scalarBody b && scalarBody e
  | _ => false

inductive PluginError where
  | frontend (err : EraseError)
  | invalidBundle (msg : String)
  | unsupportedABI
  | emissionFailed
  deriving Repr

/-- Keep both replay witnesses with the module that was actually lowered.
    There is no unchecked constructor for certified payloads. -/
structure LeanDynlibPlugin where
  symbol : String
  arity : Nat
  ir : SinterModule
  xcode : ByteArray
  xwit : X64.X64ModWitness
  acode : ByteArray
  awit : Arm64.Arm64ModWitness
  xok : checkNativeModuleX64 ir xcode xwit = true
  aok : checkNativeModuleArm64 ir acode awit = true

namespace LeanDynlibPlugin

def so (p : LeanDynlibPlugin) : ByteArray :=
  let stub := x64Adapter p.arity
  let code := (stub.write (CodeBuf.empty (stub.length + p.xcode.size))).put p.xcode
  Sinter.Object.Elf64Host.writeHostElf64So [⟨p.symbol,0,code.size⟩] code.bytes

def dylib (p : LeanDynlibPlugin) : ByteArray :=
  let stub := arm64Adapter p.arity
  let code := (stub.write (CodeBuf.empty (stub.length + p.acode.size))).put p.acode
  Sinter.Object.MachO64Host.writeHostMachO64Dylib ("@rpath/lib" ++ p.symbol ++ ".dylib")
    [⟨p.symbol,0⟩] code.bytes

/-- Add the C adapter as its own procedure in the file symbol table. -/
def symbolSo (p : LeanDynlibPlugin) : ByteArray :=
  let stub := x64Adapter p.arity
  let code := (stub.write (CodeBuf.empty (stub.length + p.xcode.size))).put p.xcode
  let names := Sinter.Object.DebugSym.procedures p.ir (p.xwit.funcs.map (·.entryOff)) p.xcode.size stub.length
  (Sinter.Object.DebugSym.hostElf [⟨p.symbol,0,stub.length⟩] code.bytes
    (#[ (p.symbol,0,stub.length.toUInt64) ] ++ names)).getD ByteArray.empty

def symbolDylib (p : LeanDynlibPlugin) : ByteArray :=
  let stub := arm64Adapter p.arity
  let code := (stub.write (CodeBuf.empty (stub.length + p.acode.size))).put p.acode
  let names := Sinter.Object.DebugSym.procedures p.ir (p.awit.funcs.map (·.entryOff)) p.acode.size stub.length true
  (Sinter.Object.DebugSym.hostMach ("@rpath/lib" ++ p.symbol ++ ".dylib")
    [⟨p.symbol,0⟩] code.bytes names).getD ByteArray.empty

end LeanDynlibPlugin

/-- Only the arena-free tagged plugin ABI promises that inputs and all
    intermediates fit in immediate words. Use the straight-line operations
    under that contract. Linked programs retain the promotion edges. -/
def pluginScalars (index : Nat → Nat) : AnfExp → AnfExp
  | .letVal i rhs b rep =>
    let rhs := match rhs with
      | .directCall f xs => .directCall (index f) xs
      | .runtimeCall (.numeric op) [x,y] =>
        match op with
        | .add => .prim .add x y
        | .sub => .prim .sub x y
        | .mul => .prim .mul x y
        | .div => .prim .div x y
        | .mod => .prim .mod x y
        | .eq => .prim .eq x y
        | .lt => .prim .lt x y
        | .le => .prim .le x y
        | .band => .prim .bitAnd x y
        | .bor => .prim .bitOr x y
        | .bxor => .prim .bitXor x y
        | _ => rhs
      | _ => rhs
    .letVal i rhs (pluginScalars index b) rep
  | .tailCall f xs => .tailCall (index f) xs
  | .jp j ps t e => .jp j ps (pluginScalars index t) (pluginScalars index e)
  | .ifScalar c t e => .ifScalar c (pluginScalars index t) (pluginScalars index e)
  | e => e

/-- A scalar loop may block whole-cone specialization. Replay the entry
    separately, then retain only the first-order procedures reachable
    from it. No function values can survive the scalar ABI check. -/
private def scalarPlugin (m : AnfModule) : Option AnfModule := do
  let permitted := fun d : AnfFunDecl =>
    d.params.length ≤ 5 && d.layout.isEmpty && scalarBody d.body
  if m.funcs.all permitted then
    return {m with funcs := m.funcs.map fun d => {d with body := pluginScalars id d.body}}
  guard (m.funcs.all fun d => d.layout.isEmpty)
  let first := (Specialize.optimizeEntries m []).1
  let graph := (first.funcs.map (Inline.edges ·.body)).toArray
  let seen := (Inline.dfs graph graph.size ⟨Array.replicate graph.size false,[]⟩ first.entryFunc).seen
  let ids := (List.range graph.size).filter fun i => seen[i]?.getD false
  guard (ids.head? == some 0)
  let ds ← ids.mapM fun i => do
    let d ← first.funcs[i]?
    guard (permitted d && (Inline.edges d.body).all ids.contains)
    return {d with body := pluginScalars ids.idxOf d.body}
  return ⟨ds,0⟩

/-- Compile an arena-free entry with at most five tagged scalar arguments.
    Callers must use the small-value representation and stay within its
    arithmetic range. The adapter has no arbitrary-precision runtime.
    The frontend's first result has already passed optimizeAnf. RC is
    regenerated after removing boxes. The 400-byte cap leaves room for
    the install name and all load commands before the Mach-O code offset. -/
def buildLeanDynlibPlugin (env : KEnv) (entry : KName) (fuel : Nat := 256) :
    Except PluginError LeanDynlibPlugin := do
  -- Wide primitives can require the runtime before a layout is emitted.
  -- The arena-free adapter cannot service either kind of ABI failure.
  let (m,_) ← (compileKernelToAnf env entry fuel false).mapError fun
    | .runtimeRequired => PluginError.unsupportedABI
    | err => .frontend err
  let opt := UnboxContify.unboxContify m
  let some top := opt.funcs.head? | throw .unsupportedABI
  let sym := mangleLeanSymbol entry
  if opt.entryFunc != 0 || sym.utf8ByteSize > 400 || !taggedABI env entry top.params.length then
    throw .unsupportedABI
  let some small := scalarPlugin opt | throw .unsupportedABI
  let ir := Sinter.Opt.mapFrom 0 Sinter.Core.prepareNative (lowerAnfToSinterModule (perceusCompileModule small))
  let .isTrue checked := (inferInstance : Decidable (checkModuleWfFast ir = true)) | throw .emissionFailed
  have wf := (congrFun checkModuleWf_eq_fast ir).trans checked
  let some ⟨(xc,xw),hx⟩ := (X64.emitModuleX64OfWf ir wf).attach | throw .emissionFailed
  let some ⟨(ac,aw),ha⟩ := (Arm64.emitModuleArm64OfWf ir wf).attach | throw .emissionFailed
  return ⟨sym,top.params.length,ir,xc,xw,ac,aw,
    X64.emitModuleX64_certified ir wf hx,Arm64.emitModuleArm64_certified ir wf ha⟩

def buildLeanDynlibFromBin (slab : ByteArray) (entry : KName) : Except PluginError LeanDynlibPlugin :=
  (decodeKEnvBin slab).mapError PluginError.invalidBundle |>.bind (buildLeanDynlibPlugin · entry)

def sampleName := KName.mkStr2 "Mach" "bump"

def sampleLeanPlugin : KEnv :=
  let n := KExpr.const (KName.mkSimple "Nat") []
  let x := KName.mkSimple "x"
  let ty := KExpr.forallE x n n
  let helper := KName.mkStr2 "Mach" "inc"
  { decls := [
      .defn helper [] ty (.lam x n (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") [])
        [.bvar 0,.lit (.natVal 1)])),
      .defn sampleName [] ty (.lam x n (.app (.const helper []) (.app (.const helper []) (.bvar 0)))) ] }

def samplePlugin := buildLeanDynlibPlugin sampleLeanPlugin sampleName

private def u64Entry := KName.mkSimple "u64Inc"

private def u64PluginEnv : KEnv :=
  let u64 := KExpr.const (KName.mkSimple "UInt64") []
  let x := KName.mkSimple "x"
  { decls := [.defn u64Entry [] (.forallE x u64 u64)
      (.lam x u64 (KExpr.mkApps (.const (KName.mkStr2 "UInt64" "add") [])
        [.bvar 0, .lit (.natVal 1)]))] }

private def wideHelperEntry := KName.mkSimple "natViaU64"

private def wideHelperPluginEnv : KEnv :=
  let nat := KExpr.const (KName.mkSimple "Nat") []
  let u64 := KExpr.const (KName.mkSimple "UInt64") []
  let x := KName.mkSimple "x"
  let h := KName.mkSimple "u64Bump"
  { decls := [
      .defn h [] (.forallE x u64 u64)
        (.lam x u64 (KExpr.mkApps (.const (KName.mkStr2 "UInt64" "add") [])
          [.bvar 0, .lit (.natVal 1)])),
      .defn wideHelperEntry [] (.forallE x nat nat)
        (.lam x nat (.app (.const (KName.mkStr2 "UInt64" "toNat") [])
          (.app (.const h []) (.app (.const (KName.mkStr2 "UInt64" "ofNat") []) (.bvar 0))))) ] }

set_option maxRecDepth 65536 in
/-- #tooth A `Nat → Nat` entry calling a wide `UInt64` helper cannot run under
    the arena-free plugin lowerer (which drops `wideArgs`); refuse with `unsupportedABI`. -/
theorem tooth_wide_helper_plugin_refused :
    (match buildLeanDynlibPlugin wideHelperPluginEnv wideHelperEntry with
     | .error .unsupportedABI => true
     | _ => false) = true := by decide +kernel

set_option maxRecDepth 65536 in
/-- #tooth The direct UInt64 ABI passes raw 10. A tagged entry would
    interpret it as 5 and return 13. Refuse before either emitter. -/
theorem tooth_u64_plugin_refused :
    (match buildLeanDynlibPlugin u64PluginEnv u64Entry with
     | .error .unsupportedABI => true
     | _ => false) = true := by decide +kernel

/-- #tooth Validate both sides of the arrow and the lowered arity. -/
theorem tooth_mixed_signature_refused :
    let nat := KExpr.const (.mkSimple "Nat") []
    let scalar := fun name => KExpr.const (.mkSimple name) []
    let arrow := KExpr.forallE (.mkSimple "x")
    taggedSignature {} 1 (arrow nat (scalar "Bool")) = false ∧
    taggedSignature {} 1 (arrow (scalar "UInt32") nat) = false ∧
    taggedSignature {} 1 (arrow nat (scalar "UInt8")) = false ∧
    taggedABI sampleLeanPlugin sampleName 0 = false ∧
    taggedABI sampleLeanPlugin sampleName 2 = false := by decide +kernel

theorem sample_nullary_singleton_abi :
    let name := KName.mkSimple "Token"
    let ctor := KName.mkStr2 "Token" "mk"
    let ty := KExpr.const name []
    let env : KEnv := { decls := [
      .indBlock [⟨name, [], .sort (.succ .zero), [name], [ctor], 0, 0, false, 0⟩]
        [⟨ctor, [], ty, name, 0, 0, 0⟩] []] }
    taggedSignature env 1 (.forallE (.mkSimple "x") ty ty) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
/-- Exercise both helper calls using the tagged Lean input and result. -/
theorem sample_nat_plugin_round_trip :
    (match samplePlugin with
     | .ok p =>
       match evalModule 64 p.ir [tagScalar 10] #[] with
       | some (.returned v _ _) => v == tagScalar 12 && untagScalar v == 12
       | _ => false
     | _ => false) = true := by decide +kernel

/-- #tooth. Both refusals happen at erasure, before either emitter runs. -/
theorem tooth_unsupported_declaration :
    buildLeanDynlibPlugin envClassicalChoice (.mkSimple "badNoncomp") =
      .error (.frontend (.noncomputableChoice (.mkStr2 "Classical" "choice"))) ∧
    (match buildLeanDynlibPlugin envUnprovedCsimpMissing (.mkSimple "entryMain") with
     | .error (.frontend (.unprovedCsimp ..)) => true | _ => false) = true ∧
    scalarBody (.letVal 0 (.ctorBox 1 []) (.ret (.var 0))) = false ∧
    (match buildLeanDynlibFromBin ByteArray.empty sampleName with
      | .error (.invalidBundle _) => true | _ => false) = true := ⟨rfl,rfl,rfl,rfl⟩

/-- Build a certified arena-free `--load-dynlib` plugin directly from raw `.olean` v4 bytes! -/
def buildLeanDynlibFromOlean (bin : ByteArray) (entry : KName) : Except PluginError LeanDynlibPlugin :=
  match decodeOleanToKEnv bin with
  | .error err => .error (.invalidBundle err.describe)
  | .ok env    => buildLeanDynlibPlugin (OleanLower.prepare env) entry

private theorem ok_of_toOption {ε α : Type} {x : Except ε α} {a : α}
    (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | error => contradiction
  | ok b => exact congrArg Except.ok (Option.some.inj h)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
/-- Exact `.olean` v4 → `KEnv` round-trip witness recovering `sampleLeanPlugin` byte-for-byte
    (including `Expr.mdata` unwrapping and shared compacted DAG nodes). -/
theorem samplePluginOleanV4_decodes_eq_sampleLeanPlugin :
    decodeOleanToKEnv OleanTestBuilder.samplePluginOleanV4 = .ok sampleLeanPlugin := by
  refine (congrFun decodePacked_eq OleanTestBuilder.samplePluginOleanV4).trans ?_
  apply ok_of_toOption
  decide +kernel

theorem buildLeanDynlibFromOlean_of_decode {bin : ByteArray} {env : KEnv} (entry : KName)
    (h : decodeOleanToKEnv bin = .ok env) :
    buildLeanDynlibFromOlean bin entry = buildLeanDynlibPlugin (OleanLower.prepare env) entry := by
  unfold buildLeanDynlibFromOlean
  rw [h]

end Sinter.Frontend.OleanPlugin
