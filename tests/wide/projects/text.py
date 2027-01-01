# SPDX-License-Identifier: AGPL-3.0-only
"""Document processing and format-conversion clients of pinned Lean modules.

The UTF-8 sources are original clients. The SHA-256 digests identify the
external Lean files in build order. Each expected value is the pinned stock
Lean response to bench 17, recorded before running Sinter.
"""


def _case(repo, rev, digest, n, expected, description, source):
    return dict(
        repo=repo, rev=rev, units=list(digest), digest=digest, family="text",
        n=n, small=17, expected=expected, description=description, source=source.lstrip(),
    )


CASES = {
    "csv-quoted-roundtrip": _case(
        "Proven-Commons/csv",
        "9d15dc85f786e7b99b2bb6c6e6b72db79ee1c9b4",
        {
            "Csv/Value": "644ed9619234436a1349d581713083013382882a77bcf33637e3d64ef975dc87",
            "Csv/Parse": "250ba1d80887aaff688bbc8e214f15c8a0edc43686db6e21cee6b124f8abeaa3",
        },
        8_700, 890_986_394,
        "Serialize and reparse multirow records with embedded quotes, commas and line breaks.",
        r"""
import Csv.Parse

def batch (i h : Nat) : Nat :=
  let rows : Csv.Doc := (List.range (3 + i%5)).map fun j =>
    let key := (toString (i*10+j)).toList
    let note := if (h+j)%3 == 0 then "abc,def" else "λ\"field\"\r\nnew"
    [key,note.toList,[],(toString ((h+37*j)%10007)).toList]
  let encoded := Csv.print rows
  match Csv.parse encoded with
  | none => 0
  | some out =>
    out.foldl (fun a cols =>
      cols.foldl (fun b text =>
        text.foldl (fun c x => (33*c+x.toNat)%1000000007) (b+text.length)) a)
      (h + encoded.length)

def bench (n : Nat) : Nat :=
  (List.range n).foldl (fun h i => batch i h) 71
""",
    ),
    "toml-configuration": _case(
        "Proven-Commons/toml",
        "e38687b8c0c2c377e46c5a9d9c2e87d7200fe1df",
        {
            "Toml/Value": "6f93d7cee954373611a780022f42dad3182aaecbc1241848e4f7cb003ee06066",
            "Toml/Parse": "89122ac32eaea52679efb60a37359dbf7511ffffdef193110b003d1b9e1de6d1",
        },
        9_000, 102_467_261,
        "Parse and canonically print a configuration with tables, arrays, comments and dates.",
        r"""
import Toml.Parse

def settings (i h : Nat) : Nat :=
  let user := toString ((h+17*i)%65536)
  let first := "title = \"report" ++ user ++ "\"\nitems = [2, 5, 7]\n"
  let sectionText := "\n[cache]\ncreated = 2024-02-29\n# generated\nsize = " ++ user ++ "\n"
  let extra := if i%11 == 7 then "size = 500\n" else "on = true\n"
  match Toml.parseDoc (first ++ sectionText ++ extra) with
  | none => (h*7+13)%1000000007
  | some tree =>
    (Toml.printDoc tree).foldl (fun a c => (a*31+c.toNat)%1000000007) h

def bench (n : Nat) : Nat :=
  (List.range n).foldl (fun h i => settings i h) 73
""",
    ),
    "base64-packets": _case(
        "predictable-machines/lean4-base64",
        "0f457b464797b5c4bde04548307f02f58ffebbd5",
        {
            "Base64/Encode": "a811a4ba5d536c10fe26677e12b248a772679a34c3cf98ba3ba5e3ebfbca02db",
            "Base64/Decode": "6922753d963cd93f7b2ccbf76179f18d57397ef1fd753b33ec060fe2101e5eb9",
        },
        11_000, 866_063_053,
        "Encode variable-length byte packets and decode both padded and URL-safe representations.",
        r"""
import Base64.Encode
import Base64.Decode

def packet (i h : Nat) : Nat :=
  let bytes : ByteArray := ⟨(Array.range ((i+1)%49)).map fun j => (i+j*131+h).toUInt8⟩
  let wire := if i%2 == 0 then Base64.encode bytes else Base64.encodeUrl bytes
  let input := if i%13 == 5 then wire ++ "!" else " \r\n" ++ wire
  match Base64.decode input with
  | none => (h+91)%1000000007
  | some out =>
    let a := wire.foldl (fun s c => (s*17+c.toNat)%1000000007) h
    out.foldl (fun s b => (s*29+b.toNat)%1000000007) a

def bench (n : Nat) : Nat :=
  (List.range n).foldl (fun h i => packet i h) 11
""",
    ),
    "hangul-database": _case(
        "fgdorais/lean4-unicode-basic",
        "dcda13a3916bacb2a4117180eec6d3fc2db4ac24",
        {
            "UnicodeBasic/Hangul": "55f686055c7a3d6a046f03fb194a1ea08e1d5173984fb845c096f5ec1de3e3f1",
        },
        910_000, 611_343_096,
        "Classify and decompose Unicode Hangul syllables, project their Romanized short names and Jamo.",
        r"""
import UnicodeBasic.Hangul

def syllables : Nat → Nat → Nat
  | 0,h => h
  | n+1,h =>
    let cp := (0xAB00 + (n*103+h)%11800).toUInt32
    let a := match Unicode.Hangul.getSyllable? cp with
      | none => h+7
      | some value =>
        let ending := match value.getTChar? with
          | none => 0
          | some t => t.toNat
        let components := value.getLChar.toNat + 3*value.getVChar.toNat + 5*ending
        value.getShortName.foldl (fun a ch => (a*37+ch.toNat)%1000000007) (h+components)
    syllables n (a%1000000007)

def bench (n : Nat) : Nat := syllables n 19
""",
    ),
    "command-lines": _case(
        "leanprover/lean4-cli",
        "34f029c3662d55f9d83b8231c636030769aaa555",
        {
            "Cli/Basic": "e325b55b12eca6a94bd44d591c10f019b7ba130c33d0c3c6680ba392c26654d7",
        },
        16_000, 574_125_178,
        "Parse a typed command with required arguments, flag values, positional tails and invalid invocations.",
        r"""
import Cli.Basic

open Cli

def spec : Cmd :=
  .init { name := "render", parentNames := #[], version? := none, description := "Render"
          flags := #[Flag.paramless (some "v") "verbose" "Verbose",
                     {shortName? := some "j", longName := "jobs", description := "Jobs", type := Nat}]
          positionalArgs := #[{name := "file", description := "Input", type := String}]
          variableArg? := some {name := "tags", description := "Tags", type := String} }
    (fun _ => pure 0) #[] none

def parseArgs (i h : Nat) : Nat :=
  let count := if i%13 == 3 then "bad" else toString (1+(h+i)%32)
  let flags := if i%3 == 0 then ["-v","-j",count] else ["--jobs=" ++ count]
  let path := "scene-" ++ toString (h%100003)
  let args := flags ++ [path] ++ (List.range (i%5)).map (fun j => "tag" ++ toString j)
  match spec.parse args with
  | .error _ => (h*17+13)%1000000007
  | .ok (_,p) =>
    let jobs := ((p.flag? "jobs").bind (fun f => f.as? Nat)).getD 0
    let v := if p.hasFlag "verbose" then 17 else 0
    let fields := p.positionalArgs ++ p.variableArgs
    fields.foldl (fun s a =>
      a.value.foldl (fun b c => (b*37+c.toNat)%1000000007) s) (h+v+jobs)

def bench (n : Nat) : Nat :=
  (List.range n).foldl (fun h i => parseArgs i h) 13
""",
    ),
    "xml-catalog": _case(
        "typednotes/linen",
        "332b155aa7de9206ac6975098adff2d28aedac07",
        {
            "Linen/Text/XML": "bc4994be42385f8d0b38920bea26f2d964477cd21a920c83c98062ff34c34e58",
        },
        5_500, 557_114_346,
        "Read XML catalogs, query attributes and child text by local name, and retain decoded entities.",
        r"""
import Linen.Text.XML

def catalog (i h : Nat) : Nat :=
  let rows := (List.range (2 + i%4)).map fun j =>
    "<item id='" ++ toString ((h+31*j)%4000) ++ "'><name>R&amp;D &#x3B1; " ++
      toString (i+j) ++ "</name></item>"
  let doc := "<catalog><!--items-->" ++ String.join rows ++ "</catalog>"
  match Text.XML.parse doc with
  | .error _ => 0
  | .ok top =>
    (top.named "item").foldl (fun a row =>
      let name := (row.childText "name").getD ""
      let key := (row.attr "id").getD ""
      (key ++ name).foldl (fun b c => (b*19+c.toNat)%1000000007) a) h

def bench (n : Nat) : Nat :=
  (List.range n).foldl (fun h i => catalog i h) 41
""",
    ),
    "xml-serialize": _case(
        "scidonia/lexpat",
        "eea94caf270958a873bfa05599d71f2a2b3c9cfa",
        {
            "LexPat/Types": "2bac9da8e2aa864b70fd31a67b91f74945cb79f253cfdf9bafd3e814f7cd0763",
            "LexPat/Lexer": "8faacba18376a112486707708a6616acdd289ac668fb5abdc892b9f4141a0d89",
            "LexPat/Writer": "b20bf11281c12d995e97eb6998552f720e27f9db1b1341712f63c0518cbd760b",
        },
        10_500, 582_166_444,
        "Serialize nested XML elements to UTF-8 with text escapes, attribute escapes and a byte limit.",
        r"""
import LexPat.Writer

open LexPat.Writer

def renderTree (i h : Nat) : Nat :=
  let nodes := (Array.range (2+i%5)).map fun j =>
    Node.element {name := "entry", attributes := #[("id", toString (j+h%7919)),("note","x&\"y")]
                  children := #[.text ("α<β & " ++ toString (i+j)),.element {name := "stop"}]}
  let root := Element.mk "inventory" #[] nodes
  let limit := if i%11 == 1 then 45 else 8192
  match serialize limit root with
  | .ok bytes => bytes.foldl (fun a b => (31*a+b.toNat)%1000000007) h
  | .error (.limitExceeded k) => (h + k)%1000000007
  | .error _ => 0

def bench (n : Nat) : Nat :=
  (List.range n).foldl (fun h i => renderTree i h) 3
""",
    ),
    "markdown-transform": _case(
        "paulbutcher/lean-markdown",
        "4ddcd8ae1537861206df505c6e5f63e533597205",
        {
            "CommonMark/Ast": "984ad5bd8ce3d02ee4c291c047339803d9928abb83086c29cb923b7bd73e27df",
        },
        32_000, 619_442_521,
        "Rewrite nested CommonMark links and fold an outline with headings, lists and quotes.",
        r"""
import CommonMark.Ast

open CommonMark

def updateInline (base : String) : Inline → Inline
  | .link dest title body => .link (base ++ dest) title body
  | .text s => if s.length > 5 then .strong [.text s] else .text s
  | other => other

def indexInline (h : Nat) : Inline → Nat
  | .link dest _ _ => dest.foldl (fun a c => (a*37+c.toNat)%1000000007) h
  | .strong _ => h + 17
  | .text s => h + s.length
  | .code s => h + 3*s.length
  | _ => h+1

def outline (i h : Nat) :=
  let items : List (List Block) := (List.range (2+i%7)).map fun j =>
    let k := toString ((h+97*j)%1009)
    let label := Inline.emph [.text ("section-" ++ k)]
    [.paragraph [.link ("#" ++ k) none [label],.softBreak,.code k]]
  let doc : Document := [.heading 1 [.text "Notes"], .blockQuote [.list (.bullet '-') true items]]
  let body := Document.mapInline (updateInline ("pages/" ++ toString i)) doc
  Document.fold indexInline (fun a _ => (a*11+7)%1000000007) h body

def bench (n : Nat) : Nat :=
  (List.range n).foldl (fun h i => outline i h) 37
""",
    ),
}
