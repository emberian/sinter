-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationLookup

set_option autoImplicit false
namespace LookupTest

def table := "zq1\x00\x7f"
def alias := table
def sample (i j : Nat) :=
  let p : String.Pos.Raw := ⟨i⟩
  (p.get alias, p.get? "foo", p.get! "abcd", String.Pos.Raw.get alias ⟨j⟩)

def dynamic (s : String) (p : String.Pos.Raw) := p.get? s
def emptyTable (p : String.Pos.Raw) := p.get ""
def unicode (p : String.Pos.Raw) := p.get! "aβλ"
def multibyte (p : String.Pos.Raw) := p.get? "🐈"
def externalImpl := "β"
@[implemented_by externalImpl] def importedTable := "ab"
def redirected (p : String.Pos.Raw) := p.get importedTable
def tooLarge (p : String.Pos.Raw) := p.get "0123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789"

open Lean Meta Elab Command Sinter.Elab Sinter.Core.Observation in
run_cmd liftTermElabM do
  let g := ObservationLookup.strategy
  let .defnInfo d ← getConstInfo ``sample | failure
  unless g.candidate (← getEnv) d do throwError "missed literal or alias"
  let (v,h) ← g.plan d
  for op in [``Lookup.get,``Lookup.bang,``Lookup.optional] do
    unless (v.find? (·.isConstOf op)).isSome do throwError "missing {op}"
  for op in [``String.Pos.Raw.get,``String.Pos.Raw.get!,``String.Pos.Raw.get?] do
    if (v.find? (·.isConstOf op)).isSome then throwError "original walk {op} survived"
  Lean.addDecl (.defnDecl {name := `LookupTest.fast,levelParams := [],type := d.type,
                           value := v,hints := .abbrev,safety := .safe})
  let t ← mkEq (mkConst ``sample) (mkConst `LookupTest.fast)
  Lean.addDecl (.thmDecl {name := `LookupTest.link,levelParams := [],type := t,value := h})
  for ax in ← collectAxioms `LookupTest.link do
    unless ax == ``propext || ax == ``Quot.sound || (← collectAxioms ``sample).contains ax do
      throwError "unexpected axiom {ax}"
  for name in [``dynamic,``emptyTable,``unicode,``multibyte,``tooLarge,``redirected] do
    let .defnInfo bad ← getConstInfo name | failure
    if g.candidate (← getEnv) bad || (← observing? (g.plan bad)).isSome then
      throwError "unexpected lookup on {name}"

example : sample = fast := link

open Sinter.Core.Observation
#guard Lookup.optional table ⟨3⟩ == some '\x00'
#guard Lookup.get table ⟨4⟩ == '\x7f'
#guard Lookup.bang table ⟨1⟩ == 'q'
#guard Lookup.optional table ⟨5⟩ == none
#guard Lookup.optional table ⟨2^80⟩ == none
#guard Lookup.get table ⟨2^80⟩ == String.Pos.Raw.get table ⟨2^80⟩
#guard !Lookup.check ['a','β']
end LookupTest
