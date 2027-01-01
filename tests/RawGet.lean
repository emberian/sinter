-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.BuiltinTable
open Sinter.Frontend

private def approved : KName := .str (.mkStr3 "String" "Pos" "Raw") "get!"
#guard useLeanBody approved "lean_string_utf8_get_bang"
#guard !useLeanBody approved "lean_string_utf8_get"
#guard !useLeanBody (.mkSimple "get!") "lean_string_utf8_get_bang"
#guard builtinTablesValid

-- The kernel definitions use the same checked list traversal.
-- This makes no claim about the C runtime's invalid-input panic.
example (s : String) (p : String.Pos.Raw) :
    String.Pos.Raw.get! s p = String.Pos.Raw.get s p := rfl
