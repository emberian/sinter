/- SPDX-License-Identifier: AGPL-3.0-only -/
module
public section
namespace UpfrontBad
@[expose] def slow (x : UInt64) := x
@[expose] def fast (x : UInt64) := x
-- The ordinary public module has no proof term for this replacement.
@[csimp] theorem stripped : slow = fast := rfl
end UpfrontBad
