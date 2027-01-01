-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.Dictionary

/-! The domain of one constructor field can be projected without constructing
    the remaining telescope. Exercise both de Bruijn rebinding and the
    distinction between a generic storage slot and its instantiated value. -/
set_option autoImplicit false
namespace ProjectionSlots
open Sinter.Frontend TypedCore

private def owner := KName.mkSimple "Packet"
private def ctor := KName.str owner "mk"
private def type0 := KExpr.sort (.succ .zero)
private def all := KExpr.forallE .anonymous
private def box (α : KExpr) := KExpr.app (.const owner []) α
private def equality (a x y : KExpr) :=
  KExpr.mkApps (.const (.mkSimple "Eq") [.succ .zero]) [a,x,y]

-- Packet (α : Type) (first : α) (same : ∀ k : α, k = first).
private def signature :=
  all type0 (all (.bvar 0) (all (all (.bvar 1) (equality (.bvar 2) (.bvar 0) (.bvar 1)))
    (box (.bvar 2))))
private def fields : KCtorVal := ⟨ctor, [], signature, owner, 0, 1, 2⟩
private def block : KIndTypeVal := ⟨owner, [], all type0 type0, [owner], [ctor], 1, 0, false, 0⟩
private def env : CompileEnv := ({decls := [.indBlock [block] [fields] []]} : KEnv)
private def word := KExpr.const (.mkSimple "UInt64") []

-- The outer object and parameter both shift under the dependent binder.
example : (projectionSlot? env owner 1 (.bvar 0) (box (.bvar 2))).map Slot.ty =
    some (all (.bvar 2) (equality (.bvar 3) (.bvar 0) (.proj owner 0 (.bvar 1)))) := by
  decide +kernel

#guard (projectionSlot? env owner 0 (.bvar 3) (box word)).any fun s =>
  !s.storage.wide && s.value.wide && s.ty == word
#guard (projectionSlot? env owner 2 (.bvar 3) (box word)).isNone
#guard (projectionSlot? env (.mkSimple "Other") 1 (.bvar 3) (box word)).isNone

-- A missing input to this low-level API must keep the old telescope
-- behavior. The actual domain at the partial application is still first.
example : (projectField? env signature 2 [word]).map Slot.ty = some word := by
  decide +kernel
#guard (projectField? env signature 3 [word, .bvar 0]).isNone
#guard (projectField? env signature 1 [word, .bvar 0, .bvar 1]).isNone

-- Simultaneous substitution also preserves open references in a let.
private def openTy :=
  all type0 (all type0 (all (.letE .anonymous (.bvar 2) (.bvar 0)
    (.app (.bvar 2) (.bvar 0))) type0))
example : (projectField? env openTy 2 [.bvar 4, .bvar 3]).map Slot.ty =
    some (.letE .anonymous (.bvar 0) (.bvar 3) (.app (.bvar 5) (.bvar 0))) := by
  decide +kernel

-- The second optimization can only reuse a dictionary decision within
-- its original environment and with the same operational permissions.
example (kernel : CompileEnv) (allow : KName → Bool) (decls : List KDecl) (body : KExpr) :
    OleanLower.prepareIndexed kernel allow (OleanLower.StateBind.table kernel allow decls) body =
      OleanLower.prepareWith kernel allow body :=
  congrFun (OleanLower.prepareIndexed_eq kernel allow _) body

#print axioms Sinter.Frontend.TypedCore.projectField?_constructor
end ProjectionSlots
