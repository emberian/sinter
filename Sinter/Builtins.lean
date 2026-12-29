-- SPDX-License-Identifier: AGPL-3.0-only
/-! Direct-style compiler intrinsics. Ordinary Lean evaluation models a
    disconnected scheduler. Sinter recognizes saturated calls before
    unfolding these definitions. -/
namespace Sinter

/-- Publish a tagged value to the tracing collector. -/
@[noinline] def promoteShared {α : Type} (value : α) : α := value

namespace Domain

/-- A successful send transfers the unique boxed packet, returning empty.
    A refused send returns the packet to its caller. -/
inductive TransferPacket (α : Type) where
  | empty
  | full (value : α)

@[noinline] def sendLinear {α : Type} (_src _dst : Nat) (p : TransferPacket α) :
    TransferPacket α := p

@[noinline] def recvLinear {α : Type} (_dst : Nat) : TransferPacket α := .empty

end Domain

/-- Perform on a scheduler-selected one-shot continuation. A stale or
    already consumed ticket returns zero. -/
@[noinline] def Effect.perform (_id _fiber _generation _arg : Nat) : Nat := 0

end Sinter
