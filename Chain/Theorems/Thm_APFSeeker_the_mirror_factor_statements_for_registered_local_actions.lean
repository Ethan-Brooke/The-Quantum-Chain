/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_mirror_factor_statements_for_registered_local_actions
title: Mirror factor in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, MirrorFactor146.lean and its original source and build records.
statement: Establishes mirror factor results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheMirrorFactorForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFOne.TicksBeforePair (site)

open Seeker.TwoHomes145 (remote)

namespace Seeker.Exchange146

theorem mirrorProduct (m : Seeker.Contact.Memory) : (mirrorEnd m).1.2 =
    TwoWaysGrid.pairF Split146.rightPacket reflectedPacket := by
  change CornerScalar.field (-1,0) (flipField (Split146.endpoint m).1.2) = _
  rw [Split146.product]
  funext p q
  by_cases hp : p = remote <;> by_cases hq : q = site <;>
    simp [CornerScalar.field,CornerScalar.joint,CornerScalar.num,flipField,TwoWaysGrid.swapJ,
      TwoWaysGrid.pairF,TwoWays.pairOf,TwoWays.cmul,Split146.leftPacket,Split146.rightPacket,
      reflectedPacket,hp,hq]

theorem mirrorCorner (m : Seeker.Contact.Memory) :
    (mirrorEnd m).1.2 remote site = (⟨-32,0,0,0⟩,⟨0,0,0,0⟩) := by
  rw [mirrorProduct]
  simp [TwoWaysGrid.pairF,Split146.rightPacket,reflectedPacket,TwoWays.pairOf,TwoWays.cmul]

end Seeker.Exchange146
