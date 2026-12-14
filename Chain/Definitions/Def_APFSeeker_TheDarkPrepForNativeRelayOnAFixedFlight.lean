/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 157
name: APFSeeker_TheDarkPrepForNativeRelayOnAFixedFlight
title: Dark prep in the native relay on a fixed flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 157, DarkPrep157.lean and its original source and build records.
statement: Defines dark prep data for native relay on a fixed flight, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_original_knock_can_turn_the_incoming_field_before_the_same_four_lap_crossing

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

open APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room)

namespace Seeker.DarkPrep157

/-- The remote receiver at the coordinates of TwoHomes145.remote. -/
abbrev remote : V3 := ⟨0,0,2⟩

def Supported (F : JField) (n : ℤ) : Prop :=
  ∀ p q, p.x % 2 ≠ n % 2 → F p q = zeroJ

end Seeker.DarkPrep157
