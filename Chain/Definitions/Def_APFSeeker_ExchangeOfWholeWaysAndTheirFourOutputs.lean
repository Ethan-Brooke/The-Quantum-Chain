/-
APF Foundation Ledger — private research, Seeker 232
name: APFSeeker_ExchangeOfWholeWaysAndTheirFourOutputs
title: Exchange the whole inputs and transport the two off diagonal outputs with them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 568, Auditor 206, Seeker 132, 222 and 231A.
statement: Exchange the whole inputs and transport the two off diagonal outputs with them.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_a_reading_forgets_which_way_turned_in_context_exactly_if_it_factors_through_the_fold

set_option autoImplicit false

namespace Seeker.Self232

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFOccupant.RankFour
open Seeker.Mixed231

def flipBlock (x : Joint) : Joint := ⟨x.a, x.c, x.b, x.d⟩

def exchange (x : Raw4) : Raw4 :=
  ⟨flipBlock x.b00, flipBlock x.b10, flipBlock x.b01, flipBlock x.b11⟩

def transposeOut (z : Joint2) : Joint2 :=
  (numOf (top z.1) (top z.2), numOf (bottom z.1) (bottom z.2))

/-- If the reading's labels change on exchange, compare the transported answers. -/
def respectsSwap {T : Type*} (R : Raw4 → T) (swap : T → T) : Prop :=
  ∀ x, R (exchange x) = swap (R x)

end Seeker.Self232
