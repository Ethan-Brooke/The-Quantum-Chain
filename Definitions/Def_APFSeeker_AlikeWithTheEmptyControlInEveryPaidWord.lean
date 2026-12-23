/-
name: APFSeeker_AlikeWithTheEmptyControlInEveryPaidWord
title: Alike with the empty control in every paid word
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: silent, pulse. And the bit read of it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheSquareOfTheSignalOverTheReference
import Theorems.Thm_APFSeeker_At_home_the_square_of_signal_over_reference_is_one_for_two_signs_that_agree_and_nothing_for_two_opposed_and_four_separate_deliveries_give_the_product_of_the_settings

set_option autoImplicit false

noncomputable section

namespace Seeker.Link371

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open UnitSeats096 (Seat index)

open UnitInlet096 (selected readPort)

open UnitReturn096 (fees twice)

open UnitTests096 (ask)

open UnitSeats096 (val)

open scoped Classical

/-- The control omits both input settings. Compare the whole paid future
at the common post-merge cut, including the records spent reaching it. -/
def silent (C : NNReal) (a b : Seat) : Prop :=
  ∀ {g : Ctx} (u : Word Fr gTwo g),
    InClass C gTwo source ⟨_,(selected a b).append u⟩ ↔
    InClass C gTwo source ⟨_,(selected 1 1).append u⟩

def pulse (C : NNReal) (x y : Bool) : ℝ :=
  if silent C (seat x) (seat y) then 0 else 1

variable (C : NNReal) (h : 5 ≤ cap C gTwo)

include h

end Seeker.Link371
