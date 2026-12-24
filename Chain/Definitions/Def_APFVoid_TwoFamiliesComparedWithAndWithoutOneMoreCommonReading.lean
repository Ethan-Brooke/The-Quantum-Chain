/-
name: APFVoid_TwoFamiliesComparedWithAndWithoutOneMoreCommonReading
title: Two families compared with and without one more common reading
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 054, what the 096 reference can still tell once two families are one form (Closet void/forms-096), 23 December 2026, 21:15. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: seat, stable, bill. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoGateOutputsOfAPhaseOn096AsAReadingOfOneRing
import Definitions.Def_APFVoid_TheHistoryOfTestedEndsAndAllTheComparisonsOnTheShortenedHistories
import Theorems.Thm_APFVoid_With_the_two_gates_of_096_drawn_as_readings_of_one_ring_an_opposite_pair_and_nothing_are_one_form_by_the_comparison_of_merged_families_and_the_raw_rows_are_not
import Theorems.Thm_APFVoid_After_shortening_two_families_agree_on_every_paid_continuation_of_each_first_comparison_and_each_later_permitted_one_exactly_when_the_oriented_counts_agree_at_each_output

set_option autoImplicit false

noncomputable section

namespace Astra.Context054

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W kept)

open Divide047 (point)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot laps)

open LiveRounds096 (three four)

open NativeGuard096 (data)

open TwoInputs096 (Phase Pair lamp)

open Banks096 (onBoth held)

open SameStop096 (Ends)

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open APFBuilder.FamiliesAsForms LawsOfForm

open Width053 (ref sig ends)

open Exchange053 (word)

open Line096 (Try)

open Test053 (fits)

open LevelTrial096 (portsOf)

open KOne050 (table adds)

variable {n : ℕ} (T : Outs n → List (Hold n))

def seat (o : Outs n) := [toSeat o]

/-- Compare the family itself, then add the same single reading on both sides. -/
def stable (P Q : List (Outs n)) :=
  OneForm T P Q ∧ ∀ o, OneForm T (o::P) (o::Q)

def bill (P : List (Outs n)) := follows 1 T P (Ask050.witness n)

variable (hT : ∀ o, Tests (T o) o)

include hT

end Astra.Context054
