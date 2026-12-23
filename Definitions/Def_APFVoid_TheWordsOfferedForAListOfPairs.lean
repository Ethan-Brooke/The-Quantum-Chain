/-
name: APFVoid_TheWordsOfferedForAListOfPairs
title: The words offered for a list of pairs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: tryIt, Menu. Both flights at each pair.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoSignedCountsOfAFamily
import Theorems.Thm_APFVoid_The_answer_is_a_fixed_form_of_the_two_signed_counts_of_each_family_and_two_reference_trials_tell_exactly_what_all_partners_together_can_tell

set_option autoImplicit false

noncomputable section

namespace Astra.Offered096

open APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room keys)

open OccupiedFlight (charge)

open EmissionMultiplicity (source W)

open TwoInputs096 (Pair lamp)

open JointFlight096 (Slot pick leg route)

open JointReading096 (finalRoom grid Family J)

/-- A live encounter offers both flight lengths. Neither uses a computed
    sign as an argument. The Boolean is the trial, tested at the old gate. -/
def tryIt (p : Pair) (u : Bool) : W :=
  ((pick p u).append (EmissionMultiplicity.run (if u then 6 else 2))).append
    (UnitTests096.trip 4)

inductive Menu : List Slot → W → Prop
  | start : Menu [] (RailReference096.withReference [])
  | skip {l w} : Menu l w → Menu (none::l) (w.append (leg none))
  | offer {l w} (p : Pair) (u : Bool) : Menu l w → Menu (some p::l) (w.append (tryIt p u))

end Astra.Offered096
