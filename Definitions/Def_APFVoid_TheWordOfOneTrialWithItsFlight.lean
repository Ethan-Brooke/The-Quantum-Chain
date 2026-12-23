/-
name: APFVoid_TheWordOfOneTrialWithItsFlight
title: The word of one trial with its flight
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: shift, stepWord, moved. And the room after it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheLineOfFourPlacesWrittenInTheInnerMarks
import Theorems.Thm_APFVoid_The_four_places_fit_in_sixteen_of_the_inner_marks_and_a_trial_at_an_edge_the_exchange_and_the_stop_test_are_original_words_at_the_original_keys

set_option autoImplicit false

noncomputable section

namespace Astra.ContactRun096

open APFPaper1.Continuation APFOne APFPaper6

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open EmissionMultiplicity (W kept state source)

open TwoRouteCounts096 (advance)

open RailReference096 (ending reference signal)

open JointFlight096 (Slot laps code lengthRule)

open JointReading096 (finalRoom)

open Line096 LineWire096

def shift (k : ℕ) (s : Room) := (advance true)^[4] (move91^[k] s)

def stepWord (u : Try) :=
  ((check u).append (EmissionMultiplicity.run (waitFor u.2))).append (UnitTests096.trip 4)

def moved (s : Room) (u : Try) := shift (waitFor u.2) (put s u)

end Astra.ContactRun096
