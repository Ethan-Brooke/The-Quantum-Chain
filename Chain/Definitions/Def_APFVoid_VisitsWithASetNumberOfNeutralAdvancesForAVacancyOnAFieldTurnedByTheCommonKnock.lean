/-
name: APFVoid_VisitsWithASetNumberOfNeutralAdvancesForAVacancyOnAFieldTurnedByTheCommonKnock
title: Visits with a set number of neutral advances for a vacancy, on a field turned by the common knock
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: block, path, field, aligned, due, post, go. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_coupled_step_turns_the_field_with_both_held_rings_on_the_two_original_keys
import Definitions.Def_APFVoid_TwoHistoriesThatAgreeOnceVacantVisitsHaveLinedTheirReferencesUp
import Theorems.Thm_APFVoid_One_common_word_on_the_three_paid_keys_hides_every_difference_of_the_finished_histories_or_none_and_with_the_references_lined_up_the_signed_readings_are_the_whole_numbers

set_option autoImplicit false

noncomputable section

namespace Astra.Flight053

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

open Line096 (arm waitFor)

open ContactRun096 (shift)

open Seeker.Lineage091 (move91)

open TwoWaysGrid (JField)

open RouteRim096 (firstLap secondLap)

def block (a : Option Bool) : W :=
  (EmissionMultiplicity.run (waitFor a)).append (UnitTests096.trip 4)

def path : List (Option Bool) → W
  | [] => .nil gTwo
  | b::bs => (path bs).append (block b)

def field (m : ℕ) (l : List Slot) := turnField^[m] (finalRoom l).1.2

def aligned (s : Room) (m : ℕ) (l : List Slot) : Prop :=
  s.1=(kept.1.1,field m l)

def due (k : ℕ) : Option Bool → List (Option Bool)
  | none => List.replicate k none
  | some b => [some b]

def post (k : ℕ) : Slot → List Slot
  | none => List.replicate k none
  | some p => [some p]

def go (n : ℕ) (f : JField) := firstLap^[4] (secondLap^[n] f)

end Astra.Flight053
