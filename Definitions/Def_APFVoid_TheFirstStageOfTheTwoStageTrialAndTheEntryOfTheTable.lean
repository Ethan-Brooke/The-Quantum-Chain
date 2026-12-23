/-
name: APFVoid_TheFirstStageOfTheTwoStageTrialAndTheEntryOfTheTable
title: The first stage of the two-stage trial, and the entry of the table
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the two-sided comparisons of 20 December, Closet void/two-sided-additivity-310-315, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 firstRef, firstTurns, firstOutput, firstWord: the first question's setting, its answer and its word. branchScore: the entry for a first answer and a later question. secondRef: the later question's setting.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_a_single_original_service_supplies_repeatable_half_and_quarter_readings_with_the_whole_three_key_bill

set_option autoImplicit false

namespace Astra.BoundaryAdditivity315

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233

open Seeker.Knock132 (after nativeWord)

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315

open Seeker.Reuse116 (remaining)

open APFSib.TheFarEndAtTheEnds APFSib.TheFarEndOnTallies APFSib.K2Readout

variable {C : NNReal} {hr : Respects C} {x s y u : Room} {w v : Offer}

def firstRef (s : Room) (i : Bool) := if i then after 0 s else opposite (after 0 s)

def firstTurns (i : Bool) : ℕ := if i then 3 else 1

def firstOutput (s : Room) (i : Bool) := if i then opposite (after 0 s) else after 0 s

abbrev firstWord (s : Room) (i : Bool) := stageWord (firstRef s i) (firstTurns i)

noncomputable def branchScore (s : Room) (i : Bool) (r : Room) : ℝ :=
  chance s (screen (firstRef s i) * screen r * screen (firstRef s i))

def secondRef (s : Room) (j : Bool) := if j then s else opposite s

end Astra.BoundaryAdditivity315
