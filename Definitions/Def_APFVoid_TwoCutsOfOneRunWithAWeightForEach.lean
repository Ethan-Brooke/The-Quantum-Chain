/-
name: APFVoid_TwoCutsOfOneRunWithAWeightForEach
title: Two cuts of one run, with a weight for each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 weighted: the reading of a mixture of the two cuts.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_known_memory_wire_executes_the_native_turn_exactly_on_its_prescribed_memory
import Definitions.Def_APFVoid_TheFirstStageOfTheTwoStageTrialAndTheEntryOfTheTable
import Theorems.Thm_APFVoid_on_the_two_stage_trial_opposite_settings_add_to_one_on_either_side_no_single_state_shows_a_positive_sum_and_an_unasked_first_question_changes_the_columns

set_option autoImplicit false

namespace Astra.PhasePreparation315

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233

open Seeker.Knock132 (after nativeWord)

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315

open Seeker.Reuse116 (remaining)

open APFSib.TheFarEndAtTheEnds APFSib.TheFarEndOnTallies APFSib.K2Readout

open Astra.BoundaryAdditivity315

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

noncomputable def weighted (s : Room) (a : ℝ) (d : Room) : ℝ :=
  a * chance (resetTo 1 s) (screen d) + (1-a) * chance (resetTo 3 s) (screen d)

end Astra.PhasePreparation315
