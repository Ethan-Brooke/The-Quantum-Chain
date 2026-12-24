/-
name: APFVoid_TheReceiverOf316AsOneLabelledTreeOfTwoGuardedStages
title: The receiver of 316 as one labelled tree of two guarded stages
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 binary, stage: one guarded copy and knock with its two ends, and the two stages. instrument: the tree. leafEffect: the effect of a leaf.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheFragmentsLabelledTreesEachLeafAnOutcomeOutOfKTheYesNoTreeOfAnOutcomeAndTheFragmentWhoseMeasurementsTheyAre
import Definitions.Def_APFVoid_TheReceiverOf316AsTwoStagesAndTheEndsOfItsThreeLeaves
import Definitions.Def_APFSeeker_S316_ThreeEndingsOfAFixedFamilyAndTheExchangeAndCopyThatMergesTwoOfThem
import Theorems.Thm_APFVoid_on_316_a_guarded_copy_ends_in_the_same_whole_room_as_the_plain_one_and_each_of_the_three_leaves_is_reached_by_a_paid_word_with_the_coarse_reading_after_it
import Theorems.Thm_APFSeeker_one_ending_kept_and_two_merged_by_a_fixed_exchange_and_copy_on_one_paid_history_with_every_later_answer_of_the_kept_one_the_same

set_option autoImplicit false

namespace Astra.Instrument316

open Matrix APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open APFSib.TheFarEndAtTheEnds APFSib.TheFarEndOnTallies APFSib.K2Readout

open APFSib.Fragment APFSib.Measure Astra.RecordRefinement316 Astra.Apparatus316

/-- Both outcomes use the stage's actual guarded copy-and-knock successor. -/
noncomputable def binary (axis z : Room) (left right : ℕ) : Inst Room where
  n := 2
  K := ![ray (received axis), screen axis]
  next := ![landed (opposite axis) left z, landed axis right z]
  sum_one := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, (rayData (received axis)).1, (rayData (received axis)).2.1,
      (screen_proj axis).1, (screen_proj axis).2]
    exact add_sub_cancel _ _

noncomputable def stage (s z : Room) : Bool → Inst Room
  | false => binary s z 0 2
  | true => binary (after 0 s) z 1 3

/-- One labelled procedure: the kept branch stops and the other branch runs the second test. -/
noncomputable def instrument (s z : Room) : LTree (fun _ : Room => Bool) (stage s) 3 z :=
  .step z false (fun j => if j.val = 0 then .leaf _ 0 else
    .step _ true (fun k => .leaf _ (if k.val = 0 then 1 else 2)))

noncomputable def leafEffect (s z : Room) (i : Fin 3) := eff (yesAt i (instrument s z))

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

end Astra.Instrument316
