/-
name: APFBuilder_TwoFamiliesThatAreOneFormBesideEveryOtherFamily
title: Two families that are one form beside every other family
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, what a merged family is on the carrier, said in forms (Closet builder/673), 23 December 2026. Research, carried under record 196.
status: definitions only.
statement: in words.
 Defined here: OneFormBesideEvery. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_The_carrier_Paper_5_builds_from_K1s_score_alone_is_made_of_raw_forms_of_the_occupant_and_is_all_the_vectors_each_form_tells_its_whole_paid_future_and_K2_is_said_on_it
import Theorems.Thm_APFBuilder_With_each_mark_by_a_side_of_its_own_and_sides_unnamed_two_families_are_one_form_exactly_when_all_questions_are_paid_alike_so_one_drawing_one_number_and_the_grid_follow

set_option autoImplicit false

namespace APFBuilder.FamilyHalf

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K1FromTheTable APFBuilder.K1Closed APFBuilder.StatesAsForms APFBuilder.AnyRule LawsOfForm Matrix

open APFBuilder.RawCarrier APFBuilder.FamiliesAsForms

variable {n : ℕ}

/-- **Two families are one form beside every other family:** run each on the same family of tests after the same family of runs, set down the ends of the one with the ends of the other
turned over, and that is its own reverse. It is the comparison of record 272, and there is no score and no number in it. -/
def OneFormBesideEvery (T : Outs n → List (Hold n)) (P P' : List (Outs n)) : Prop :=
  ∀ (E : List (Outs n)) (S : List (List (RMove n))), ItsOwnReverse (oneWithTheOtherTurnedOver (endsOf T E S P) (endsOf T E S P'))

variable (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

end APFBuilder.FamilyHalf
