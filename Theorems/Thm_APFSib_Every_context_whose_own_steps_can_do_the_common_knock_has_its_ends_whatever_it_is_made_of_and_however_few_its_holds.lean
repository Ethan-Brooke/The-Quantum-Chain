/-
name: APFSib_Every_context_whose_own_steps_can_do_the_common_knock_has_its_ends_whatever_it_is_made_of_and_however_few_its_holds
title: Every context whose own steps can do the common knock has its ends whatever it is made of and however few its holds
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The parts of the two files before, held together on one context: numbers and scores from bills, what is had and what is kept, and one piece as the case where nothing rests.
 Proved here: every_context_has_its_ends.
note: Sib 698, passed by Auditor 331 as a conditional characterization, to be kept beside the ruled ends and not put in their place. The closing tests and the preparations are supplied. The common knock is asked, and something weaker would do: that some whole number of times it is a merge of the context's own holds. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheEndsThatAContextHasSaidOfItsOwnHoldsAndOfWhatRestsInIt
import Theorems.Thm_APFSib_In_any_context_whose_own_steps_can_do_the_common_knock_the_score_is_a_bill_of_a_closed_run_and_families_are_told_alike_exactly_when_they_come_to_one_vector
import Theorems.Thm_APFSib_Some_whole_number_of_times_over_a_merge_of_runs_is_a_merge_of_the_contexts_own_holds_exactly_when_it_goes_with_everything_that_rests_in_the_context
import Definitions.Def_APFSib_WhatIsAskedOfTheHoldsOfAContextAndWhatItIsForAThingToRestInIt
import Definitions.Def_APFSib_ThingsInWholeNumbersThatCanBeAddedAndTurnedAQuarterAndWhatItIsToBeAtRightAngles

set_option autoImplicit false

namespace APFSib.AnyContext

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K3OnTheOccupant hiding IsLoop loop_iff

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled

open APFBuilder.AddedUp

open APFSib.EveryContext

open APFSib.FewerMoves (runNum_app)

open scoped ComplexOrder

variable {n : ℕ}

variable {A : Set (List (RMove n))}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- **Every context has them,** whatever it is made of, whatever its steps are and however few its holds, if its own steps can do the common knock -/
theorem every_context_has_its_ends (F : Context n) (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1)
    (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) : ItsEnds (holdsIn F) eps heps T hT := by
  have h := every_context_has_them F knock
  exact
    { score_is_a_bill := fun v hv w hw => by obtain ⟨t, ht, _, e⟩ := the_score_is_a_bill h eps hv hw; exact ⟨t, ht, e⟩
      one_vector := fun _ _ a b => told_alike_exactly_when_one_vector a b
      merges := had_exactly_when_it_goes_with_all_that_rests h
      turns := every_such_turn_is_had h
      questions := every_such_question_is_had eps heps T hT h
      measurements := every_such_measurement_is_had eps heps T hT h
      itsChanges := every_such_change_is_had eps heps T hT h
      kept := fun p own _ hK F => what_rests_is_kept eps heps T hT p own hK F
      sound_form := complex_sound_with_fewer_moves eps heps T hT }

end APFSib.AnyContext
