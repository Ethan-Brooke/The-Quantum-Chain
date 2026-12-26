/-
name: APFSib_ACompleteMeasurementEachOfWhoseOutcomesIsOneBranchAndAContextWithEveryHoldThereIs
title: A complete measurement each of whose outcomes is one branch and a context with every hold there is
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: oneBranchEach, everyHold. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AQuestionAsOneBranchWithTheTagSweptFirstAndWhatTheSweepLeavesOutAsOneOutcomeMore
import Theorems.Thm_APFSib_With_one_outcome_more_for_what_the_sweep_leaves_out_a_complete_list_of_questions_each_as_one_swept_branch_is_a_complete_list_still

set_option autoImplicit false

namespace APFSib.ItsOwnStates.BranchTag

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open scoped ComplexOrder Kronecker

variable {m n c : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)} {eps : ℝ}

variable (b : Both A F C) (hA : ∃ w ∈ holdsIn A, ract w = Complex.I • 1)

/-- so they are a measurement of the pair -/
noncomputable def oneBranchEach (he : 0 < eps) (hm : 0 < m) (hn : 0 < n) (cl : InClass F) {T : Tests' F} (M : Measurement eps T) (t : Tags A c) (s : Sweep t.start) (h : ∀ o, (M.E o).length ≤ c)
    {over : Own C} (ho : ract over.word = (-1 : ℂ) • 1) (T' : Tests' C) : Measurement eps T' :=
  ⟨M.k + 1, M.N, m * M.L, outcomes b t s over M.E h M.N M.L, M.hN, Nat.mul_pos hm M.hL, they_are_complete b hA he hm hn cl M t s h ho T'⟩

/-- the context of `m` rings with every hold there is for its steps -/
def everyHold (m : ℕ) : Context m where
  X := Outs m
  reads := id
  every := fun o => ⟨o, rfl⟩
  Step := List (RMove m)
  does w o := doneTo (holdsOf w) o

end APFSib.ItsOwnStates.BranchTag
