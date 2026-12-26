/-
name: APFSib_AQuestionAsOneBranchWithTheTagSweptFirstAndWhatTheSweepLeavesOutAsOneOutcomeMore
title: A question as one branch with the tag swept first and what the sweep leaves out as one outcome more
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: oneBranch, leftOut, outcomes. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RunsOfTheTagThatKeepOnlyTheWayItStartsAndTheBranchesSweptAndMergedAsOne
import Theorems.Thm_APFSib_Merged_branches_can_return_more_than_the_whole_elsewhere_and_with_the_tag_first_swept_they_return_the_whole_at_most_on_every_state_and_on_the_prepared_pair_what_they_did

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

/-- the question of the pair that a question of the member's becomes: one branch -/
noncomputable def oneBranch (he : 0 < eps) (hm : 0 < m) (hn : 0 < n) (cl : InClass F) {T : Tests' F} (q : Question eps T) (t : Tags A c) (s : Sweep t.start) (h : q.E.length ≤ c) (T' : Tests' C) : Question eps T' :=
  ⟨q.N, m * q.L, [asOne b t s q.E h], q.hN, Nat.mul_pos hm q.hL, it_is_a_question b hA he hm hn cl q t s h T'⟩

/-- **what the sweep leaves out,** as one branch: doing nothing, less the sweep. Taking away is merging in a run that turns every ring halfway round -/
noncomputable def leftOut {a : Seen A} (s : Sweep a) (over : Own C) (L : ℕ) : List (Own C) := List.replicate (m * L) nothing ++ thenAll (s.runs.map (atTag b)) (List.replicate L over)

/-- the outcomes: each of the member's as one branch, and one outcome more, of `N` branches that are alike -/
noncomputable def outcomes (t : Tags A c) (s : Sweep t.start) (over : Own C) {k : ℕ} (E : Fin k → List (List (Own F))) (h : ∀ o, (E o).length ≤ c) (N L : ℕ) : Fin (k + 1) → List (List (Own C)) :=
  Fin.snoc (α := fun _ => List (List (Own C))) (fun o => [asOne b t s (E o) (h o)]) (List.replicate N (leftOut b s over L))

end APFSib.ItsOwnStates.BranchTag
