/-
name: APFSib_TheComparisonOfTwoStatesByTheOutputsThatTheyHaveAlikeAndK1OnTheStatesThatAContextCanTest
title: The comparison of two states by the outputs that they have alike and K1 on the states that a context can test
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: alikeAt, pairScore, count, K1. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheStatesThatAContextCanTestAndFamiliesKeptApartOfThemAndTheirDensitiesAndWhatIsAskedOfAContext
import Definitions.Def_APFSib_OneRunOfTheContextsOwnAfterAnother
import Definitions.Def_APFSib_TestsAndScoresAndSharesOnTheStatesThatAContextCanTestAndWhatItIsToMatchOnStatesOfOneDensity
import Theorems.Thm_APFSib_A_state_is_tested_when_a_hold_of_the_contexts_own_leaves_every_output_marked_and_that_goes_by_the_reading_alone
import Theorems.Thm_APFSib_What_one_run_of_the_contexts_own_reads_and_then_another_is_what_the_two_one_after_the_other_read
import Theorems.Thm_APFSib_A_context_with_the_common_knock_is_one_piece_exactly_when_it_meets_every_state_and_every_question_of_the_drawn_example_on_the_states_that_it_can_test

set_option autoImplicit false

namespace APFSib.ItsOwnStates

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

open scoped ComplexOrder

open APFBuilder.K1Families APFBuilder.K1Bound APFAuditor.List273

open APFAuditor.Direct279 (joint reduced)

variable {n : ℕ} {F : Context n} {eps : ℝ}

def alikeAt (x y : Seen F) : Finset (Rd n) := Finset.univ.filter fun i => x.reads i = y.reads i

/-- **the comparison:** `ε` for each output two states have alike, less half of the full bill -/
noncomputable def pairScore (eps : ℝ) (x y : Seen F) : ℝ := eps * (alikeAt x y).card - eps * (2 * n) / 2

/-- the net count of a family at one output -/
def count (P : List (Seen F)) (i : Rd n) : ℤ := (P.map fun x => if x.reads i = true then (1 : ℤ) else -1).sum

/-- **K1 on the states that a context can test** -/
structure K1 (eps : ℝ) (T : Tests' F) : Prop where
  as_Paper_5_asks : K1Holds (pairScore eps (F := F))
  told_by_the_reading : ∀ x y : Seen F, (prepClass (pairScore eps) x = prepClass (pairScore eps) y ↔ x.reads = y.reads) ∧
    (testClass (pairScore eps) x = testClass (pairScore eps) y ↔ x.reads = y.reads)
  /-- every class is made from one state with every output marked, by a run of the context's own -/
  from_one_state : ∃ x₀ : Seen F, x₀.reads = (fun _ => true) ∧ ∀ x : Seen F, ∃ u : Own F, prepClass (pairScore eps) (Seen.go u x₀) = prepClass (pairScore eps) x
  /-- the comparison is run: do the test of `e` on `x`, and as many outputs stand marked as the two have alike -/
  is_run : ∀ e x : Seen F, (standing (Seen.go (T.test e.reads) x)).card = (alikeAt e x).card ∧ score eps T [e] [nothing] [x] = pairScore eps e x
  /-- a full bill is met, and none is more -/
  bills : (∃ x : Seen F, eps * (standing x).card = eps * (2 * n)) ∧ ∀ x : Seen F, eps * (standing x).card ≤ eps * (2 * n)
  families : ∀ E P : List (Seen F), sumScore (pairScore eps) E P = ∑ i, eps / 2 * ((count E i : ℝ) * (count P i : ℝ))
  families_are_run : ∀ E P : List (Seen F), score eps T E [nothing] P = sumScore (pairScore eps) E P
  families_as_Paper_5_asks : K1Holds (sumScore (pairScore eps (F := F)))
  families_told : ∀ P P' : List (Seen F), (prepClass (sumScore (pairScore eps)) P = prepClass (sumScore (pairScore eps)) P' ↔ ∀ i, count P i = count P' i) ∧
    (testClass (sumScore (pairScore eps)) P = testClass (sumScore (pairScore eps)) P' ↔ ∀ i, count P i = count P' i)

end APFSib.ItsOwnStates
