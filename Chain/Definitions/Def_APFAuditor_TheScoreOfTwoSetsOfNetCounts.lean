/-
name: APFAuditor_TheScoreOfTwoSetsOfNetCounts
title: The score of two sets of net counts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 279, Closet auditor/279-f9bbf497, 22 December 2026, on MSG builder 613 and record 252; research, carried under record 196.
status: definitions only.
statement: in words.
 1. joint: half the cost, times the sum over the outputs of the two net counts multiplied. It holds no individual state and no order.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheInstalledSentenceSaidOfAScoreOfFamiliesDrawnSideBySideTheWaysOfAReadingAndTheTallyOfAFamily
import Theorems.Thm_APFAuditor_with_the_holds_of_a_test_fixed_before_the_preparation_one_greatest_draw_is_admitted_and_its_bill_is_the_score_less_half_of_the_whole
import Theorems.Thm_APFBuilder_the_installed_sentence_on_families_drawn_side_by_side_allows_one_completed_score_of_them_and_it_meets_K1_as_Paper_5_asks_it_on_every_occupant_of_B06

set_option autoImplicit false

namespace APFAuditor.Direct279

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

variable {n : ℕ} (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

open APFBuilder.K1Families APFAuditor.Paid278

noncomputable def joint (c : ℝ) (t u : Rd n → ℤ) :=
  ∑ i, c / 2 * ((t i : ℝ) * (u i : ℝ))

end APFAuditor.Direct279
