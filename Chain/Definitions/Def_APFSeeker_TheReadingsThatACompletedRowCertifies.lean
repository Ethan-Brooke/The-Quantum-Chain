/-
name: APFSeeker_TheReadingsThatACompletedRowCertifies
title: The readings that a completed row certifies
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: certified. For one preparation.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheRowOfOffersForOnePreparationAndATableOfAnswers
import Theorems.Thm_APFSeeker_One_row_of_offers_makes_every_comparison_of_a_preparation_with_the_fixed_questions_and_runs_only_if_the_table_of_answers_is_the_right_one
import Theorems.Thm_APFSeeker_After_the_load_and_before_the_partner_the_same_later_word_tells_the_first_sign_and_after_the_marks_are_put_back_nothing_later_does
import Theorems.Thm_APFSeeker_One_input_and_the_same_a_quarter_turn_on_agree_against_themselves_and_differ_against_the_fixed_questions_so_no_reader_of_the_first_alone_gives_the_second

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw374

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

open Seeker.Guard374

open APFOne (InClass Respects)

open Astra.EmissionMultiplicity (source kept)

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

/-- Collect only answers certified by the execution of the complete tape. -/
def certified (j : Rd n) (p : RawBatch n) : Set (Rd n → ℝ) :=
  {a | ∃ T, InClass B gTwo source ⟨_,trial (sweep T j p)⟩ ∧ a = report δ T j p}

end Seeker.Raw374
