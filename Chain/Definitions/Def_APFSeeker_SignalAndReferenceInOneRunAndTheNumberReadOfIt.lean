/-
name: APFSeeker_SignalAndReferenceInOneRunAndTheNumberReadOfIt
title: Signal and reference in one run and the number read of it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 372 (Closet seeker/372), 23 December 2026, 14:15. The two files that quote the tree are left out and the modules quoted are used in their place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: group, decode. From the width, the bill and one whole number.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheUsualTestsAndTheComparisonFromTheTwoRooms
import Theorems.Thm_APFSeeker_The_numbers_had_from_original_launches_are_the_completed_scores_of_370_and_once_signal_and_reference_are_joined_the_two_cases_have_the_same_instructions_in_one_order

set_option autoImplicit false

noncomputable section

namespace Seeker.Find372

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371

open APFOne (gTwo cap)

variable {n : ℕ} (m : Made) (δ : NNReal) (C : ℕ → NNReal)

variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)

/-- One rebuilt word includes both groups. No new separating marker. -/
def group (j : Rd n) (w : List (RMove n)) (p e : Batch n) : Members n :=
  signal ordinary w p e ++ reference ordinary j p e

/-- At fixed ring number and unit this uses only the group's width g, its
    gross draw price b and the question's number r of reference pairs. -/
def decode (n r g : ℕ) (b : ℝ) : ℝ :=
  (b - (δ : ℝ) * r - (δ : ℝ) * (g - (r : ℝ) * n)) / ((δ : ℝ) * r)

include m hC

end Seeker.Find372
