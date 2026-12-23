/-
name: APFSeeker_TheSignedCountsOfAFamilyOnEachRing
title: The signed counts of a family on each ring
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: net. A kind less its reverse.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_the_installed_sentence_on_families_drawn_side_by_side_allows_one_completed_score_of_them_and_it_meets_K1_as_Paper_5_asks_it_on_every_occupant_of_B06
import Definitions.Def_APFSeeker_TheReadingsThatACompletedRowCertifies
import Theorems.Thm_APFSeeker_On_one_original_service_two_preparations_a_quarter_turn_apart_give_two_different_certified_readings_and_the_very_same_paid_futures_at_the_end

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw375

open Seeker.Raw374

open APFB01 (physicalClass PhysicalState)

open Astra.OriginalMergeScope (blocks)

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

open APFBuilder.K1Families APFOriented APFOccupant.AnyRings

def net (p : RawBatch n) := omult oppN (tallyRead readRaw p.1)

variable (B : NNReal) (hc : 1 ≤ B) (hr : APFOne.Respects B)

end Seeker.Raw375
