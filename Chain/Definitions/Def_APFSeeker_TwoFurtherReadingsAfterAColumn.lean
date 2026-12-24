/-
name: APFSeeker_TwoFurtherReadingsAfterAColumn
title: Two further readings after a column
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: twice, replayPair. And the choice of which member.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_OneColumnOfTheExampleAndAQuestionOfOneOfItsMembers
import Theorems.Thm_APFSeeker_For_the_two_families_of_the_example_one_question_of_two_contacts_of_a_single_member_runs_for_the_one_family_and_not_for_the_other_whichever_way_the_members_are_ordered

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

def twice (L : Members n) (i j : Rd (width L)) :=
  ((merged L).append (.single (.draw i))).append (.single (.draw j))

def replayPair (c a : Bool) (r : Fin 8) :=
  let L := loadPair c a
  let w := twice L (r,false) (r,true)
  CtM ofMarks δ C (width L) (seatM ofMarks (width L)) ⟨_,w⟩ ∧
    calibration δ (width L) (resource (width L) ⟨_,w⟩) = δ * 4

end Seeker.Raw375
