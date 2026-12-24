/-
name: APFSeeker_OneColumnOfTheExampleAndAQuestionOfOneOfItsMembers
title: One column of the example and a question of one of its members
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: loadPair, ask, both. In either order of the two.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoFamiliesOfTwoMembersOnTwoRingsWithOneNumber
import Theorems.Thm_APFSeeker_Two_families_of_two_members_on_two_rings_one_with_its_first_ring_at_one_and_minus_one_and_one_at_minus_i_and_i_have_the_same_number_and_are_no_reordering_of_each_other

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

/-- The all-high column of the same experiment. Two data and two reference lanes. -/
def loadPair (c a : Bool) : Members 2 :=
  group anchor [] (pair c a) (testBatch anchor anchor)

def ask (c a : Bool) (i : Fin 8 × Bool) :=
  CtM ofMarks δ C (width (loadPair c a)) (seatM ofMarks (width (loadPair c a)))
    ⟨_,(merged (loadPair c a)).append (.single (.draw i))⟩

/-- Only the first column is needed. The predicate is invariant under either
    order of the two data blocks. The entries are alternative paid suffixes. -/
def both (c a : Bool) :=
  (ask δ C c a (0,false) ∧ ask δ C c a (0,true)) ∨
    (ask δ C c a (2,false) ∧ ask δ C c a (2,true))

end Seeker.Raw375
