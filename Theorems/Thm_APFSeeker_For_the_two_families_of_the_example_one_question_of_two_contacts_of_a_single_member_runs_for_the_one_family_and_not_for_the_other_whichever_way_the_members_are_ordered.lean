/-
name: APFSeeker_For_the_two_families_of_the_example_one_question_of_two_contacts_of_a_single_member_runs_for_the_one_family_and_not_for_the_other_whichever_way_the_members_are_ordered
title: For the two families of the example one question of two contacts of a single member runs for the one family and not for the other, whichever way the members are ordered
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 size, firstTwo, test, spent: two alternatives, at four units with the whole list held.
note: P11 stays counted. The question still looks at a member.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_OneColumnOfTheExampleAndAQuestionOfOneOfItsMembers
import Theorems.Thm_APFSeeker_Two_families_of_two_members_on_two_rings_one_with_its_first_ring_at_one_and_minus_one_and_one_at_minus_i_and_i_have_the_same_number_and_are_no_reordering_of_each_other
import Definitions.Def_APFSeeker_TwoFamiliesOfTwoMembersOnTwoRingsWithOneNumber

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

theorem size (c a : Bool) : width (loadPair c a) = 8 := rfl

include hC in
theorem firstTwo (c a : Bool) (b : Bool) :
    (ask δ C c a (0,b) ↔ xor a (c && b) = true) ∧
    (ask δ C c a (2,b) ↔ xor (!a) (c && b) = true) := by
  have h := (fromSeatPaid ofMarks δ C hC (loadPair c a)).2.1
  have side (i : Fin 8 × Bool) : ask δ C c a i ↔ finish (loadPair c a) i = true := h i
  rw [side (0,b),side (2,b)]
  cases c <;> cases a <;> cases b <;> decide +kernel

include hC in
theorem test (c a : Bool) : both δ C c a ↔ c = false := by
  unfold both
  rw [(firstTwo δ C hC c a false).1,(firstTwo δ C hC c a true).1,
    (firstTwo δ C hC c a false).2,(firstTwo δ C hC c a true).2]
  cases c <;> cases a <;> decide

theorem spent (c a : Bool) :
    calibration δ (width (loadPair c a)) (resource (width (loadPair c a)) ⟨_,merged (loadPair c a)⟩) = δ * 4 := by
  have count : (marked (finish (loadPair c a))).card = 4 := by
    rw [marked_finish]
    cases c <;> cases a <;> decide
  rw [wholeBill, count]; norm_num

end Seeker.Raw375
