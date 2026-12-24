/-
name: APFSeeker_A_reading_of_a_list_of_members_that_goes_only_by_answers_had_at_each_place_apart_whatever_the_order_there_goes_only_by_the_number_of_the_list
title: A reading of a list of members that goes only by answers had at each place apart, whatever the order there, goes only by the number of the list
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 localFamily, calibrated, needsMore: and the certified readings tell just those columns.
note: That all answers are had at each place apart is a premise. P11 is not claimed derived and stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_Two_lists_of_members_of_one_length_have_the_same_number_exactly_when_at_each_place_the_marks_of_the_one_are_a_reordering_of_the_marks_of_the_other
import Theorems.Thm_APFSeeker_With_as_many_references_the_number_of_a_family_gives_its_four_signed_counts_on_each_ring_and_is_given_by_them_and_the_certified_readings_tell_just_that
import Definitions.Def_APFSeeker_TheMarksOfAListOfMembersAtOnePlace
import Definitions.Def_APFSeeker_TheSignedCountsOfAFamilyOnEachRing

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw376

open Seeker.Raw375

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

/-- Contact-local processing of an arbitrary family may be followed by any
    joint processing. The output can itself be the entire set of future tests. -/
theorem localFamily {A D : Type*} (F : List (Outs n) → A) (g : Rd n → List Bool → D)
    (orderFree : ∀ i L K, List.Perm L K → g i L = g i K)
    (outputs : ∀ L K, L.length = K.length →
      (∀ i, g i (column L i) = g i (column K i)) → F L = F K) :
    ∀ L K, L.length = K.length → famNum L = famNum K → F L = F K := by
  apply (finiteCriterion F).mpr
  intro L K len h
  exact outputs L K len (fun i => orderFree i _ _ (h i))

variable (B : NNReal) (hc : 1 ≤ B) (hr : APFOne.Respects B)

include hC hd hc hr in
theorem calibrated (j : Rd n) (p q : RawBatch n) (k : p.2 = q.2)
    (len : (readList p).1.length = (readList q).1.length) :
    certified δ B j p = certified δ B j q ↔
      ∀ i, (column (readList p).1 i).Perm (column (readList q).1 i) := by
  rw [observable δ C hC hd B hc hr j p q k,← totals,columns _ _ len]

/-- A test of pairing that would refine this calibrated equivalence must use
    something besides those separate anonymous answers. -/
theorem needsMore {A D : Type*} (F : List (Outs n) → A) (g : Rd n → List Bool → D)
    (orderFree : ∀ i L K, List.Perm L K → g i L = g i K)
    (L K : List (Outs n)) (h : L.length = K.length)
    (e : famNum L = famNum K) (diff : F L ≠ F K) :
    ¬ (∀ Uo V, Uo.length = V.length →
      (∀ i, g i (column Uo i) = g i (column V i)) → F Uo = F V) :=
  fun reads => diff (localFamily F g orderFree reads L K h e)

end Seeker.Raw376
