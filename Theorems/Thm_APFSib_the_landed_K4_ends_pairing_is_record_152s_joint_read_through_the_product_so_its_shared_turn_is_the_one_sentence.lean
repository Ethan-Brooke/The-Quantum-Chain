/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_landed_K4_ends_pairing_is_record_152s_joint_read_through_the_product_so_its_shared_turn_is_the_one_sentence
title: The landed K4 end's pairing is record 152's joint read through the product, so its shared turn is the one
 sentence
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 19:00 Pacific: "close it", of the carrier identification (Sib's review of 18:58,
 route 1: build the two-occupant joint as records 152 and 155 count it and test which sheet its readings see). The
 ruling of 20 November 00:55 HST ("Yes"; "But we should derive it"): two things at a place hold pairs and sums of
 pairs, with one quarter turn shared, and nothing more. Records 152 and 155: composites at K4 are read by record 152's
 joint reading, joint ways pairing a way of one with a way of the other, counted by the pair. Auditor 194A and 196:
 the shared turn is charged once at pairOf, as the identification of the physical carrier with that pairing.
status: PROVED (standard axioms).
statement: in words. On each pair of headings the world's pairOf (row 2272's world, APFTwoG) is the product reading of
 the pair record 152 counts; a way's quarter turn is times i on each heading. So the 00:55 ruling charged at pairOf is
 the sentence: a joint beside itself with both members knocked once leaves nothing.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_carrier_identification_closed_on_record_152s_joint_the_shared_turn_is_one_sentence_both_members_knocked_once_is_the_reverse_the_least_and_not_derived
import Theorems.Thm_APFTwoG_the_grid_of_two_ways_from_the_grid_of_one_way_on_the_two_gaussian_number

set_option autoImplicit false

namespace APFSib.JointSheetsAtTheK4End

open APFSib.JointSheets APFTwoG

/-- **The landed K4 end's pairing is record 152's joint read through the product.** On each pair of headings, the
world's `pairOf` is the product reading of the pair record 152 counts. So the shared turn the end charges at
`pairOf` (the 00:55 ruling, Auditor 196, RT_F) is the one sentence: a joint beside itself with both members knocked
once leaves nothing. -/
theorem the_landed_pairing_is_record_152s_joint_read_through_the_product (a b : NumG) :
    ((⟨(TwoWays.pairOf a b).1.r, (TwoWays.pairOf a b).1.x⟩ : GaussianInt) =
        productReading (pairM ⟨a.r, a.x⟩ ⟨b.r, b.x⟩)) ∧
    ((⟨(TwoWays.pairOf a b).1.y, (TwoWays.pairOf a b).1.z⟩ : GaussianInt) =
        productReading (pairM ⟨a.r, a.x⟩ ⟨b.y, b.z⟩)) ∧
    ((⟨(TwoWays.pairOf a b).2.r, (TwoWays.pairOf a b).2.x⟩ : GaussianInt) =
        productReading (pairM ⟨a.y, a.z⟩ ⟨b.r, b.x⟩)) ∧
    ((⟨(TwoWays.pairOf a b).2.y, (TwoWays.pairOf a b).2.z⟩ : GaussianInt) =
        productReading (pairM ⟨a.y, a.z⟩ ⟨b.y, b.z⟩)) := by
  obtain ⟨h1, h2, h3, h4⟩ := APFTwoG.TheTwoWayGridFromOne.the_worlds_pair_is_the_gaussian_product a b
  simp only [the_product_reading_of_a_pair_is_the_product]
  exact ⟨h1, h2, h3, h4⟩

/-- A way's quarter turn, on each heading, is the knock of the member it is: times i. -/
theorem a_ways_quarter_turn_is_times_i_on_each_heading (a : NumG) :
    (⟨(TwoWays.quarter a).r, (TwoWays.quarter a).x⟩ : GaussianInt) = ⟨0, 1⟩ * ⟨a.r, a.x⟩ ∧
      (⟨(TwoWays.quarter a).y, (TwoWays.quarter a).z⟩ : GaussianInt) = ⟨0, 1⟩ * ⟨a.y, a.z⟩ := by
  constructor <;> ext <;> simp [TwoWays.quarter]

end APFSib.JointSheetsAtTheK4End
