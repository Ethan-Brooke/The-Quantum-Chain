/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 298, 2026-11-29; not gated, not reviewed)
name: APFOne_at_each_of_the_twelve_class_places_at_each_branch_of_the_quarter_words_32_the_side_of_the_joint_the_branch_does_not_read_is_nought
title: At each of the twelve class places, with the partner holding Sib's quarter coin, at each of the quarter word's 32
 branches the side of the joint the branch does not read is nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 14:47 Pacific: "Okay, let's continue." Sib's MSG_244 (14:35): "You
 take the 32 as all the branches". This seat's pass 296 (row 151: miss_cC_P_side_offset, succ_cC_P_side_offset_ahead
 and _behind, whose first parts say the other side is nought) and pass 297's Def (qwBranch).
status: Theorems about the quarter-turn one world as filed, under the tube form. Nothing is derived from the inputs.
statement: in words.
 1. (qw_unread_class_cC_XY0) At each context C and class place (X, Y, 0), with the partner holding Sib's coin there,
    for every number v on the carrier and each of the 32 branches: on a success, after the partner's tick, at the
    branch's pair of places the partner's side the branch does not read is nought; on a miss, after the four ticks,
    at the branch's pair of places the carrier's side the branch does not read is nought.
note: Each case is the first part of pass 296's branch theorem for that branch. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFOne_TheQuarterWordsRawInstrumentAtEverySituationItsBranchesTheirMapsTheirNextSituationsAndTheMapsAtTheClassPlaces
import Theorems.Thm_APFOne_under_the_tube_form_from_context_1_at_each_class_place_the_quarter_words_branches_with_a_quarter_coin_on_the_partner_each_a_gaussian_matrix_on_the_carriers_number
import Theorems.Thm_APFOne_under_the_tube_form_from_context_2_at_each_class_place_the_quarter_words_branches_with_a_quarter_coin_on_the_partner_each_a_gaussian_matrix_on_the_carriers_number

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOne.QuarterWord APFOne.QuarterRaw
open APFBridge

namespace APFOne.QuarterAll

/-- At context 0 and the class place ⟨0, 0, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: at each branch's
pair of places, the side it does not read is nought. -/
theorem qw_unread_class_c0_000 (j : Fin 32) (v : Num4) :
    if (qwBranch 0 j).1 then
      cpart (!(qwBranch 0 j).2.2.2.2) (qwMeet 0 ⟨0, 0, 0⟩ (qwBranch 0 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 0 j).2.2.1) (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 0 j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch 0 j).2.2.2.2) (qwMeet 0 ⟨0, 0, 0⟩ (qwBranch 0 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 0 j).2.2.1) (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 0 j).2.2.2.1)).2 = 0
    else
      (if (qwBranch 0 j).2.2.2.2 then (qwFour 0 ⟨0, 0, 0⟩ (qwBranch 0 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 0 j).2.2.1) ⟨0, 0, 0⟩).2
        else (qwFour 0 ⟨0, 0, 0⟩ (qwBranch 0 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 0 j).2.2.1) ⟨0, 0, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  fin_cases j
  · show cpart false (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, -1⟩ ⟨0, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, -1⟩ ⟨0, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_000_same_m1_0_m1_ahead v).1, (succ_c0_000_same_m1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, -1⟩ ⟨0, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, -1⟩ ⟨0, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_000_same_m1_0_m1_behind v).1, (succ_c0_000_same_m1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 1⟩ ⟨0, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 1⟩ ⟨0, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_000_same_m1_0_p1_ahead v).1, (succ_c0_000_same_m1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 1⟩ ⟨0, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 1⟩ ⟨0, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_000_same_m1_0_p1_behind v).1, (succ_c0_000_same_m1_0_p1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, -1⟩ ⟨0, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, -1⟩ ⟨0, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_000_same_p1_0_m1_ahead v).1, (succ_c0_000_same_p1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, -1⟩ ⟨0, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, -1⟩ ⟨0, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_000_same_p1_0_m1_behind v).1, (succ_c0_000_same_p1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, 1⟩ ⟨0, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, 1⟩ ⟨0, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_000_same_p1_0_p1_ahead v).1, (succ_c0_000_same_p1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, 1⟩ ⟨0, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, 1⟩ ⟨0, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_000_same_p1_0_p1_behind v).1, (succ_c0_000_same_p1_0_p1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, -1⟩ ⟨0, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, -1⟩ ⟨0, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_000_opp_m1_0_m1_ahead v).1, (succ_c0_000_opp_m1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, -1⟩ ⟨0, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, -1⟩ ⟨0, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_000_opp_m1_0_m1_behind v).1, (succ_c0_000_opp_m1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 1⟩ ⟨0, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 1⟩ ⟨0, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_000_opp_m1_0_p1_ahead v).1, (succ_c0_000_opp_m1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 1⟩ ⟨0, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 1⟩ ⟨0, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_000_opp_m1_0_p1_behind v).1, (succ_c0_000_opp_m1_0_p1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, -1⟩ ⟨0, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, -1⟩ ⟨0, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_000_opp_p1_0_m1_ahead v).1, (succ_c0_000_opp_p1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, -1⟩ ⟨0, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, -1⟩ ⟨0, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_000_opp_p1_0_m1_behind v).1, (succ_c0_000_opp_p1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, 1⟩ ⟨0, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, 1⟩ ⟨0, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_000_opp_p1_0_p1_ahead v).1, (succ_c0_000_opp_p1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, 1⟩ ⟨0, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, 1⟩ ⟨0, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_000_opp_p1_0_p1_behind v).1, (succ_c0_000_opp_p1_0_p1_behind v).2.1⟩
  · show (qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -2, -1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_same_m1_m2_m1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -2, 1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_same_m1_m2_p1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 2, -1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_same_m1_p2_m1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 2, 1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_same_m1_p2_p1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -2, -1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_same_p1_m2_m1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -2, 1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_same_p1_m2_p1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 2, -1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_same_p1_p2_m1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 2, 1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_same_p1_p2_p1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -2, -1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_opp_m1_m2_m1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -2, 1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_opp_m1_m2_p1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 2, -1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_opp_m1_p2_m1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 2, 1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_opp_m1_p2_p1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -2, -1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_opp_p1_m2_m1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -2, 1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_opp_p1_m2_p1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 2, -1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_opp_p1_p2_m1 v).1
  · show (qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 2, 1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_000_opp_p1_p2_p1 v).1

/-- At context 0 and the class place ⟨1, 0, 0⟩, with the partner holding Sib's coin ⟨0, 1, 0, -1⟩: at each branch's
pair of places, the side it does not read is nought. -/
theorem qw_unread_class_c0_100 (j : Fin 32) (v : Num4) :
    if (qwBranch 0 j).1 then
      cpart (!(qwBranch 0 j).2.2.2.2) (qwMeet 0 ⟨1, 0, 0⟩ (qwBranch 0 j).2.1 v ⟨0, 1, 0, -1⟩
        (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 0 j).2.2.1) (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 0 j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch 0 j).2.2.2.2) (qwMeet 0 ⟨1, 0, 0⟩ (qwBranch 0 j).2.1 v ⟨0, 1, 0, -1⟩
        (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 0 j).2.2.1) (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 0 j).2.2.2.1)).2 = 0
    else
      (if (qwBranch 0 j).2.2.2.2 then (qwFour 0 ⟨1, 0, 0⟩ (qwBranch 0 j).2.1 v ⟨0, 1, 0, -1⟩ (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 0 j).2.2.1) ⟨1, 0, 0⟩).2
        else (qwFour 0 ⟨1, 0, 0⟩ (qwBranch 0 j).2.1 v ⟨0, 1, 0, -1⟩ (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 0 j).2.2.1) ⟨1, 0, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  fin_cases j
  · show cpart false (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨0, 0, -1⟩ ⟨1, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨0, 0, -1⟩ ⟨1, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_100_same_m1_0_m1_ahead v).1, (succ_c0_100_same_m1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨0, 0, -1⟩ ⟨1, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨0, 0, -1⟩ ⟨1, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_100_same_m1_0_m1_behind v).1, (succ_c0_100_same_m1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨0, 0, 1⟩ ⟨1, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨0, 0, 1⟩ ⟨1, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_100_same_m1_0_p1_ahead v).1, (succ_c0_100_same_m1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨0, 0, 1⟩ ⟨1, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨0, 0, 1⟩ ⟨1, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_100_same_m1_0_p1_behind v).1, (succ_c0_100_same_m1_0_p1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨2, 0, -1⟩ ⟨1, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨2, 0, -1⟩ ⟨1, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_100_same_p1_0_m1_ahead v).1, (succ_c0_100_same_p1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨2, 0, -1⟩ ⟨1, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨2, 0, -1⟩ ⟨1, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_100_same_p1_0_m1_behind v).1, (succ_c0_100_same_p1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨2, 0, 1⟩ ⟨1, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨2, 0, 1⟩ ⟨1, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_100_same_p1_0_p1_ahead v).1, (succ_c0_100_same_p1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨2, 0, 1⟩ ⟨1, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨2, 0, 1⟩ ⟨1, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_100_same_p1_0_p1_behind v).1, (succ_c0_100_same_p1_0_p1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨0, 0, -1⟩ ⟨1, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨0, 0, -1⟩ ⟨1, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_100_opp_m1_0_m1_ahead v).1, (succ_c0_100_opp_m1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨0, 0, -1⟩ ⟨1, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨0, 0, -1⟩ ⟨1, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_100_opp_m1_0_m1_behind v).1, (succ_c0_100_opp_m1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨0, 0, 1⟩ ⟨1, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨0, 0, 1⟩ ⟨1, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_100_opp_m1_0_p1_ahead v).1, (succ_c0_100_opp_m1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨0, 0, 1⟩ ⟨1, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨0, 0, 1⟩ ⟨1, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_100_opp_m1_0_p1_behind v).1, (succ_c0_100_opp_m1_0_p1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨2, 0, -1⟩ ⟨1, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨2, 0, -1⟩ ⟨1, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_100_opp_p1_0_m1_ahead v).1, (succ_c0_100_opp_p1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨2, 0, -1⟩ ⟨1, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨2, 0, -1⟩ ⟨1, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_100_opp_p1_0_m1_behind v).1, (succ_c0_100_opp_p1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨2, 0, 1⟩ ⟨1, 0, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨2, 0, 1⟩ ⟨1, 0, 1⟩).2 = 0
    exact ⟨(succ_c0_100_opp_p1_0_p1_ahead v).1, (succ_c0_100_opp_p1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨2, 0, 1⟩ ⟨1, 0, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨2, 0, 1⟩ ⟨1, 0, -1⟩).2 = 0
    exact ⟨(succ_c0_100_opp_p1_0_p1_behind v).1, (succ_c0_100_opp_p1_0_p1_behind v).2.1⟩
  · show (qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨0, -2, -1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_same_m1_m2_m1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨0, -2, 1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_same_m1_m2_p1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨0, 2, -1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_same_m1_p2_m1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨0, 2, 1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_same_m1_p2_p1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨2, -2, -1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_same_p1_m2_m1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨2, -2, 1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_same_p1_m2_p1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨2, 2, -1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_same_p1_p2_m1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩ ⟨2, 2, 1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_same_p1_p2_p1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨0, -2, -1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_opp_m1_m2_m1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨0, -2, 1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_opp_m1_m2_p1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨0, 2, -1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_opp_m1_p2_m1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨0, 2, 1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_opp_m1_p2_p1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨2, -2, -1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_opp_p1_m2_m1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨2, -2, 1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_opp_p1_m2_p1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨2, 2, -1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_opp_p1_p2_m1 v).1
  · show (qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩ ⟨2, 2, 1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_100_opp_p1_p2_p1 v).1

/-- At context 0 and the class place ⟨0, 1, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: at each branch's
pair of places, the side it does not read is nought. -/
theorem qw_unread_class_c0_010 (j : Fin 32) (v : Num4) :
    if (qwBranch 0 j).1 then
      cpart (!(qwBranch 0 j).2.2.2.2) (qwMeet 0 ⟨0, 1, 0⟩ (qwBranch 0 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 0 j).2.2.1) (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 0 j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch 0 j).2.2.2.2) (qwMeet 0 ⟨0, 1, 0⟩ (qwBranch 0 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 0 j).2.2.1) (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 0 j).2.2.2.1)).2 = 0
    else
      (if (qwBranch 0 j).2.2.2.2 then (qwFour 0 ⟨0, 1, 0⟩ (qwBranch 0 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 0 j).2.2.1) ⟨0, 1, 0⟩).2
        else (qwFour 0 ⟨0, 1, 0⟩ (qwBranch 0 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 0 j).2.2.1) ⟨0, 1, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  fin_cases j
  · show cpart false (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨0, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨0, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_010_same_m1_0_m1_ahead v).1, (succ_c0_010_same_m1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨0, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨0, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_010_same_m1_0_m1_behind v).1, (succ_c0_010_same_m1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨0, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨0, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_010_same_m1_0_p1_ahead v).1, (succ_c0_010_same_m1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨0, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨0, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_010_same_m1_0_p1_behind v).1, (succ_c0_010_same_m1_0_p1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨0, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨0, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_010_same_p1_0_m1_ahead v).1, (succ_c0_010_same_p1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨0, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨0, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_010_same_p1_0_m1_behind v).1, (succ_c0_010_same_p1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨0, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨0, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_010_same_p1_0_p1_ahead v).1, (succ_c0_010_same_p1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨0, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨0, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_010_same_p1_0_p1_behind v).1, (succ_c0_010_same_p1_0_p1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨0, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨0, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_010_opp_m1_0_m1_ahead v).1, (succ_c0_010_opp_m1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨0, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨0, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_010_opp_m1_0_m1_behind v).1, (succ_c0_010_opp_m1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨0, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨0, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_010_opp_m1_0_p1_ahead v).1, (succ_c0_010_opp_m1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨0, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨0, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_010_opp_m1_0_p1_behind v).1, (succ_c0_010_opp_m1_0_p1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨0, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨0, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_010_opp_p1_0_m1_ahead v).1, (succ_c0_010_opp_p1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨0, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨0, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_010_opp_p1_0_m1_behind v).1, (succ_c0_010_opp_p1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨0, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨0, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_010_opp_p1_0_p1_ahead v).1, (succ_c0_010_opp_p1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨0, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨0, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_010_opp_p1_0_p1_behind v).1, (succ_c0_010_opp_p1_0_p1_behind v).2.1⟩
  · show (qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, -1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_same_m1_m2_m1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_same_m1_m2_p1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 3, -1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_same_m1_p2_m1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 3, 1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_same_m1_p2_p1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_same_p1_m2_m1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_same_p1_m2_p1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 3, -1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_same_p1_p2_m1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 3, 1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_same_p1_p2_p1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, -1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_opp_m1_m2_m1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_opp_m1_m2_p1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 3, -1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_opp_m1_p2_m1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 3, 1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_opp_m1_p2_p1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_opp_p1_m2_m1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_opp_p1_m2_p1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 3, -1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_opp_p1_p2_m1 v).1
  · show (qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 3, 1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_010_opp_p1_p2_p1 v).1

/-- At context 0 and the class place ⟨1, 1, 0⟩, with the partner holding Sib's coin ⟨-1, 0, 1, 0⟩: at each branch's
pair of places, the side it does not read is nought. -/
theorem qw_unread_class_c0_110 (j : Fin 32) (v : Num4) :
    if (qwBranch 0 j).1 then
      cpart (!(qwBranch 0 j).2.2.2.2) (qwMeet 0 ⟨1, 1, 0⟩ (qwBranch 0 j).2.1 v ⟨-1, 0, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 0 j).2.2.1) (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 0 j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch 0 j).2.2.2.2) (qwMeet 0 ⟨1, 1, 0⟩ (qwBranch 0 j).2.1 v ⟨-1, 0, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 0 j).2.2.1) (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 0 j).2.2.2.1)).2 = 0
    else
      (if (qwBranch 0 j).2.2.2.2 then (qwFour 0 ⟨1, 1, 0⟩ (qwBranch 0 j).2.1 v ⟨-1, 0, 1, 0⟩ (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 0 j).2.2.1) ⟨1, 1, 0⟩).2
        else (qwFour 0 ⟨1, 1, 0⟩ (qwBranch 0 j).2.1 v ⟨-1, 0, 1, 0⟩ (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 0 j).2.2.1) ⟨1, 1, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  fin_cases j
  · show cpart false (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨0, 1, -1⟩ ⟨1, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨0, 1, -1⟩ ⟨1, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_110_same_m1_0_m1_ahead v).1, (succ_c0_110_same_m1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨0, 1, -1⟩ ⟨1, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨0, 1, -1⟩ ⟨1, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_110_same_m1_0_m1_behind v).1, (succ_c0_110_same_m1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨0, 1, 1⟩ ⟨1, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨0, 1, 1⟩ ⟨1, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_110_same_m1_0_p1_ahead v).1, (succ_c0_110_same_m1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨0, 1, 1⟩ ⟨1, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨0, 1, 1⟩ ⟨1, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_110_same_m1_0_p1_behind v).1, (succ_c0_110_same_m1_0_p1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨2, 1, -1⟩ ⟨1, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨2, 1, -1⟩ ⟨1, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_110_same_p1_0_m1_ahead v).1, (succ_c0_110_same_p1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨2, 1, -1⟩ ⟨1, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨2, 1, -1⟩ ⟨1, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_110_same_p1_0_m1_behind v).1, (succ_c0_110_same_p1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨2, 1, 1⟩ ⟨1, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨2, 1, 1⟩ ⟨1, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_110_same_p1_0_p1_ahead v).1, (succ_c0_110_same_p1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨2, 1, 1⟩ ⟨1, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨2, 1, 1⟩ ⟨1, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_110_same_p1_0_p1_behind v).1, (succ_c0_110_same_p1_0_p1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨0, 1, -1⟩ ⟨1, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨0, 1, -1⟩ ⟨1, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_110_opp_m1_0_m1_ahead v).1, (succ_c0_110_opp_m1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨0, 1, -1⟩ ⟨1, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨0, 1, -1⟩ ⟨1, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_110_opp_m1_0_m1_behind v).1, (succ_c0_110_opp_m1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨0, 1, 1⟩ ⟨1, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨0, 1, 1⟩ ⟨1, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_110_opp_m1_0_p1_ahead v).1, (succ_c0_110_opp_m1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨0, 1, 1⟩ ⟨1, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨0, 1, 1⟩ ⟨1, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_110_opp_m1_0_p1_behind v).1, (succ_c0_110_opp_m1_0_p1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨2, 1, -1⟩ ⟨1, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨2, 1, -1⟩ ⟨1, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_110_opp_p1_0_m1_ahead v).1, (succ_c0_110_opp_p1_0_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨2, 1, -1⟩ ⟨1, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨2, 1, -1⟩ ⟨1, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_110_opp_p1_0_m1_behind v).1, (succ_c0_110_opp_p1_0_m1_behind v).2.1⟩
  · show cpart false (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨2, 1, 1⟩ ⟨1, 1, 1⟩).1 = 0 ∧ cpart false (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨2, 1, 1⟩ ⟨1, 1, 1⟩).2 = 0
    exact ⟨(succ_c0_110_opp_p1_0_p1_ahead v).1, (succ_c0_110_opp_p1_0_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨2, 1, 1⟩ ⟨1, 1, -1⟩).1 = 0 ∧ cpart true (qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨2, 1, 1⟩ ⟨1, 1, -1⟩).2 = 0
    exact ⟨(succ_c0_110_opp_p1_0_p1_behind v).1, (succ_c0_110_opp_p1_0_p1_behind v).2.1⟩
  · show (qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨0, -1, -1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_same_m1_m2_m1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨0, -1, 1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_same_m1_m2_p1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨0, 3, -1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_same_m1_p2_m1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨0, 3, 1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_same_m1_p2_p1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨2, -1, -1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_same_p1_m2_m1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨2, -1, 1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_same_p1_m2_p1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨2, 3, -1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_same_p1_p2_m1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩ ⟨2, 3, 1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_same_p1_p2_p1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨0, -1, -1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_opp_m1_m2_m1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨0, -1, 1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_opp_m1_m2_p1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨0, 3, -1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_opp_m1_p2_m1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨0, 3, 1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_opp_m1_p2_p1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨2, -1, -1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_opp_p1_m2_m1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨2, -1, 1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_opp_p1_m2_p1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨2, 3, -1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_opp_p1_p2_m1 v).1
  · show (qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩ ⟨2, 3, 1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c0_110_opp_p1_p2_p1 v).1

/-- At context 1 and the class place ⟨0, 0, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: at each branch's
pair of places, the side it does not read is nought. -/
theorem qw_unread_class_c1_000 (j : Fin 32) (v : Num4) :
    if (qwBranch 1 j).1 then
      cpart (!(qwBranch 1 j).2.2.2.2) (qwMeet 1 ⟨0, 0, 0⟩ (qwBranch 1 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 1 j).2.2.1) (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 1 j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch 1 j).2.2.2.2) (qwMeet 1 ⟨0, 0, 0⟩ (qwBranch 1 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 1 j).2.2.1) (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 1 j).2.2.2.1)).2 = 0
    else
      (if (qwBranch 1 j).2.2.2.2 then (qwFour 1 ⟨0, 0, 0⟩ (qwBranch 1 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 1 j).2.2.1) ⟨0, 0, 0⟩).2
        else (qwFour 1 ⟨0, 0, 0⟩ (qwBranch 1 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 1 j).2.2.1) ⟨0, 0, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  fin_cases j
  · show cpart false (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 0⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 0⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_same_m1_m1_0_ahead v).1, (succ_c1_000_same_m1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 0⟩ ⟨-1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 0⟩ ⟨-1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_same_m1_m1_0_behind v).1, (succ_c1_000_same_m1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 0⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 0⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_same_m1_p1_0_ahead v).1, (succ_c1_000_same_m1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 0⟩ ⟨-1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 0⟩ ⟨-1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_same_m1_p1_0_behind v).1, (succ_c1_000_same_m1_p1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 0⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 0⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_same_p1_m1_0_ahead v).1, (succ_c1_000_same_p1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 0⟩ ⟨-1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 0⟩ ⟨-1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_same_p1_m1_0_behind v).1, (succ_c1_000_same_p1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 0⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 0⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_same_p1_p1_0_ahead v).1, (succ_c1_000_same_p1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 0⟩ ⟨-1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 0⟩ ⟨-1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_same_p1_p1_0_behind v).1, (succ_c1_000_same_p1_p1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 0⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 0⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_opp_m1_m1_0_ahead v).1, (succ_c1_000_opp_m1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 0⟩ ⟨-1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 0⟩ ⟨-1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_opp_m1_m1_0_behind v).1, (succ_c1_000_opp_m1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 0⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 0⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_opp_m1_p1_0_ahead v).1, (succ_c1_000_opp_m1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 0⟩ ⟨-1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 0⟩ ⟨-1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_opp_m1_p1_0_behind v).1, (succ_c1_000_opp_m1_p1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 0⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 0⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_opp_p1_m1_0_ahead v).1, (succ_c1_000_opp_p1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 0⟩ ⟨-1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 0⟩ ⟨-1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_opp_p1_m1_0_behind v).1, (succ_c1_000_opp_p1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 0⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 0⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_opp_p1_p1_0_ahead v).1, (succ_c1_000_opp_p1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 0⟩ ⟨-1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 0⟩ ⟨-1, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_000_opp_p1_p1_0_behind v).1, (succ_c1_000_opp_p1_p1_0_behind v).2.1⟩
  · show (qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, -2⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_same_m1_m1_m2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 2⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_same_m1_m1_p2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -2⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_same_m1_p1_m2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 2⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_same_m1_p1_p2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -2⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_same_p1_m1_m2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 2⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_same_p1_m1_p2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -2⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_same_p1_p1_m2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 2⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_same_p1_p1_p2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, -2⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_opp_m1_m1_m2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 2⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_opp_m1_m1_p2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -2⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_opp_m1_p1_m2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 2⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_opp_m1_p1_p2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -2⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_opp_p1_m1_m2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 2⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_opp_p1_m1_p2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -2⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_opp_p1_p1_m2 v).1
  · show (qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 2⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_000_opp_p1_p1_p2 v).1

/-- At context 1 and the class place ⟨1, 0, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: at each branch's
pair of places, the side it does not read is nought. -/
theorem qw_unread_class_c1_100 (j : Fin 32) (v : Num4) :
    if (qwBranch 1 j).1 then
      cpart (!(qwBranch 1 j).2.2.2.2) (qwMeet 1 ⟨1, 0, 0⟩ (qwBranch 1 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 1 j).2.2.1) (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 1 j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch 1 j).2.2.2.2) (qwMeet 1 ⟨1, 0, 0⟩ (qwBranch 1 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 1 j).2.2.1) (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 1 j).2.2.2.1)).2 = 0
    else
      (if (qwBranch 1 j).2.2.2.2 then (qwFour 1 ⟨1, 0, 0⟩ (qwBranch 1 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 1 j).2.2.1) ⟨1, 0, 0⟩).2
        else (qwFour 1 ⟨1, 0, 0⟩ (qwBranch 1 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 1 j).2.2.1) ⟨1, 0, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  fin_cases j
  · show cpart false (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 0⟩ ⟨2, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 0⟩ ⟨2, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_same_m1_m1_0_ahead v).1, (succ_c1_100_same_m1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 0⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 0⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_same_m1_m1_0_behind v).1, (succ_c1_100_same_m1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 0⟩ ⟨2, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 0⟩ ⟨2, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_same_m1_p1_0_ahead v).1, (succ_c1_100_same_m1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_same_m1_p1_0_behind v).1, (succ_c1_100_same_m1_p1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, 0⟩ ⟨2, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, 0⟩ ⟨2, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_same_p1_m1_0_ahead v).1, (succ_c1_100_same_p1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, 0⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, 0⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_same_p1_m1_0_behind v).1, (succ_c1_100_same_p1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, 0⟩ ⟨2, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, 0⟩ ⟨2, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_same_p1_p1_0_ahead v).1, (succ_c1_100_same_p1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, 0⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, 0⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_same_p1_p1_0_behind v).1, (succ_c1_100_same_p1_p1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 0⟩ ⟨2, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 0⟩ ⟨2, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_opp_m1_m1_0_ahead v).1, (succ_c1_100_opp_m1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 0⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 0⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_opp_m1_m1_0_behind v).1, (succ_c1_100_opp_m1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 0⟩ ⟨2, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 0⟩ ⟨2, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_opp_m1_p1_0_ahead v).1, (succ_c1_100_opp_m1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_opp_m1_p1_0_behind v).1, (succ_c1_100_opp_m1_p1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, 0⟩ ⟨2, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, 0⟩ ⟨2, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_opp_p1_m1_0_ahead v).1, (succ_c1_100_opp_p1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, 0⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, 0⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_opp_p1_m1_0_behind v).1, (succ_c1_100_opp_p1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, 0⟩ ⟨2, 0, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, 0⟩ ⟨2, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_opp_p1_p1_0_ahead v).1, (succ_c1_100_opp_p1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, 0⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, 0⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c1_100_opp_p1_p1_0_behind v).1, (succ_c1_100_opp_p1_p1_0_behind v).2.1⟩
  · show (qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -2⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_same_m1_m1_m2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 2⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_same_m1_m1_p2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -2⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_same_m1_p1_m2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 2⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_same_m1_p1_p2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, -2⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_same_p1_m1_m2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, 2⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_same_p1_m1_p2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, -2⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_same_p1_p1_m2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, 2⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_same_p1_p1_p2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -2⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_opp_m1_m1_m2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 2⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_opp_m1_m1_p2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -2⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_opp_m1_p1_m2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 2⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_opp_m1_p1_p2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, -2⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_opp_p1_m1_m2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, 2⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_opp_p1_m1_p2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, -2⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_opp_p1_p1_m2 v).1
  · show (qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, 2⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_100_opp_p1_p1_p2 v).1

/-- At context 1 and the class place ⟨0, 1, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: at each branch's
pair of places, the side it does not read is nought. -/
theorem qw_unread_class_c1_010 (j : Fin 32) (v : Num4) :
    if (qwBranch 1 j).1 then
      cpart (!(qwBranch 1 j).2.2.2.2) (qwMeet 1 ⟨0, 1, 0⟩ (qwBranch 1 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 1 j).2.2.1) (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 1 j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch 1 j).2.2.2.2) (qwMeet 1 ⟨0, 1, 0⟩ (qwBranch 1 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 1 j).2.2.1) (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 1 j).2.2.2.1)).2 = 0
    else
      (if (qwBranch 1 j).2.2.2.2 then (qwFour 1 ⟨0, 1, 0⟩ (qwBranch 1 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 1 j).2.2.1) ⟨0, 1, 0⟩).2
        else (qwFour 1 ⟨0, 1, 0⟩ (qwBranch 1 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 1 j).2.2.1) ⟨0, 1, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  fin_cases j
  · show cpart false (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 0⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 0⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_same_m1_m1_0_ahead v).1, (succ_c1_010_same_m1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 0⟩ ⟨-1, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 0⟩ ⟨-1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_same_m1_m1_0_behind v).1, (succ_c1_010_same_m1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 2, 0⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 2, 0⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_same_m1_p1_0_ahead v).1, (succ_c1_010_same_m1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 2, 0⟩ ⟨-1, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 2, 0⟩ ⟨-1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_same_m1_p1_0_behind v).1, (succ_c1_010_same_m1_p1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, 0⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, 0⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_same_p1_m1_0_ahead v).1, (succ_c1_010_same_p1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, 0⟩ ⟨-1, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, 0⟩ ⟨-1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_same_p1_m1_0_behind v).1, (succ_c1_010_same_p1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 2, 0⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 2, 0⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_same_p1_p1_0_ahead v).1, (succ_c1_010_same_p1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 2, 0⟩ ⟨-1, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 2, 0⟩ ⟨-1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_same_p1_p1_0_behind v).1, (succ_c1_010_same_p1_p1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 0⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 0⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_opp_m1_m1_0_ahead v).1, (succ_c1_010_opp_m1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 0⟩ ⟨-1, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 0⟩ ⟨-1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_opp_m1_m1_0_behind v).1, (succ_c1_010_opp_m1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 2, 0⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 2, 0⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_opp_m1_p1_0_ahead v).1, (succ_c1_010_opp_m1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 2, 0⟩ ⟨-1, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 2, 0⟩ ⟨-1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_opp_m1_p1_0_behind v).1, (succ_c1_010_opp_m1_p1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, 0⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, 0⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_opp_p1_m1_0_ahead v).1, (succ_c1_010_opp_p1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, 0⟩ ⟨-1, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, 0⟩ ⟨-1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_opp_p1_m1_0_behind v).1, (succ_c1_010_opp_p1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 2, 0⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 2, 0⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_opp_p1_p1_0_ahead v).1, (succ_c1_010_opp_p1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 2, 0⟩ ⟨-1, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 2, 0⟩ ⟨-1, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_010_opp_p1_p1_0_behind v).1, (succ_c1_010_opp_p1_p1_0_behind v).2.1⟩
  · show (qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, -2⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_same_m1_m1_m2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 2⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_same_m1_m1_p2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 2, -2⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_same_m1_p1_m2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 2, 2⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_same_m1_p1_p2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, -2⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_same_p1_m1_m2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 0, 2⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_same_p1_m1_p2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 2, -2⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_same_p1_p1_m2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 2, 2⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_same_p1_p1_p2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, -2⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_opp_m1_m1_m2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 0, 2⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_opp_m1_m1_p2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 2, -2⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_opp_m1_p1_m2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 2, 2⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_opp_m1_p1_p2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, -2⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_opp_p1_m1_m2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 0, 2⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_opp_p1_m1_p2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 2, -2⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_opp_p1_p1_m2 v).1
  · show (qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 2, 2⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_010_opp_p1_p1_p2 v).1

/-- At context 1 and the class place ⟨1, 1, 0⟩, with the partner holding Sib's coin ⟨-1, 0, 0, 1⟩: at each branch's
pair of places, the side it does not read is nought. -/
theorem qw_unread_class_c1_110 (j : Fin 32) (v : Num4) :
    if (qwBranch 1 j).1 then
      cpart (!(qwBranch 1 j).2.2.2.2) (qwMeet 1 ⟨1, 1, 0⟩ (qwBranch 1 j).2.1 v ⟨-1, 0, 0, 1⟩
        (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 1 j).2.2.1) (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 1 j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch 1 j).2.2.2.2) (qwMeet 1 ⟨1, 1, 0⟩ (qwBranch 1 j).2.1 v ⟨-1, 0, 0, 1⟩
        (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 1 j).2.2.1) (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 1 j).2.2.2.1)).2 = 0
    else
      (if (qwBranch 1 j).2.2.2.2 then (qwFour 1 ⟨1, 1, 0⟩ (qwBranch 1 j).2.1 v ⟨-1, 0, 0, 1⟩ (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 1 j).2.2.1) ⟨1, 1, 0⟩).2
        else (qwFour 1 ⟨1, 1, 0⟩ (qwBranch 1 j).2.1 v ⟨-1, 0, 0, 1⟩ (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 1 j).2.2.1) ⟨1, 1, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  fin_cases j
  · show cpart false (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨0, 0, 0⟩ ⟨2, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨0, 0, 0⟩ ⟨2, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_same_m1_m1_0_ahead v).1, (succ_c1_110_same_m1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨0, 0, 0⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨0, 0, 0⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_same_m1_m1_0_behind v).1, (succ_c1_110_same_m1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨0, 2, 0⟩ ⟨2, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨0, 2, 0⟩ ⟨2, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_same_m1_p1_0_ahead v).1, (succ_c1_110_same_m1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨0, 2, 0⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨0, 2, 0⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_same_m1_p1_0_behind v).1, (succ_c1_110_same_m1_p1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨2, 0, 0⟩ ⟨2, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨2, 0, 0⟩ ⟨2, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_same_p1_m1_0_ahead v).1, (succ_c1_110_same_p1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨2, 0, 0⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨2, 0, 0⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_same_p1_m1_0_behind v).1, (succ_c1_110_same_p1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨2, 2, 0⟩ ⟨2, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨2, 2, 0⟩ ⟨2, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_same_p1_p1_0_ahead v).1, (succ_c1_110_same_p1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨2, 2, 0⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨2, 2, 0⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_same_p1_p1_0_behind v).1, (succ_c1_110_same_p1_p1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨0, 0, 0⟩ ⟨2, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨0, 0, 0⟩ ⟨2, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_opp_m1_m1_0_ahead v).1, (succ_c1_110_opp_m1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨0, 0, 0⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨0, 0, 0⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_opp_m1_m1_0_behind v).1, (succ_c1_110_opp_m1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨0, 2, 0⟩ ⟨2, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨0, 2, 0⟩ ⟨2, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_opp_m1_p1_0_ahead v).1, (succ_c1_110_opp_m1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨0, 2, 0⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨0, 2, 0⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_opp_m1_p1_0_behind v).1, (succ_c1_110_opp_m1_p1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨2, 0, 0⟩ ⟨2, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨2, 0, 0⟩ ⟨2, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_opp_p1_m1_0_ahead v).1, (succ_c1_110_opp_p1_m1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨2, 0, 0⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨2, 0, 0⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_opp_p1_m1_0_behind v).1, (succ_c1_110_opp_p1_m1_0_behind v).2.1⟩
  · show cpart false (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨2, 2, 0⟩ ⟨2, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨2, 2, 0⟩ ⟨2, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_opp_p1_p1_0_ahead v).1, (succ_c1_110_opp_p1_p1_0_ahead v).2.1⟩
  · show cpart true (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨2, 2, 0⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart true (qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨2, 2, 0⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c1_110_opp_p1_p1_0_behind v).1, (succ_c1_110_opp_p1_p1_0_behind v).2.1⟩
  · show (qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨0, 0, -2⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_same_m1_m1_m2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨0, 0, 2⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_same_m1_m1_p2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨0, 2, -2⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_same_m1_p1_m2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨0, 2, 2⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_same_m1_p1_p2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨2, 0, -2⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_same_p1_m1_m2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨2, 0, 2⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_same_p1_m1_p2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨2, 2, -2⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_same_p1_p1_m2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩ ⟨2, 2, 2⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_same_p1_p1_p2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨0, 0, -2⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_opp_m1_m1_m2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨0, 0, 2⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_opp_m1_m1_p2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨0, 2, -2⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_opp_m1_p1_m2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨0, 2, 2⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_opp_m1_p1_p2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨2, 0, -2⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_opp_p1_m1_m2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨2, 0, 2⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_opp_p1_m1_p2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨2, 2, -2⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_opp_p1_p1_m2 v).1
  · show (qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩ ⟨2, 2, 2⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c1_110_opp_p1_p1_p2 v).1

/-- At context 2 and the class place ⟨0, 0, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: at each branch's
pair of places, the side it does not read is nought. -/
theorem qw_unread_class_c2_000 (j : Fin 32) (v : Num4) :
    if (qwBranch 2 j).1 then
      cpart (!(qwBranch 2 j).2.2.2.2) (qwMeet 2 ⟨0, 0, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 2 j).2.2.1) (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 2 j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch 2 j).2.2.2.2) (qwMeet 2 ⟨0, 0, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 2 j).2.2.1) (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 2 j).2.2.2.1)).2 = 0
    else
      (if (qwBranch 2 j).2.2.2.2 then (qwFour 2 ⟨0, 0, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 2 j).2.2.1) ⟨0, 0, 0⟩).2
        else (qwFour 2 ⟨0, 0, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (qwBranch 2 j).2.2.1) ⟨0, 0, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  fin_cases j
  · show cpart false (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_same_0_m1_m1_ahead v).1, (succ_c2_000_same_0_m1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_same_0_m1_m1_behind v).1, (succ_c2_000_same_0_m1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_same_0_m1_p1_ahead v).1, (succ_c2_000_same_0_m1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_same_0_m1_p1_behind v).1, (succ_c2_000_same_0_m1_p1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_same_0_p1_m1_ahead v).1, (succ_c2_000_same_0_p1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_same_0_p1_m1_behind v).1, (succ_c2_000_same_0_p1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_same_0_p1_p1_ahead v).1, (succ_c2_000_same_0_p1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_same_0_p1_p1_behind v).1, (succ_c2_000_same_0_p1_p1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_opp_0_m1_m1_ahead v).1, (succ_c2_000_opp_0_m1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_opp_0_m1_m1_behind v).1, (succ_c2_000_opp_0_m1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_opp_0_m1_p1_ahead v).1, (succ_c2_000_opp_0_m1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_opp_0_m1_p1_behind v).1, (succ_c2_000_opp_0_m1_p1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_opp_0_p1_m1_ahead v).1, (succ_c2_000_opp_0_p1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_opp_0_p1_m1_behind v).1, (succ_c2_000_opp_0_p1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_opp_0_p1_p1_ahead v).1, (succ_c2_000_opp_0_p1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_000_opp_0_p1_p1_behind v).1, (succ_c2_000_opp_0_p1_p1_behind v).2.1⟩
  · show (qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, -1, -1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_same_m2_m1_m1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, -1, 1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_same_m2_m1_p1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, 1, -1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_same_m2_p1_m1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, 1, 1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_same_m2_p1_p1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, -1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_same_p2_m1_m1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, 1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_same_p2_m1_p1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, -1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_same_p2_p1_m1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, 1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_same_p2_p1_p1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, -1, -1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_opp_m2_m1_m1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, -1, 1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_opp_m2_m1_p1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, 1, -1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_opp_m2_p1_m1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, 1, 1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_opp_m2_p1_p1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, -1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_opp_p2_m1_m1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, 1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_opp_p2_m1_p1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, -1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_opp_p2_p1_m1 v).1
  · show (qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, 1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_000_opp_p2_p1_p1 v).1

/-- At context 2 and the class place ⟨1, 0, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: at each branch's
pair of places, the side it does not read is nought. -/
theorem qw_unread_class_c2_100 (j : Fin 32) (v : Num4) :
    if (qwBranch 2 j).1 then
      cpart (!(qwBranch 2 j).2.2.2.2) (qwMeet 2 ⟨1, 0, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 2 j).2.2.1) (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 2 j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch 2 j).2.2.2.2) (qwMeet 2 ⟨1, 0, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 1, 0⟩
        (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 2 j).2.2.1) (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 2 j).2.2.2.1)).2 = 0
    else
      (if (qwBranch 2 j).2.2.2.2 then (qwFour 2 ⟨1, 0, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 2 j).2.2.1) ⟨1, 0, 0⟩).2
        else (qwFour 2 ⟨1, 0, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 1, 0⟩ (APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (qwBranch 2 j).2.2.1) ⟨1, 0, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  fin_cases j
  · show cpart false (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_same_0_m1_m1_ahead v).1, (succ_c2_100_same_0_m1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_same_0_m1_m1_behind v).1, (succ_c2_100_same_0_m1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_same_0_m1_p1_ahead v).1, (succ_c2_100_same_0_m1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_same_0_m1_p1_behind v).1, (succ_c2_100_same_0_m1_p1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_same_0_p1_m1_ahead v).1, (succ_c2_100_same_0_p1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_same_0_p1_m1_behind v).1, (succ_c2_100_same_0_p1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_same_0_p1_p1_ahead v).1, (succ_c2_100_same_0_p1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_same_0_p1_p1_behind v).1, (succ_c2_100_same_0_p1_p1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_opp_0_m1_m1_ahead v).1, (succ_c2_100_opp_0_m1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_opp_0_m1_m1_behind v).1, (succ_c2_100_opp_0_m1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_opp_0_m1_p1_ahead v).1, (succ_c2_100_opp_0_m1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_opp_0_m1_p1_behind v).1, (succ_c2_100_opp_0_m1_p1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_opp_0_p1_m1_ahead v).1, (succ_c2_100_opp_0_p1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_opp_0_p1_m1_behind v).1, (succ_c2_100_opp_0_p1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_opp_0_p1_p1_ahead v).1, (succ_c2_100_opp_0_p1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).2 = 0
    exact ⟨(succ_c2_100_opp_0_p1_p1_behind v).1, (succ_c2_100_opp_0_p1_p1_behind v).2.1⟩
  · show (qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, -1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_same_m2_m1_m1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_same_m2_m1_p1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_same_m2_p1_m1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_same_m2_p1_p1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, -1, -1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_same_p2_m1_m1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, -1, 1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_same_p2_m1_p1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, 1, -1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_same_p2_p1_m1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, 1, 1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_same_p2_p1_p1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, -1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_opp_m2_m1_m1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_opp_m2_m1_p1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_opp_m2_p1_m1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_opp_m2_p1_p1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, -1, -1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_opp_p2_m1_m1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, -1, 1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_opp_p2_m1_p1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, 1, -1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_opp_p2_p1_m1 v).1
  · show (qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, 1, 1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_100_opp_p2_p1_p1 v).1

/-- At context 2 and the class place ⟨0, 1, 0⟩, with the partner holding Sib's coin ⟨0, 1, 0, 1⟩: at each branch's
pair of places, the side it does not read is nought. -/
theorem qw_unread_class_c2_010 (j : Fin 32) (v : Num4) :
    if (qwBranch 2 j).1 then
      cpart (!(qwBranch 2 j).2.2.2.2) (qwMeet 2 ⟨0, 1, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 0, 1⟩
        (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 2 j).2.2.1) (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 2 j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch 2 j).2.2.2.2) (qwMeet 2 ⟨0, 1, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 0, 1⟩
        (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 2 j).2.2.1) (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 2 j).2.2.2.1)).2 = 0
    else
      (if (qwBranch 2 j).2.2.2.2 then (qwFour 2 ⟨0, 1, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 0, 1⟩ (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 2 j).2.2.1) ⟨0, 1, 0⟩).2
        else (qwFour 2 ⟨0, 1, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 0, 1⟩ (APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (qwBranch 2 j).2.2.1) ⟨0, 1, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  fin_cases j
  · show cpart false (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_010_same_0_m1_m1_ahead v).1, (succ_c2_010_same_0_m1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_010_same_0_m1_m1_behind v).1, (succ_c2_010_same_0_m1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_010_same_0_m1_p1_ahead v).1, (succ_c2_010_same_0_m1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_010_same_0_m1_p1_behind v).1, (succ_c2_010_same_0_m1_p1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_010_same_0_p1_m1_ahead v).1, (succ_c2_010_same_0_p1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_010_same_0_p1_m1_behind v).1, (succ_c2_010_same_0_p1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_010_same_0_p1_p1_ahead v).1, (succ_c2_010_same_0_p1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_010_same_0_p1_p1_behind v).1, (succ_c2_010_same_0_p1_p1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_010_opp_0_m1_m1_ahead v).1, (succ_c2_010_opp_0_m1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_010_opp_0_m1_m1_behind v).1, (succ_c2_010_opp_0_m1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_010_opp_0_m1_p1_ahead v).1, (succ_c2_010_opp_0_m1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_010_opp_0_m1_p1_behind v).1, (succ_c2_010_opp_0_m1_p1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_010_opp_0_p1_m1_ahead v).1, (succ_c2_010_opp_0_p1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_010_opp_0_p1_m1_behind v).1, (succ_c2_010_opp_0_p1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_010_opp_0_p1_p1_ahead v).1, (succ_c2_010_opp_0_p1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_010_opp_0_p1_p1_behind v).1, (succ_c2_010_opp_0_p1_p1_behind v).2.1⟩
  · show (qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 0, -1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_same_m2_m1_m1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 0, 1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_same_m2_m1_p1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 2, -1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_same_m2_p1_m1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 2, 1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_same_m2_p1_p1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 0, -1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_same_p2_m1_m1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 0, 1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_same_p2_m1_p1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 2, -1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_same_p2_p1_m1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 2, 1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_same_p2_p1_p1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 0, -1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_opp_m2_m1_m1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 0, 1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_opp_m2_m1_p1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 2, -1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_opp_m2_p1_m1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 2, 1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_opp_m2_p1_p1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 0, -1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_opp_p2_m1_m1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 0, 1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_opp_p2_m1_p1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 2, -1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_opp_p2_p1_m1 v).1
  · show (qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 2, 1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_010_opp_p2_p1_p1 v).1

/-- At context 2 and the class place ⟨1, 1, 0⟩, with the partner holding Sib's coin ⟨0, 1, 0, 1⟩: at each branch's
pair of places, the side it does not read is nought. -/
theorem qw_unread_class_c2_110 (j : Fin 32) (v : Num4) :
    if (qwBranch 2 j).1 then
      cpart (!(qwBranch 2 j).2.2.2.2) (qwMeet 2 ⟨1, 1, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 0, 1⟩
        (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 2 j).2.2.1) (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 2 j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch 2 j).2.2.2.2) (qwMeet 2 ⟨1, 1, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 0, 1⟩
        (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 2 j).2.2.1) (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 2 j).2.2.2.1)).2 = 0
    else
      (if (qwBranch 2 j).2.2.2.2 then (qwFour 2 ⟨1, 1, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 0, 1⟩ (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 2 j).2.2.1) ⟨1, 1, 0⟩).2
        else (qwFour 2 ⟨1, 1, 0⟩ (qwBranch 2 j).2.1 v ⟨0, 1, 0, 1⟩ (APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (qwBranch 2 j).2.2.1) ⟨1, 1, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  fin_cases j
  · show cpart false (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_110_same_0_m1_m1_ahead v).1, (succ_c2_110_same_0_m1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_110_same_0_m1_m1_behind v).1, (succ_c2_110_same_0_m1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_110_same_0_m1_p1_ahead v).1, (succ_c2_110_same_0_m1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_110_same_0_m1_p1_behind v).1, (succ_c2_110_same_0_m1_p1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_110_same_0_p1_m1_ahead v).1, (succ_c2_110_same_0_p1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_110_same_0_p1_m1_behind v).1, (succ_c2_110_same_0_p1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_110_same_0_p1_p1_ahead v).1, (succ_c2_110_same_0_p1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_110_same_0_p1_p1_behind v).1, (succ_c2_110_same_0_p1_p1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_110_opp_0_m1_m1_ahead v).1, (succ_c2_110_opp_0_m1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_110_opp_0_m1_m1_behind v).1, (succ_c2_110_opp_0_m1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_110_opp_0_m1_p1_ahead v).1, (succ_c2_110_opp_0_m1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_110_opp_0_m1_p1_behind v).1, (succ_c2_110_opp_0_m1_p1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_110_opp_0_p1_m1_ahead v).1, (succ_c2_110_opp_0_p1_m1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_110_opp_0_p1_m1_behind v).1, (succ_c2_110_opp_0_p1_m1_behind v).2.1⟩
  · show cpart false (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩).2 = 0
    exact ⟨(succ_c2_110_opp_0_p1_p1_ahead v).1, (succ_c2_110_opp_0_p1_p1_ahead v).2.1⟩
  · show cpart true (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩).2 = 0
    exact ⟨(succ_c2_110_opp_0_p1_p1_behind v).1, (succ_c2_110_opp_0_p1_p1_behind v).2.1⟩
  · show (qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 0, -1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_same_m2_m1_m1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 0, 1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_same_m2_m1_p1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 2, -1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_same_m2_p1_m1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 2, 1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_same_m2_p1_p1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 0, -1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_same_p2_m1_m1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 0, 1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_same_p2_m1_p1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 2, -1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_same_p2_p1_m1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 2, 1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_same_p2_p1_p1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 0, -1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_opp_m2_m1_m1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 0, 1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_opp_m2_m1_p1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 2, -1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_opp_m2_p1_m1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 2, 1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_opp_m2_p1_p1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 0, -1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_opp_p2_m1_m1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 0, 1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_opp_p2_m1_p1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 2, -1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_opp_p2_p1_m1 v).1
  · show (qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 2, 1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩
    exact (miss_c2_110_opp_p2_p1_p1 v).1

end APFOne.QuarterAll
