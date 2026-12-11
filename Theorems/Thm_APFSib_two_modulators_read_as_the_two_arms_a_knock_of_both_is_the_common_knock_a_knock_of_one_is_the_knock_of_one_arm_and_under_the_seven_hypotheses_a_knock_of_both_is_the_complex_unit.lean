/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_two_modulators_read_as_the_two_arms_a_knock_of_both_is_the_common_knock_a_knock_of_one_is_the_knock_of_one_arm_and_under_the_seven_hypotheses_a_knock_of_both_is_the_complex_unit
title: Stage 3 of the plan of 12:03 today joined to stage 6
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The files imported below, and the author's word named in the page of 2026-12-03 that
 carries this file.
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs.
statement: in words. The builder typed on 26 November that two modulators read as signs are the number of a
 place of the grid world, that a knock of both is the turn in place by the unit, and that a knock of one alone
 turns one part and leaves the other. This seat typed at 11:46 today that a number at a place, read part for
 part, is what two arms hold, with the turn in place by the unit the common knock. Here the two are put
 together. With the rings settled, a knock of both modulators is the common knock of the two arms, and a knock
 of one modulator alone is the knock of one arm. So under the seven hypotheses of the sharper chain joined of
 11:55 today, what a knock of both modulators does is a central square root of minus one of the algebra the
 counts generate. The seven hypotheses are not derived here. The reading of the two outputs as signs is the
 builder's definition, and that signs add is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFMark_two_modulators_read_as_the_number_of_a_place_of_the_grid_world_a_knock_of_both_is_its_common_turn_and_a_gain_of_a_side_keeps_one_modulator_and_drops_the_other
import Theorems.Thm_APFSib_the_librarys_number_at_a_place_is_an_instance_of_the_chain_joined_and_where_the_knock_of_one_arm_is_a_process_the_counts_alone_generate_the_central_square_root_of_minus_one
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.ModulatorsAsArms

open Matrix APFSib.ChainJoined APFSib.NumberAsArms APFPaper6.TurnRule3 APFMark.Inside APFMark.Wired

/-- With the rings settled, a knock of both modulators is the common knock of the two arms. -/
theorem with_the_rings_settled_a_knock_of_both_modulators_is_the_common_knock_of_the_two_arms
    (z1 z2 : APFMark.Wired.St modulator) (h1 : APFPaper5.K1.SideAndRing.held (readsCell z1))
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell z2)) :
    armsPlain (numOfTwo (knockIn cellIn z1) (knockIn cellIn z2)) =
      knockBoth *ᵥ armsPlain (numOfTwo z1 z2) := by
  rw [with_the_rings_settled_a_knock_of_both_modulators_is_the_turn_in_place_by_the_unit z1 z2 h1 h2]
  exact
    (read_part_for_part_the_common_quarter_turn_and_the_turn_in_place_by_the_grids_unit_are_the_common_knock
      (numOfTwo z1 z2)).2

/-- A number with its first part turned a quarter is the knock of the first arm, and with its second part
turned a quarter the knock of the second arm. -/
theorem read_part_for_part_a_quarter_turn_of_one_part_of_a_number_is_the_knock_of_one_arm (q : Num4) :
    armsPlain ⟨-q.x, q.r, q.y, q.z⟩ = (knockBoth * onArm₁ + onArm₂) *ᵥ armsPlain q ∧
    armsPlain ⟨q.r, q.x, -q.z, q.y⟩ = (onArm₁ + knockBoth * onArm₂) *ᵥ armsPlain q := by
  constructor
  · funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.add_apply, Matrix.mul_apply]
    fin_cases i <;> simp [armsPlain, knockBoth, onArm₁, onArm₂]
  · funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.add_apply, Matrix.mul_apply]
    fin_cases i <;> simp [armsPlain, knockBoth, onArm₁, onArm₂]

/-- With the ring settled, a knock of one modulator alone is the knock of one arm. -/
theorem with_the_ring_settled_a_knock_of_one_modulator_alone_is_the_knock_of_one_arm
    (z1 z2 : APFMark.Wired.St modulator) :
    (APFPaper5.K1.SideAndRing.held (readsCell z1) →
        armsPlain (numOfTwo (knockIn cellIn z1) z2) =
          (knockBoth * onArm₁ + onArm₂) *ᵥ armsPlain (numOfTwo z1 z2)) ∧
    (APFPaper5.K1.SideAndRing.held (readsCell z2) →
        armsPlain (numOfTwo z1 (knockIn cellIn z2)) =
          (onArm₁ + knockBoth * onArm₂) *ᵥ armsPlain (numOfTwo z1 z2)) := by
  obtain ⟨a, b⟩ :=
    with_the_ring_settled_a_knock_of_one_modulator_alone_turns_one_part_and_leaves_the_other z1 z2
  constructor
  · intro h
    rw [a h]
    exact (read_part_for_part_a_quarter_turn_of_one_part_of_a_number_is_the_knock_of_one_arm _).1
  · intro h
    rw [b h]
    exact (read_part_for_part_a_quarter_turn_of_one_part_of_a_number_is_the_knock_of_one_arm _).2

/-- Under the seven hypotheses of the sharper chain joined, what a knock of both modulators does is a
central square root of minus one of the algebra the counts generate. -/
theorem under_the_seven_hypotheses_what_a_knock_of_both_modulators_does_is_a_central_square_root_of_minus_one_of_what_the_counts_generate
    (S : ℝ × ℝ → ℝ) (P : Set Proc)
    (pairs_only : ∀ a b c : ℝ × ℝ,
      S (a + b + c) + S a + S b + S c = S (a + b) + S (a + c) + S (b + c))
    (not_below_nought : ∀ z, 0 ≤ S z)
    (scaling_down_scores_no_more : ∀ (t : ℝ) (z : ℝ × ℝ), 0 ≤ t → t ≤ 1 → S (t • z) ≤ S z)
    (the_unit_scores_something : S (1, 0) ≠ 0)
    (doing_nothing_is_a_process : (1 : Proc) ∈ P)
    (no_count_after_a_process_sees_the_common_knock : NoCountSeesTheCommonKnock S P)
    (the_knock_of_the_second_arm_is_a_process : onArm₁ + knockBoth * onArm₂ ∈ P) :
    (∀ z1 z2 : APFMark.Wired.St modulator, APFPaper5.K1.SideAndRing.held (readsCell z1) →
        APFPaper5.K1.SideAndRing.held (readsCell z2) →
        armsPlain (numOfTwo (knockIn cellIn z1) (knockIn cellIn z2)) =
          knockBoth *ᵥ armsPlain (numOfTwo z1 z2)) ∧
      (∀ a b : ℝ, S (a, b) = S (1, 0) * (a * a + b * b)) ∧
      knockBoth ∈ StarAlgebra.adjoin ℝ (effects P) ∧
      (∀ b ∈ StarAlgebra.adjoin ℝ (effects P), knockBoth * b = b * knockBoth) ∧
      knockBoth * knockBoth = -1 := by
  obtain ⟨hW, hk, hC, hsq⟩ :=
    the_chain_joined_where_the_knock_of_the_second_arm_is_a_process_the_counts_alone_generate_a_central_square_root_of_minus_one
      S P pairs_only not_below_nought scaling_down_scores_no_more the_unit_scores_something
      doing_nothing_is_a_process no_count_after_a_process_sees_the_common_knock
      the_knock_of_the_second_arm_is_a_process
  exact ⟨fun z1 z2 h1 h2 =>
    with_the_rings_settled_a_knock_of_both_modulators_is_the_common_knock_of_the_two_arms z1 z2 h1 h2,
    hW, hk, hC, hsq⟩

end APFSib.ModulatorsAsArms
