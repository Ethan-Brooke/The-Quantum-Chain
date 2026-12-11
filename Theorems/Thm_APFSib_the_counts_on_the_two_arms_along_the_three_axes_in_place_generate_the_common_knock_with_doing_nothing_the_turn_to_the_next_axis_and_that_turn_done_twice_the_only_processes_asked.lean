/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_counts_on_the_two_arms_along_the_three_axes_in_place_generate_the_common_knock_with_doing_nothing_the_turn_to_the_next_axis_and_that_turn_done_twice_the_only_processes_asked
title: In place, the counts along the three axes generate the common knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: At 11:55 today this seat typed: where the knock of the second arm is a process, the counts alone
 generate the common knock. That asked a bare one-arm knock as a process. This file asks less of that kind: the
 processes are doing nothing, the turn to the next axis, and that turn done twice. The turn to the next axis is
 the builder's, of 19 November; read part for part on two arms it is the meeting and parting after a knock of
 the second arm (this seat, 11:46 today). Every statement is about the two arms and the tables named. Nothing is
 derived from the inputs. The turn is taken in place, with no hop: that it can be is SUPPLIED in the builder's
 mark world. On the grid, where a tick also moves the two parts apart, the counts do not generate the common
 knock at even links (this seat, 14:19 and 14:26 today).
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs.
statement: in words. 1. The turn to the next axis, as a process on two arms, is one table; read part for part it
 is the builder's turn. 2. The two counts on the arms after one turn differ by one table, and after two turns by
 another. 3. The common knock is minus an eighth of the product of three differences: of the two counts after
 two turns, of the two counts after one turn, and of the two counts with no turn. 4. So where doing nothing, the
 turn to the next axis and that turn done twice are processes, the counts on the arms after processes generate
 the common knock. In particular for those three processes alone.
note: What this is not. It is not a statement about the bridge or the grid. It does not say the counts along two
 of the axes are not enough; that control is not typed here. It does not derive the turn. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_librarys_number_at_a_place_is_an_instance_of_the_chain_joined_and_where_the_knock_of_one_arm_is_a_process_the_counts_alone_generate_the_central_square_root_of_minus_one

set_option autoImplicit false

namespace APFSib.ThreeAxes
open Matrix APFSib.ChainJoined APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.TwoWays APFSib.NumberAsArms

/-- 1. The turn to the next axis, as a process on two arms, is one table. -/
theorem the_turn_to_the_next_axis_as_a_process_on_two_arms_is_one_table :
    (meetAndPart * (onArm₁ + knockBoth * onArm₂)) = !![1, 0, 0, -1; 0, 1, 1, 0; 1, 0, 0, 1; 0, 1, -1, 0] := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [knockBoth, meetAndPart, onArm₁, onArm₂]

/-- 1. Read part for part, that process is the builder's turn to the next axis. -/
theorem read_part_for_part_the_turn_to_the_next_axis_is_that_process (q : Num4) :
    armsPlain (relay q) = (meetAndPart * (onArm₁ + knockBoth * onArm₂)) *ᵥ armsPlain q := by
  rw [← Matrix.mulVec_mulVec]
  exact read_part_for_part_the_turn_to_the_next_axis_is_the_meeting_and_parting_after_a_knock_of_the_second_arm q

/-- That process done twice is one table. -/
theorem that_process_done_twice_is_one_table :
    (!![1, 0, 0, -1; 0, 1, 1, 0; 1, 0, 0, 1; 0, 1, -1, 0] : Proc) * !![1, 0, 0, -1; 0, 1, 1, 0; 1, 0, 0, 1; 0, 1, -1, 0] =
      !![1, -1, 1, -1; 1, 1, 1, 1; 1, 1, -1, -1; -1, 1, 1, -1] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp

/-- 2. The two counts on the arms after one turn differ by one table. -/
theorem the_two_counts_on_the_arms_after_one_turn_differ_by_one_table :
    (star (meetAndPart * (onArm₁ + knockBoth * onArm₂)) * onArm₁ * (meetAndPart * (onArm₁ + knockBoth * onArm₂)) -
      star (meetAndPart * (onArm₁ + knockBoth * onArm₂)) * onArm₂ * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) =
      !![0, 0, 0, -2; 0, 0, 2, 0; 0, 2, 0, 0; -2, 0, 0, 0] := by
  rw [the_turn_to_the_next_axis_as_a_process_on_two_arms_is_one_table]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [onArm₁, onArm₂] <;> norm_num

/-- 2. The two counts on the arms after two turns differ by one table. -/
theorem the_two_counts_on_the_arms_after_two_turns_differ_by_one_table :
    (star ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) * onArm₁ *
        ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) -
      star ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) * onArm₂ *
        ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂)))) =
      !![0, 0, 4, 0; 0, 0, 0, 4; 4, 0, 0, 0; 0, 4, 0, 0] := by
  rw [the_turn_to_the_next_axis_as_a_process_on_two_arms_is_one_table, that_process_done_twice_is_one_table]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [onArm₁, onArm₂] <;> norm_num

/-- 3. The common knock is minus an eighth of the product of the three differences. -/
theorem the_common_knock_is_minus_an_eighth_of_the_product_of_the_differences_of_the_counts_along_the_three_axes :
    knockBoth = (-(1 / 8) : ℝ) • ((star ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) * onArm₁ *
        ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) -
      star ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) * onArm₂ *
        ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂)))) *
      (star (meetAndPart * (onArm₁ + knockBoth * onArm₂)) * onArm₁ * (meetAndPart * (onArm₁ + knockBoth * onArm₂)) -
      star (meetAndPart * (onArm₁ + knockBoth * onArm₂)) * onArm₂ * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) * (onArm₁ - onArm₂)) := by
  rw [the_two_counts_on_the_arms_after_two_turns_differ_by_one_table,
    the_two_counts_on_the_arms_after_one_turn_differ_by_one_table]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [knockBoth, onArm₁, onArm₂] <;> norm_num

/-- 4. Where doing nothing, the turn to the next axis and that turn done twice are processes, the counts on the
arms after processes generate the common knock. -/
theorem where_doing_nothing_the_turn_to_the_next_axis_and_that_turn_done_twice_are_processes_the_counts_on_the_arms_generate_the_common_knock
    (P : Set Proc) (doing_nothing_is_a_process : (1 : Proc) ∈ P)
    (the_turn_to_the_next_axis_is_a_process : (meetAndPart * (onArm₁ + knockBoth * onArm₂)) ∈ P)
    (the_turn_done_twice_is_a_process : ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) ∈ P) :
    knockBoth ∈ StarAlgebra.adjoin ℝ (effects P) := by
  have e1 : onArm₁ ∈ StarAlgebra.adjoin ℝ (effects P) :=
    StarAlgebra.subset_adjoin ℝ _ ⟨1, doing_nothing_is_a_process, onArm₁, by simp, by simp⟩
  have e2 : onArm₂ ∈ StarAlgebra.adjoin ℝ (effects P) :=
    StarAlgebra.subset_adjoin ℝ _ ⟨1, doing_nothing_is_a_process, onArm₂, by simp, by simp⟩
  have f1 : star (meetAndPart * (onArm₁ + knockBoth * onArm₂)) * onArm₁ * (meetAndPart * (onArm₁ + knockBoth * onArm₂)) ∈ StarAlgebra.adjoin ℝ (effects P) :=
    StarAlgebra.subset_adjoin ℝ _ ⟨_, the_turn_to_the_next_axis_is_a_process, onArm₁, by simp, rfl⟩
  have f2 : star (meetAndPart * (onArm₁ + knockBoth * onArm₂)) * onArm₂ * (meetAndPart * (onArm₁ + knockBoth * onArm₂)) ∈ StarAlgebra.adjoin ℝ (effects P) :=
    StarAlgebra.subset_adjoin ℝ _ ⟨_, the_turn_to_the_next_axis_is_a_process, onArm₂, by simp, rfl⟩
  have g1 : star ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) * onArm₁ * ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) ∈ StarAlgebra.adjoin ℝ (effects P) :=
    StarAlgebra.subset_adjoin ℝ _ ⟨_, the_turn_done_twice_is_a_process, onArm₁, by simp, rfl⟩
  have g2 : star ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) * onArm₂ * ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂))) ∈ StarAlgebra.adjoin ℝ (effects P) :=
    StarAlgebra.subset_adjoin ℝ _ ⟨_, the_turn_done_twice_is_a_process, onArm₂, by simp, rfl⟩
  rw [the_common_knock_is_minus_an_eighth_of_the_product_of_the_differences_of_the_counts_along_the_three_axes]
  exact SMulMemClass.smul_mem _ (mul_mem (mul_mem (sub_mem g1 g2) (sub_mem f1 f2)) (sub_mem e1 e2))

/-- 4. In particular for those three processes alone. -/
theorem with_doing_nothing_the_turn_to_the_next_axis_and_that_turn_done_twice_the_only_processes_the_counts_on_the_arms_generate_the_common_knock :
    knockBoth ∈ StarAlgebra.adjoin ℝ (effects {1, (meetAndPart * (onArm₁ + knockBoth * onArm₂)),
      ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) * (meetAndPart * (onArm₁ + knockBoth * onArm₂)))}) :=
  where_doing_nothing_the_turn_to_the_next_axis_and_that_turn_done_twice_are_processes_the_counts_on_the_arms_generate_the_common_knock
    _ (by simp) (by simp) (by simp)

end APFSib.ThreeAxes
