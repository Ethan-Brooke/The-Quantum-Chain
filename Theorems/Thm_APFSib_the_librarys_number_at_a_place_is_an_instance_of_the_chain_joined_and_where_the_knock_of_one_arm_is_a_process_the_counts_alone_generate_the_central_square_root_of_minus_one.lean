/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_librarys_number_at_a_place_is_an_instance_of_the_chain_joined_and_where_the_knock_of_one_arm_is_a_process_the_counts_alone_generate_the_central_square_root_of_minus_one
title: Two things
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: One, a sharper form of the chain joined of this morning. That statement put the two one-arm knocks into
 the generated algebra by hand.
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs.
statement: in words. where doing nothing and the knock of the second arm are processes, the counts after
 processes generate the common knock by themselves. It is minus a product of three differences of four counts:
 at the first arm, at the second arm, at the meeting, and at the meeting after a knock of the second arm. A
 control: with doing nothing the only process, the three counts do not generate it. Two, the builder's number at
 a place, of Paper 6, as an instance. Read part for part, every operation on a way is a process on the two arms
 that goes with the common knock. Doing nothing, a making, the turn to the next axis, the common knock and each
 one-arm knock are such operations. So the weight, with the operations on a way as the processes, meets all six
 hypotheses, and the sharper form applies: the turn in place by the grid's unit is a central square root of
 minus one of the algebra that the counts after the library's operations generate. This is an instance in a
 supplied world. The weight is put in, and an operation on a way goes with the common quarter turn by how it is
 defined. It derives nothing on the far-end list.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AnOperationOnAWayOfANumberAtAPlaceAsAProcessOnTwoArmsAndTheClassOfSuchProcesses
import Theorems.Thm_APFSib_a_number_at_a_place_as_two_arms_part_for_part_the_grids_turn_is_the_common_knock_and_the_turn_to_the_next_axis_the_meeting_and_parting_and_with_the_last_part_reversed_it_is_not
import Theorems.Thm_APFSib_the_chain_joined_a_control_the_weight_with_every_process_that_goes_with_the_common_knock_meets_all_six_hypotheses_and_a_flip_of_one_part_of_one_arm_is_seen_at_the_meeting
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.NumberAsArms

open Matrix APFSib.ChainJoined APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.TwoWays

/-! ### The sharper form -/

/-- The common knock is minus a product of three differences of four counts. -/
theorem the_common_knock_is_minus_a_product_of_three_differences_of_the_four_counts :
    knockBoth = -((atMeeting - onArm₁ - onArm₂) *
      (star (onArm₁ + knockBoth * onArm₂) * atMeeting * (onArm₁ + knockBoth * onArm₂) - onArm₁ - onArm₂) *
      (onArm₁ - onArm₂)) := by
  ext i j
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.star_apply,
    Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [knockBoth, atMeeting, onArm₁, onArm₂]

/-- Where doing nothing and the knock of the second arm are processes, the counts after processes generate
the common knock by themselves. -/
theorem where_doing_nothing_and_the_knock_of_the_second_arm_are_processes_the_counts_alone_generate_the_common_knock
    (P : Set Proc) (doing_nothing_is_a_process : (1 : Proc) ∈ P)
    (the_knock_of_the_second_arm_is_a_process : onArm₁ + knockBoth * onArm₂ ∈ P) :
    knockBoth ∈ StarAlgebra.adjoin ℝ (effects P) := by
  have e1 : onArm₁ ∈ StarAlgebra.adjoin ℝ (effects P) :=
    StarAlgebra.subset_adjoin ℝ _ ⟨1, doing_nothing_is_a_process, onArm₁, by simp, by simp⟩
  have e2 : onArm₂ ∈ StarAlgebra.adjoin ℝ (effects P) :=
    StarAlgebra.subset_adjoin ℝ _ ⟨1, doing_nothing_is_a_process, onArm₂, by simp, by simp⟩
  have eM : atMeeting ∈ StarAlgebra.adjoin ℝ (effects P) :=
    StarAlgebra.subset_adjoin ℝ _ ⟨1, doing_nothing_is_a_process, atMeeting, by simp, by simp⟩
  have eF : star (onArm₁ + knockBoth * onArm₂) * atMeeting * (onArm₁ + knockBoth * onArm₂) ∈
      StarAlgebra.adjoin ℝ (effects P) :=
    StarAlgebra.subset_adjoin ℝ _
      ⟨_, the_knock_of_the_second_arm_is_a_process, atMeeting, by simp, rfl⟩
  rw [the_common_knock_is_minus_a_product_of_three_differences_of_the_four_counts]
  exact neg_mem (mul_mem (mul_mem (sub_mem (sub_mem eM e1) e2) (sub_mem (sub_mem eF e1) e2))
    (sub_mem e1 e2))

/-- The chain joined, sharper: where the knock of the second arm is a process, the count is the weight and
the common knock is a central square root of minus one of the algebra the counts alone generate. -/
theorem the_chain_joined_where_the_knock_of_the_second_arm_is_a_process_the_counts_alone_generate_a_central_square_root_of_minus_one
    (S : ℝ × ℝ → ℝ) (P : Set Proc)
    (pairs_only : ∀ a b c : ℝ × ℝ,
      S (a + b + c) + S a + S b + S c = S (a + b) + S (a + c) + S (b + c))
    (not_below_nought : ∀ z, 0 ≤ S z)
    (scaling_down_scores_no_more : ∀ (t : ℝ) (z : ℝ × ℝ), 0 ≤ t → t ≤ 1 → S (t • z) ≤ S z)
    (the_unit_scores_something : S (1, 0) ≠ 0)
    (doing_nothing_is_a_process : (1 : Proc) ∈ P)
    (no_count_after_a_process_sees_the_common_knock : NoCountSeesTheCommonKnock S P)
    (the_knock_of_the_second_arm_is_a_process : onArm₁ + knockBoth * onArm₂ ∈ P) :
    (∀ a b : ℝ, S (a, b) = S (1, 0) * (a * a + b * b)) ∧
      knockBoth ∈ StarAlgebra.adjoin ℝ (effects P) ∧
      (∀ b ∈ StarAlgebra.adjoin ℝ (effects P), knockBoth * b = b * knockBoth) ∧
      knockBoth * knockBoth = -1 := by
  obtain ⟨hW, -, hC, hsq⟩ :=
    the_chain_joined_on_two_arms_the_count_is_the_weight_and_the_common_knock_is_a_central_square_root_of_minus_one
      S P pairs_only not_below_nought scaling_down_scores_no_more the_unit_scores_something
      doing_nothing_is_a_process no_count_after_a_process_sees_the_common_knock
  exact ⟨hW,
    where_doing_nothing_and_the_knock_of_the_second_arm_are_processes_the_counts_alone_generate_the_common_knock
      P doing_nothing_is_a_process the_knock_of_the_second_arm_is_a_process,
    fun b hb => hC b (StarAlgebra.adjoin_mono Set.subset_union_left hb), hsq⟩

/-- A control. With doing nothing the only process, the three counts do not generate the common knock:
each goes with the reversal of the second part on both arms, and the common knock does not. -/
theorem with_doing_nothing_the_only_process_the_three_counts_do_not_generate_the_common_knock :
    knockBoth ∉ StarAlgebra.adjoin ℝ (effects ({1} : Set Proc)) := by
  have hC : star (!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] : Proc) =
      !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hall : ∀ x ∈ StarAlgebra.adjoin ℝ (effects ({1} : Set Proc)),
      (!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] : Proc) * x =
        x * !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] := by
    intro x hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem x h =>
      obtain ⟨p, hp, g, hg, rfl⟩ := h
      rw [Set.mem_singleton_iff] at hp
      subst hp
      rw [star_one, one_mul, mul_one]
      rcases hg with rfl | rfl | rfl <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [onArm₁, onArm₂, atMeeting, Matrix.mul_apply, Fin.sum_univ_four]
    | algebraMap r => exact (Algebra.commutes r _).symm
    | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
    | mul x y _ _ hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
    | star x _ hx =>
      have h := congrArg star hx
      rw [star_mul, star_mul, hC] at h
      exact h.symm
  intro hk
  have h := congrFun (congrFun (hall knockBoth hk) 0) 1
  simp [knockBoth, Matrix.mul_apply, Fin.sum_univ_four] at h
  norm_num at h

/-! ### The library's number at a place as an instance -/

/-- Read part for part, an operation on a way is its process on the two arms. -/
theorem read_part_for_part_an_operation_on_a_way_is_its_process_on_the_two_arms (A B q : Num4) :
    armsPlain (opOn A B q) = operationAsProcess A B *ᵥ armsPlain q := by
  funext i
  fin_cases i <;>
    simp [armsPlain, opOn, nadd, cmul, operationAsProcess, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] <;> ring

/-- Every operation on a way goes with the common knock. -/
theorem every_operation_on_a_way_goes_with_the_common_knock (A B : Num4) :
    operationAsProcess A B * knockBoth = knockBoth * operationAsProcess A B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [operationAsProcess, knockBoth, Matrix.mul_apply, Fin.sum_univ_four]

/-- Doing nothing, a making, the turn to the next axis, the common knock and each one-arm knock are
operations on a way. -/
theorem doing_nothing_a_making_the_turn_to_the_next_axis_the_common_knock_and_each_one_arm_knock_are_operations_on_a_way :
    (1 : Proc) ∈ operationsOnAWay ∧ onArm₁ ∈ operationsOnAWay ∧ onArm₂ ∈ operationsOnAWay ∧
    meetAndPart * (onArm₁ + knockBoth * onArm₂) ∈ operationsOnAWay ∧ knockBoth ∈ operationsOnAWay ∧
    knockBoth * onArm₁ + onArm₂ ∈ operationsOnAWay ∧ onArm₁ + knockBoth * onArm₂ ∈ operationsOnAWay := by
  refine ⟨⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_⟩, ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ?_⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_⟩, ⟨⟨1, 0, 1, 0⟩, ⟨0, 1, 0, -1⟩, ?_⟩,
    ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 1⟩, ?_⟩, ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_⟩,
    ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [operationAsProcess]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [operationAsProcess, onArm₁]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [operationAsProcess, onArm₂]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [operationAsProcess, knockBoth, onArm₁, onArm₂, meetAndPart]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [operationAsProcess, knockBoth]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [operationAsProcess, knockBoth, onArm₁, onArm₂]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [operationAsProcess, knockBoth, onArm₁, onArm₂]

/-- The weight, with the operations on a way as the processes, meets all six hypotheses of the chain
joined. -/
theorem the_weight_with_the_operations_on_a_way_meets_all_six_hypotheses_of_the_chain_joined :
    (∀ a b c : ℝ × ℝ,
      (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (a + b + c) + (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) a +
          (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) b + (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) c =
        (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (a + b) + (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (a + c) +
          (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (b + c)) ∧
    (∀ z : ℝ × ℝ, 0 ≤ (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) z) ∧
    (∀ (t : ℝ) (z : ℝ × ℝ), 0 ≤ t → t ≤ 1 →
      (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (t • z) ≤ (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) z) ∧
    (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (1, 0) ≠ 0 ∧
    (1 : Proc) ∈ operationsOnAWay ∧
    NoCountSeesTheCommonKnock (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) operationsOnAWay := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ :=
    APFSib.ChainJoinedControl.the_weight_with_every_process_that_goes_with_the_common_knock_meets_all_six_hypotheses
  refine ⟨h1, h2, h3, h4,
    doing_nothing_a_making_the_turn_to_the_next_axis_the_common_knock_and_each_one_arm_knock_are_operations_on_a_way.1,
    ?_⟩
  rintro p ⟨A, B, rfl⟩ w
  exact h6 _ (every_operation_on_a_way_goes_with_the_common_knock A B) w

/-- The library's number at a place is an instance. The turn in place by the grid's unit is, read part for
part, the common knock, and that is a central square root of minus one of the algebra that the counts
after the operations on a way generate. -/
theorem the_librarys_number_at_a_place_is_an_instance_the_turn_in_place_by_the_grids_unit_is_a_central_square_root_of_minus_one_of_what_the_counts_generate :
    (∀ q : Num4, armsPlain (turnInPlace ⟨0, 1, 0, 0⟩ q) = knockBoth *ᵥ armsPlain q) ∧
    knockBoth ∈ StarAlgebra.adjoin ℝ (effects operationsOnAWay) ∧
    (∀ b ∈ StarAlgebra.adjoin ℝ (effects operationsOnAWay), knockBoth * b = b * knockBoth) ∧
    knockBoth * knockBoth = -1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    the_weight_with_the_operations_on_a_way_meets_all_six_hypotheses_of_the_chain_joined
  obtain ⟨-, hk, hC, hsq⟩ :=
    the_chain_joined_where_the_knock_of_the_second_arm_is_a_process_the_counts_alone_generate_a_central_square_root_of_minus_one
      (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) operationsOnAWay h1 h2 h3 h4 h5 h6
      doing_nothing_a_making_the_turn_to_the_next_axis_the_common_knock_and_each_one_arm_knock_are_operations_on_a_way.2.2.2.2.2.2
  exact ⟨fun q =>
    (read_part_for_part_the_common_quarter_turn_and_the_turn_in_place_by_the_grids_unit_are_the_common_knock
      q).2, hk, hC, hsq⟩

end APFSib.NumberAsArms
