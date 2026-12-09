/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_on_two_arms_the_knock_of_the_side_goes_with_the_common_knock_and_seen_along_the_next_axis_it_is_the_common_knock_on_one_arm_and_its_reverse_on_the_other
title: On two arms, the knock of the side goes with the common knock. Seen along the next axis it is the common
 knock on one arm and its reverse on the other, and the mirror exchanges the two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-03 19:49 Pacific: "proceed", to this seat's next step of 19:32: to set
 the two uses of "two-part number" side by side and look for the join that carries the side's knock to the
 common knock. A direction, NOT a ruling. This seat's definitions of today for two arms (knockBoth, onArm₁,
 onArm₂, meetAndPart) and its file on the three axes in place, imported. The builder's reply of 19:44, section
 5, item 3, and his Thm_APFPaper6_a_place_is_a_two_component_carrier, read in its header only.
status: PROVED, of the tables named. SUPPLIED and not derived: the two arms and their tables; that the two arms
 are read as the two sides of one comparison, each holding a two-part number; that turning the side over is the
 table of statement 1. No form of an input is typed or proposed.
statement: in words. Two arms each hold a two-part number. The knock of the side takes what the second arm
 holds to the first, reversed, and what the first holds to the second. The common knock is the quarter turn of
 both arms' numbers. The turn to the next axis is the meeting and parting after a knock of the second arm.
 1. (the_knock_of_the_side_done_twice_is_the_reverse_and_it_keeps_the_weight) Done twice it is the reverse,
    and it keeps the weight.
 2. (the_knock_of_the_side_goes_with_the_common_knock) It goes with the common knock.
 3. (the_knock_of_the_side_exchanges_the_counts_at_the_two_arms_and_the_common_knock_leaves_each) It exchanges
    the counts at the two arms; the common knock leaves each count as it was.
 4. (seen_along_the_next_axis_the_knock_of_the_side_is_the_common_knock_on_the_first_arm_and_its_reverse_on_the_second)
    After a turn to the next axis, it is the common knock on the first arm and the reverse of the common knock
    on the second.
 5. (control_the_knock_of_the_side_is_not_the_common_knock_nor_its_reverse_and_does_not_go_with_the_count_at_an_arm)
    Control. It is not the common knock and not its reverse, and it does not go with the count at an arm.
 6. (the_mirror_turns_the_common_knock_round_goes_with_the_knock_of_the_side_and_exchanges_the_arms_after_the_turn)
    The mirror, which reverses the second part of each arm's number, turns the common knock round, goes with
    the knock of the side, and after a turn to the next axis exchanges the two arms.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_counts_on_the_two_arms_along_the_three_axes_in_place_generate_the_common_knock_with_doing_nothing_the_turn_to_the_next_axis_and_that_turn_done_twice_the_only_processes_asked

set_option autoImplicit false

namespace APFSib.SideKnockOnTwoArms

open Matrix APFSib.ChainJoined APFSib.ThreeAxes

/-- Statement 1. -/
theorem the_knock_of_the_side_done_twice_is_the_reverse_and_it_keeps_the_weight :
    (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc)
        * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] = -1 ∧
      (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc)ᵀ
        * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]

/-- Statement 2. -/
theorem the_knock_of_the_side_goes_with_the_common_knock :
    (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc) * knockBoth
      = knockBoth * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, knockBoth]

/-- Statement 3. -/
theorem the_knock_of_the_side_exchanges_the_counts_at_the_two_arms_and_the_common_knock_leaves_each :
    (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc)ᵀ * onArm₁
        * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] = onArm₂ ∧
      (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc)ᵀ * onArm₂
        * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] = onArm₁ ∧
      knockBothᵀ * onArm₁ * knockBoth = onArm₁ ∧ knockBothᵀ * onArm₂ * knockBoth = onArm₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, knockBoth, onArm₁, onArm₂]

/-- Statement 4. -/
theorem seen_along_the_next_axis_the_knock_of_the_side_is_the_common_knock_on_the_first_arm_and_its_reverse_on_the_second :
    (meetAndPart * (onArm₁ + knockBoth * onArm₂))
        * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]
      = (knockBoth * onArm₁ - knockBoth * onArm₂) * (meetAndPart * (onArm₁ + knockBoth * onArm₂)) := by
  rw [the_turn_to_the_next_axis_as_a_process_on_two_arms_is_one_table]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, knockBoth, onArm₁, onArm₂]

/-- Statement 5, a control. -/
theorem control_the_knock_of_the_side_is_not_the_common_knock_nor_its_reverse_and_does_not_go_with_the_count_at_an_arm :
    (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc) ≠ knockBoth ∧
      (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc) ≠ -knockBoth ∧
      (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc) * onArm₁
        ≠ onArm₁ * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' := congrFun (congrFun h 2) 0
    simp [knockBoth] at h'
  · intro h
    have h' := congrFun (congrFun h 2) 0
    simp [knockBoth] at h'
  · intro h
    have h' := congrFun (congrFun h 2) 0
    simp [Matrix.mul_apply, Fin.sum_univ_four, onArm₁] at h'

/-- Statement 6. -/
theorem the_mirror_turns_the_common_knock_round_goes_with_the_knock_of_the_side_and_exchanges_the_arms_after_the_turn :
    (!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] : Proc) * knockBoth
        = -(knockBoth * !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]) ∧
      (!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] : Proc)
          * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]
        = !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]
          * !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] ∧
      (meetAndPart * (onArm₁ + knockBoth * onArm₂)) * !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
        = !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
          * !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
          * (meetAndPart * (onArm₁ + knockBoth * onArm₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, knockBoth]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · rw [the_turn_to_the_next_axis_as_a_process_on_two_arms_is_one_table]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

end APFSib.SideKnockOnTwoArms
