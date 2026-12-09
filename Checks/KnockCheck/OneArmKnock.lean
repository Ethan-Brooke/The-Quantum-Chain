/-
Sib, 2026-12-08, check file beside the tree (not a tree file). Through nought links, one occupant's knock at the
place one arm reached, between two ticks, gives outcomes whose tables are exactly the two projections on the mirror
axis, each with half the weight. The same word with no knock leaves those outcomes' off-corners nought.
Tables and hand are row 497's (the builder's pass 463), used as they stand.
-/
import Theorems.Thm_APFOne_through_the_links_turned_over_every_hand_of_three_tables_is_reversed_so_under_the_checkerboard_hands_it_turns_over_one_cell_over_and_under_the_tube_form_it_does_not

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.SibsCarryingByComplexMultiples
open APFOne.TheHandOfAPlace

namespace APFSib.OneArmKnock

/-- Nought links. -/
def L0 : Fin 3 → V3 → ZMod 4 := fun _ _ => 0

/-- One tick, the occupant's knock one step ahead, two ticks. -/
def kw : List WorldStep := [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 0, .tick 0]

/-- The same ticks with no knock. -/
def pw : List WorldStep := [.tick 0, .tick 0, .tick 0]

theorem kw_with_at_behind : runW L0 kw (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨-1, 0, 0⟩ = ⟨1, 0, 1, 1⟩ := by decide
theorem kw_against_at_behind : runW L0 kw (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨-1, 0, 0⟩ = ⟨0, -1, 1, 1⟩ := by decide
theorem kw_with_at_ahead : runW L0 kw (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨1, 0, 0⟩ = ⟨-1, 1, 0, 1⟩ := by decide
theorem kw_against_at_ahead : runW L0 kw (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨1, 0, 0⟩ = ⟨1, -1, -1, 0⟩ := by decide
theorem pw_with_at_behind : runW L0 pw (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨-1, 0, 0⟩ = ⟨1, 0, 0, 0⟩ := by decide
theorem pw_against_at_behind : runW L0 pw (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨-1, 0, 0⟩ = ⟨0, -1, 2, 0⟩ := by decide

theorem with_the_knock_one_step_behind_against_the_axis_the_table_is_twice_all_twos (i j : Fin 2) :
    table L0 kw ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ false i j = !![(2 : ℂ), 2; 2, 2] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [table, readRow, partC, toC, kw_with_at_behind, kw_against_at_behind, Complex.ext_iff] <;> norm_num

theorem with_the_knock_one_step_ahead_with_the_axis_the_table_is_twos_with_the_off_corners_reversed (i j : Fin 2) :
    table L0 kw ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ true i j = !![(2 : ℂ), -2; -2, 2] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [table, readRow, partC, toC, kw_with_at_ahead, kw_against_at_ahead, Complex.ext_iff] <;> norm_num

theorem with_no_knock_one_step_behind_against_the_axis_the_off_corner_is_nought :
    table L0 pw ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ false 0 1 = 0 := by
  simp [table, readRow, partC, toC, pw_with_at_behind, pw_against_at_behind]

/-- Against the side reading and one tick read ahead, the knocked word's two outcomes have hands two and minus two:
their tables lie on the mirror axis, one each way. -/
theorem the_knocked_word_has_hands_two_and_minus_two :
    hand (table L0 [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) (table L0 [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true)
        (table L0 kw ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ false) = 2 ∧
    hand (table L0 [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) (table L0 [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true)
        (table L0 kw ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ true) = -2 := by
  have hB : table L0 kw ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ false = !![(2 : ℂ), 2; 2, 2] := by
    funext i j; exact with_the_knock_one_step_behind_against_the_axis_the_table_is_twice_all_twos i j
  have hA : table L0 kw ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ true = !![(2 : ℂ), -2; -2, 2] := by
    funext i j; exact with_the_knock_one_step_ahead_with_the_axis_the_table_is_twos_with_the_off_corners_reversed i j
  constructor
  · rw [against_the_two_the_hand_of_a_table_is_the_real_part_of_its_off_corner L0 ⟨0, 0, 0⟩ _ (by rw [hB]; simp)
      (by rw [hB]; simp), hB]
    simp
  · rw [against_the_two_the_hand_of_a_table_is_the_real_part_of_its_off_corner L0 ⟨0, 0, 0⟩ _ (by rw [hA]; simp)
      (by rw [hA]; simp), hA]
    simp

end APFSib.OneArmKnock
