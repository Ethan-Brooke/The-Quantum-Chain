/-
A check file, beside the tree (Sib, 8 December 2026). Not a row.
Whether the world's ticks take any axis (row 492) or the axes in turn (pass 290), the place still sees a hand
under the tube form. The three tables of row 501's hand at a place, the empty word, one tick along the first axis
and six ticks, are here the first 0, 1 and 6 ticks of ONE clock run in turn, from the clock just before the first
axis (pass 290's axesFrom 2). Under the tube form, read back at the origin with the axis, their hand is minus four.
Row 503 statement 5: at nought links no three tables of ticks have a hand, in either order.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_four_loop_tables_at_a_place_read_the_flux_beside_it_as_a_quarter_turn_so_they_see_the_unit_just_where_that_flux_is_odd_and_under_K_the_target_makes_every_count_odd
import Definitions.Def_APFOne_AWaysTicksAsAWordOfTheQuarterTurnOneWorldAndTheAxesTheyRunAlong

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying
  APFOne.SibsCarryingByComplexMultiples APFOne.TheHandOfAPlace APFOne.TicksAsWords

namespace APFSib.ClocksOwnWords

/-- The three words are the clock's own, run in turn from the clock just before the first axis. -/
theorem the_three_words_are_one_clock_run_in_turn :
    ([] : List WorldStep) = (axesFrom 2 0).map WorldStep.tick ∧
    [WorldStep.tick 0] = (axesFrom 2 1).map WorldStep.tick ∧
    [WorldStep.tick 0, .tick 1, .tick 2, .tick 0, .tick 1, .tick 2] = (axesFrom 2 6).map WorldStep.tick :=
  ⟨rfl, rfl, rfl⟩

theorem the_six_ticks_carry_one_with_the_axis_home :
    runW tubeLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1, .tick 2]
      (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩ = ⟨1, -3, 1, -1⟩ := by decide

theorem the_six_ticks_carry_one_against_the_axis_home :
    runW tubeLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1, .tick 2]
      (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩ = ⟨-1, 1, 1, -3⟩ := by decide

/-- Under the tube form the clock's own first 0, 1 and 6 ticks have hand minus four at the origin. -/
theorem under_the_tube_form_the_clocks_own_words_have_hand_minus_four :
    hand (table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true)
      (table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true)
      (table tubeLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1, .tick 2] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) = -4 := by
  rw [the_hand_at_a_place, the_off_corner, the_six_ticks_carry_one_with_the_axis_home,
    the_six_ticks_carry_one_against_the_axis_home]
  simp [partC, toC, Complex.star_def, Complex.mul_re]
  norm_num

end APFSib.ClocksOwnWords
