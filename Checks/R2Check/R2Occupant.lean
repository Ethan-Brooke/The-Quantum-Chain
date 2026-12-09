import R2Check.R2Derive
import Theorems.Thm_APFOne_a_context_of_two_modulators_at_every_point_turns_with_the_grid_point_by_point_alike_everywhere_and_holds_only_one_way_on_each_heading_so_a_sum_of_ways_needs_a_family
import Theorems.Thm_APFOne_phase_3_the_field_a_step_or_reading_alike_everywhere_and_one_point_at_a_time_is_one_map_at_every_point_so_the_knock_at_every_point_and_what_a_point_reads_are_forced

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFBridge
open APFOne.FieldOfMarks (MarkField readAt knockAll Settled)

namespace APFSib.HeldPlace

/-- 1. On the tree's field of marks (row 371), with every ring held, a knock of both modulators at one point,
read, is the knock at that point alone. From row 372, statement 3. -/
theorem with_every_ring_held_the_knock_of_a_points_own_modulators_read_is_the_knock_at_that_point_alone
    (m : MarkField) (hm : Settled m) (q : V3) :
    readAt (APFOne.FieldOfMarks.knockAt q m) = knockAt q (readAt m) := by
  funext p
  obtain ⟨h1, h2⟩ :=
    APFOne.FieldOfMarks.with_every_ring_settled_a_knock_at_one_point_turns_the_number_there_and_no_other m hm q
  by_cases hp : p = q
  · subst hp
    rw [h1]
    simp [knockAt, iTurn]
  · rw [h2 p hp]
    simp [knockAt, hp]

/-- 2. With every ring held, a knock of both modulators at every point, read, is the bridge's knock step. -/
theorem with_every_ring_held_the_knock_at_every_point_read_is_the_bridges_knock_step
    (m : MarkField) (hm : Settled m) :
    readAt (knockAll m) = runThrough noLinks [.knock] (readAt m) := by
  funext p
  simp only [readAt, knockAll, runThrough]
  exact APFMark.Wired.with_the_rings_settled_a_knock_of_both_modulators_is_the_turn_in_place_by_the_unit
    _ _ (hm p).1 (hm p).2

/-- 3. So, on the field of marks with every ring held: the occupant's own knock at (-1, -1, -1), read, is no run
of the world's steps, and the bridge's effects generate i times one with the table it reads and not without it. -/
theorem with_every_ring_held_the_occupants_own_knock_is_no_run_of_the_worlds_steps_and_it_brings_the_unit
    (m : MarkField) (hm : Settled m) :
    readAt (APFOne.FieldOfMarks.knockAt ⟨-1, -1, -1⟩ m) = knockAt ⟨-1, -1, -1⟩ (readAt m) ∧
    (∀ l : List OneStep, NoMake l → runThrough noLinks l ≠ knockAt ⟨-1, -1, -1⟩) ∧
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩) ∪ {heldTable}) ∧
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩)) :=
  ⟨with_every_ring_held_the_knock_of_a_points_own_modulators_read_is_the_knock_at_that_point_alone m hm _,
    (if_the_occupants_own_knock_is_at_its_place_alone_it_is_no_run_of_the_worlds_steps_and_it_brings_the_unit
      _ rfl)⟩

end APFSib.HeldPlace

#print axioms APFSib.HeldPlace.with_every_ring_held_the_occupants_own_knock_is_no_run_of_the_worlds_steps_and_it_brings_the_unit
