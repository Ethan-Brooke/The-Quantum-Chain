import TubeCheck.FluxClosure
import Theorems.Thm_APFOne_the_tube_form_has_a_loop_count_of_one_on_every_even_square_every_place_reads_as_one_of_four_classes_and_from_every_place_six_ticks_see_the_mirror

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid

namespace APFSib.TubeFormIsStraightTubes

/-- The tube form is an array of straight tubes along the third axis: no count on the other two planes, and each
square's count is the count above it, so a quarter turn threads every even square at every height. -/
theorem the_tube_form_is_straight_tubes_along_the_third_axis (q : V3) :
    APFOne.Quarter.loopCount APFOne.TubeForm.tubeFormLinks 1 2 q = 0 ∧
    APFOne.Quarter.loopCount APFOne.TubeForm.tubeFormLinks 2 0 q = 0 ∧
    APFOne.Quarter.loopCount APFOne.TubeForm.tubeFormLinks 0 1 (ahead 2 q) =
      APFOne.Quarter.loopCount APFOne.TubeForm.tubeFormLinks 0 1 q := by
  have h12 : ∀ r, APFOne.Quarter.loopCount APFOne.TubeForm.tubeFormLinks 1 2 r = 0 := fun r => by
    rw [APFOne.TubeForm.tube_form_loop_count]; simp
  have h20 : ∀ r, APFOne.Quarter.loopCount APFOne.TubeForm.tubeFormLinks 2 0 r = 0 := fun r => by
    rw [APFOne.TubeForm.tube_form_loop_count]; simp
  exact ⟨h12 q, h20 q, APFSib.FluxClosure.counts_only_across_the_third_axis_run_straight_along_it _ h12 h20 q⟩

end APFSib.TubeFormIsStraightTubes
