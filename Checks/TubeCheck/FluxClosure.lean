import Definitions.Def_APFOne_TheLoopCountOfAWaysLinksAroundASquareOfPlaces

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid
open APFOne.Quarter (LinksQ loopCount)

namespace APFSib.FluxClosure

/-- The flux out of the unit cube at `q`: each face's loop count on its far side less on its near side. -/
def fluxOut (L : LinksQ) (q : V3) : ZMod 4 :=
  (loopCount L 0 1 (ahead 2 q) - loopCount L 0 1 q) +
  (loopCount L 1 2 (ahead 0 q) - loopCount L 1 2 q) +
  (loopCount L 2 0 (ahead 1 q) - loopCount L 2 0 q)

/-- 1. **No flux ends.** For any links whatever, the loop counts leaving a unit cube add to nought: the lattice's
Gauss law for flux (Paper 30, Lemma `gauss_forbid`, said of quarter-turn links). -/
theorem for_any_links_no_flux_leaves_a_unit_cube (L : LinksQ) (q : V3) : fluxOut L q = 0 := by
  obtain ⟨x, y, z⟩ := q
  simp only [fluxOut, loopCount, ahead]
  ring_nf

/-- 2. **So a tube cannot end.** If a square of the first two axes carries a count, the cube above it carries the
same count out through its other five faces. -/
theorem a_count_on_a_square_goes_on_through_the_cube_above_it (L : LinksQ) (q : V3) :
    loopCount L 0 1 q = loopCount L 0 1 (ahead 2 q) +
      (loopCount L 1 2 (ahead 0 q) - loopCount L 1 2 q) + (loopCount L 2 0 (ahead 1 q) - loopCount L 2 0 q) := by
  obtain ⟨x, y, z⟩ := q
  simp only [loopCount, ahead]
  ring_nf

/-- 3. **Counts only on squares of the first two axes run straight along the third.** If links have no count on
any square of the other two planes, each square's count is the count of the square above it. -/
theorem counts_only_across_the_third_axis_run_straight_along_it (L : LinksQ)
    (h12 : ∀ q, loopCount L 1 2 q = 0) (h20 : ∀ q, loopCount L 2 0 q = 0) (q : V3) :
    loopCount L 0 1 (ahead 2 q) = loopCount L 0 1 q := by
  have h := a_count_on_a_square_goes_on_through_the_cube_above_it L q
  rw [h12, h12, h20, h20] at h
  rw [h]
  ring

end APFSib.FluxClosure
