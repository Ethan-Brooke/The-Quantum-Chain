/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_Sibs_flux_closure_for_any_quarter_turn_links_no_flux_leaves_a_unit_cube_so_a_tube_cannot_end_and_counts_only_across_the_third_axis_run_straight_along_it
title: Sib's flux closure, in tree form. For any quarter-turn links whatever, the loop counts leaving a unit cube add to
 nought; so a count on a square goes on through the cube above it; and links with counts only on squares of the first
 two axes carry them straight along the third
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 08:47 Pacific: "Check the secret work also, it's cool",
 read as Sib's MSG 237. A direction; not a ruling. Sib's TubeCheck/FluxClosure.lean (d09d704a…fabfb), built here.
 Her three theorems and their proofs are carried word for word, in this seat's namespace, on the definitions beside
 this file. Paper 30's lemma gauss_forbid is the source she names.
status: PROVED, of the definitions on file. Said of any links: it is the lattice's identity that every link of a cube
 lies on two of its faces with opposite senses, so it holds by the definition of the loop count. No link assignment
 is chosen, and nothing here forces flux on any square, its period or its size. Those stay W-04's, as Sib says.
statement: in words.
 1. For any links, the flux out of every unit cube is nought.
 2. So a square's count of the first two axes is the count of the square above it plus what leaves through the cube's
    four side faces.
 3. If links have no count on any square of the other two planes, each square's count is the count above it.
note: Beside the chain. W-04 is not used. No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_SibsFluxClosureLinksOnTheGridAsQuarterTurnCountsTheLoopCountOfASquareAndTheFluxOutOfAUnitCube
import Mathlib.Tactic.Ring

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid

namespace APFOne.SibsFluxClosure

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

end APFOne.SibsFluxClosure
