/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_OrientedSquareFluxAndTwoLinkFields
title: Two explicit fields on the supplied grid meet cube closure and the same turn-hand test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in Incidence139; Builder pass 608, section 3.
statement: Two explicit fields on the supplied grid meet cube closure and the same turn-hand test. Only the sparse field satisfies the exact K3 incidence.
-/
import Definitions.Def_APFOne_SibsFluxClosureLinksOnTheGridAsQuarterTurnCountsTheLoopCountOfASquareAndTheFluxOutOfAUnitCube
import Definitions.Def_APFOne_TubesInSpaceFluxThroughTheSquaresOfTheGridACornerKInSpaceClosureTheQuarterTurnAboutALineAlongTheThirdAxisAndThePlaneSection
import Theorems.Thm_APFOne_in_the_plane_K_and_H_hold_exactly_for_the_tube_array_one_loop_square_in_every_two_by_two_cell_so_A2_with_the_unit_and_every_place_alike_gives_the_tube_form
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Seeker.Incidence139

open APFPaper6.TurnRule3 (V3)
open APFPaper6.MarkGrid (ahead)
open APFOne.SibsFluxClosure (LinksQ loopCount)
open APFOne.TubesInSpace (corner3 K3 closure up)
open APFOne.TilingUnderH (K tubeArray corner the_tube_array_meets_K)

abbrev Place := ℤ × ℤ × ℤ

/-- The native oriented counts read on the three normals of the K3 predicate. -/
def squareFlux (L : LinksQ) (normal : Fin 3) (p : Place) : ZMod 4 :=
  let q : V3 := ⟨p.1, p.2.1, p.2.2⟩
  match normal with
  | 0 => loopCount L 1 2 q
  | 1 => loopCount L 2 0 q
  | 2 => loopCount L 0 1 q

/-- A field in the original link type. Every first-axis step raises the count on
    the second-axis link by one. -/
def dense : LinksQ := fun k p => if k = 1 then (p.x : ZMod 4) else 0

/-- The original tube-form link formula in the same link type. -/
def sparse : LinksQ := fun k p =>
  if k = 1 ∧ p.y % 2 = 0 then (((p.x + 1) / 2 : ℤ) : ZMod 4) else 0

end Seeker.Incidence139
