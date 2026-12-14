/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_TheBoundaryForFieldReadingsOnTheTwoLinkSources
title: Boundary in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Boundary144.lean and its original source and build records.
statement: Oriented perimeter of the one-by-three strip, starting at its bottom left corner.
-/
import Theorems.Thm_APFSeeker_the_sides_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.Boundary144

open APFOne APFOne.Quarter APFPaper1.Continuation APFPaper6.TurnRule3

open Seeker.Incidence139 (squareFlux)

/-- Oriented perimeter of the one-by-three strip, starting at its bottom left corner. -/
def perimeter (L : LinksQ) (z : ℤ) : ZMod 4 :=
  L 0 ⟨0,2,z⟩ + L 1 ⟨1,2,z⟩ + L 1 ⟨1,3,z⟩ + L 1 ⟨1,4,z⟩
  - L 0 ⟨0,5,z⟩ - L 1 ⟨0,4,z⟩ - L 1 ⟨0,3,z⟩ - L 1 ⟨0,2,z⟩

end Seeker.Boundary144
