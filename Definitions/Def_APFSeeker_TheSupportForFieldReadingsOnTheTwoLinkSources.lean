/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_TheSupportForFieldReadingsOnTheTwoLinkSources
title: Support in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Support144.lean and its original source and build records.
statement: The eight actual oriented links occurring in the strip perimeter at height z.
-/
import Theorems.Thm_APFSeeker_the_boundary_statements_for_field_readings_on_the_two_link_sources

set_option autoImplicit false

namespace Seeker.Support144

open APFOne.Quarter APFPaper6.TurnRule3

/-- The eight actual oriented links occurring in the strip perimeter at height z. -/
def rim (z : ℤ) : Finset (Fin 3 × V3) :=
  {(0,⟨0,2,z⟩),(1,⟨1,2,z⟩),(1,⟨1,3,z⟩),(1,⟨1,4,z⟩),
   (0,⟨0,5,z⟩),(1,⟨0,4,z⟩),(1,⟨0,3,z⟩),(1,⟨0,2,z⟩)}

end Seeker.Support144
