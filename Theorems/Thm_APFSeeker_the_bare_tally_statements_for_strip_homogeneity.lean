/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_the_bare_tally_statements_for_strip_homogeneity
title: Bare tally in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, BareTally159.lean and its original source and build records.
statement: The unscaled two parts of a one-ring tally have equal parity, while the unit response of every bare edge has opposite parities.
-/
import Theorems.Thm_APFSeeker_the_unit_link_statements_for_strip_homogeneity

set_option autoImplicit false

namespace Seeker.UnitLink159

open APFOccupant.AnyRings

/-- The unscaled two parts of a one-ring tally have equal parity, while the
unit response of every bare edge has opposite parities. -/
theorem noUnscaledTally (t : WayN 1 → ℤ) (k : ZMod 4) :
    numN t 0 ≠ edgeResponse k := by
  obtain ⟨re, im⟩ := APFOccupant.J3.the_number_by_the_two_sides t
  have parity : (numN t 0).re % 2 = (numN t 0).im % 2 := by omega
  intro eq
  rw [eq] at parity
  have different : (edgeResponse k).re % 2 ≠ (edgeResponse k).im % 2 := by
    fin_cases k <;> decide
  exact different parity

end Seeker.UnitLink159
