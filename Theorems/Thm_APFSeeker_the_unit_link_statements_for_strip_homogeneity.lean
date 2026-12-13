/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_the_unit_link_statements_for_strip_homogeneity
title: Unit link in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, UnitLink159.lean and its original source and build records.
statement: The proposed equality at a single edge already conflicts with the actual row-933 J3 clause at that link. R191 supplies the value of the crossing at the unit.
-/
import Definitions.Def_APFSeeker_TheUnitLinkForStripHomogeneity

set_option autoImplicit false

namespace Seeker.UnitLink159

open APFOccupant.AnyRings APFOriented

/-- For every available phase the fourth powers of the response and its conjugate agree. -/
theorem returnsAtFour (k : ZMod 4) :
    (edgeResponse k) ^ 4 = star (edgeResponse k) ^ 4 := by
  fin_cases k <;> decide

/-- The proposed equality at a single edge already conflicts with the actual row-933 J3
clause at that link. R191 supplies the value of the crossing at the unit. -/
theorem noBareWitness {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (l : L) (k : ZMod 4) (bare : cross l 1 = edgeResponse k) :
    ¬ (omult oppN (carried l) (0, false, false) ≠ 0 ∧
      omult oppN (carried l) (0, false, true) ≠ 0 ∧
      omult oppN (carried l) (0, false, false) ≠ omult oppN (carried l) (0, false, true) ∧
      omult oppN (carried l) (0, false, false) ≠ -omult oppN (carried l) (0, false, true)) := by
  intro surviving
  have read : numN (carried l) 0 = edgeResponse k := by
    simpa only [hact, mul_one] using bare
  apply (APFOccupant.J3.J3_exactly_when_the_number_never_comes_back _).1 surviving 4 (by decide)
  rw [read]
  exact returnsAtFour k

end Seeker.UnitLink159
