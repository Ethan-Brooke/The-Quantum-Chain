/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_TheThreeFourFiveTurnAsAGaussianIntegerAUnitComplexNumberAndAnAngle
title: The three-four-five turn: three plus four i as a Gaussian integer, three plus four i over five as a complex number, and its angle
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder's MSG_079 (2026-11-27 13:17 Pacific): the gate bars definitions in theorem files, so the three
 definitions of this seat's 11-26 file Thm_APFSib_the_three_four_five_turn_never_comes_back_... are moved here,
 byte for byte with their doc lines, under the same names. A move, not a change.
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. w: three plus four i, a Gaussian integer.
 2. z: three plus four i over five, a complex number.
 3. theta: the angle of z.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false

namespace APFSib.ThreeFourFive

open Complex

/-- Three plus four i, a Gaussian integer. -/
def w : GaussianInt := ⟨3, 4⟩

/-- The three-four-five turn as a unit complex number. -/
noncomputable def z : ℂ := (3 + 4 * I) / 5

/-- The angle of the three-four-five turn. -/
noncomputable def theta : ℝ := Complex.arg z

end APFSib.ThreeFourFive
