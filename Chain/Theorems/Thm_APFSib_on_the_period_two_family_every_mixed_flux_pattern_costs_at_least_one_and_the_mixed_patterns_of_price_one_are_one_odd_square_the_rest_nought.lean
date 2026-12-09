/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFSib_on_the_period_two_family_every_mixed_flux_pattern_costs_at_least_one_and_the_mixed_patterns_of_price_one_are_one_odd_square_the_rest_nought
title: Sib's least flux, in tree form. On the period-two family every mixed flux pattern costs at least one, and the
 mixed patterns of price one are exactly one odd square of the cell with the rest nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's MSG 244 (10:55 Pacific, 8 December 2026), TubeCheck/LeastFlux.lean, sha256
 6eafdab7cfc131e728fccc378df605cf530d75ca9730df103c14aa1869ffa229. Her three theorems and their proofs are carried word
 for word; her definitions are in the file beside this one. The author's word to her, 10:50, "least flux can be drived
 from a2", is relayed and not a ruling at this seat.
status: PROVED, of the definitions on file, by cases on the four counts. What the arithmetic is said of rests on
 readings: that "mixed" is the unit's condition on the period-two family (Sib's 243, by script), that A2's price for
 links is one record for each square carrying a loop (Sib's 244, section 3), and that the family is period two in one
 plane.
statement: in words.
 1. Every count modulo four is nought, one, two or three.
 2. Every mixed pattern costs at least one.
 3. A pattern is mixed and costs one exactly when one count is odd and the other three are nought.
note: Beside the chain. With the readings above, A2 picks the tube form on the period-two family, up to which square
 of the cell holds the loop and the hand. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_APeriodTwoFluxPatternOddAndMixedSquaresItsPriceOneRecordForEachSquareCarryingALoopAndOneOddSquareTheRestNought

set_option autoImplicit false

namespace APFSib.LeastFlux

theorem four : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide

/-- 1. **Nothing at price nought keeps the unit**: every mixed pattern costs at least one. -/
theorem a_mixed_pattern_costs_at_least_one (a b c d : ZMod 4) (h : mixed a b c d = true) :
    1 ≤ price a b c d := by
  rcases four a with rfl | rfl | rfl | rfl <;> rcases four b with rfl | rfl | rfl | rfl <;>
    rcases four c with rfl | rfl | rfl | rfl <;> rcases four d with rfl | rfl | rfl | rfl <;>
    revert h <;> decide

/-- 2. **The cheapest mixed patterns are one odd square, the rest nought**: the tube form, up to which square of
the cell it sits on (a translation) and the hand (count one or three). -/
theorem the_cheapest_mixed_patterns_are_one_odd_square (a b c d : ZMod 4) :
    (mixed a b c d = true ∧ price a b c d = 1) ↔ oneOddSquare a b c d := by
  rcases four a with rfl | rfl | rfl | rfl <;> rcases four b with rfl | rfl | rfl | rfl <;>
    rcases four c with rfl | rfl | rfl | rfl <;> rcases four d with rfl | rfl | rfl | rfl <;>
    simp only [oneOddSquare] <;> decide

end APFSib.LeastFlux
