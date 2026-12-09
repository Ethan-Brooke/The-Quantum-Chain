/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_square_of_a_two_part_number_reads_it_up_to_its_sign_a_knock_of_the_number_reverses_the_square_and_a_corner_of_the_number_is_a_quarter_turn_of_the_square
title: The square of a two-part number reads the number up to its sign and no further. A knock of the number
 reverses the square, and a corner of the number is a quarter turn of the square
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-03 18:42 Pacific: "Proceed", to this seat's next step: to set out what
 the Supplement's clause 18 asks. A direction, NOT a ruling. The builder's Def_APFPaper6_TurnRule (gmul,
 SUPPLIED by its own header) and his reply of 18:10 (the knock (0, 1); the corner (1, 1)). Paper 5's Supplement
 v7.33, lines 1686 to 1702, read on the author's computer: the circle's one involution "exchanges the represented
 ordered poles", and the quarter-turn squares to minus the identity. The builder's record 104.
status: PROVED, of whole-number pairs under gmul. SUPPLIED: gmul. NOT shown and not claimed: that what is held is
 the square of a way's number; that the Supplement's carrier is the plane of the number or the plane of its
 square. Both are readings put to the author. No form of an input is typed or proposed.
statement: in words. The square of a number is its two-part product with itself.
 1. (the_square_of_a_two_part_number_does_not_read_its_sign) A number and its reverse have the same square.
 2. (two_whole_two_part_numbers_with_the_same_square_are_the_same_or_reverses) Two numbers with the same square
    are the same or are reverses. So the square reads the number up to its sign and no further.
 3. (a_knock_of_the_number_reverses_its_square) A knock of the number reverses its square.
 4. (a_corner_of_the_number_is_a_knock_of_its_square_doubled) A corner of the number is a knock of its square,
    doubled: a quarter turn of the square.
 5. (two_knocks_of_the_number_reverse_it_and_leave_its_square_as_it_was) Two knocks of the number reverse the
    number and leave its square as it was.
 6. (four_corners_of_the_number_reverse_it_four_times_over_and_leave_its_square_as_it_was_sixteen_times_over)
    Four corners of the number are its reverse, four times over, and leave its square as it was, sixteen times
    over.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.SquareOfANumber

open APFPaper6.TurnRule

/-- Statement 1. -/
theorem the_square_of_a_two_part_number_does_not_read_its_sign (z : ℤ × ℤ) :
    gmul (-z) (-z) = gmul z z := by
  ext <;> simp [gmul]

/-- Statement 2. -/
theorem two_whole_two_part_numbers_with_the_same_square_are_the_same_or_reverses (z w : ℤ × ℤ)
    (h : gmul z z = gmul w w) : w = z ∨ w = -z := by
  have h1 : z.1 * z.1 - z.2 * z.2 = w.1 * w.1 - w.2 * w.2 := congrArg Prod.fst h
  have h2 : z.1 * z.2 + z.2 * z.1 = w.1 * w.2 + w.2 * w.1 := congrArg Prod.snd h
  have key : ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) * ((z.1 + w.1) ^ 2 + (z.2 + w.2) ^ 2) = 0 := by
    have e : ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) * ((z.1 + w.1) ^ 2 + (z.2 + w.2) ^ 2)
        = ((z.1 * z.1 - z.2 * z.2) - (w.1 * w.1 - w.2 * w.2)) ^ 2
          + ((z.1 * z.2 + z.2 * z.1) - (w.1 * w.2 + w.2 * w.1)) ^ 2 := by ring
    rw [e, h1, h2]; ring
  rcases mul_eq_zero.mp key with k | k
  · left
    have a : z.1 - w.1 = 0 := by nlinarith [sq_nonneg (z.1 - w.1), sq_nonneg (z.2 - w.2)]
    have b : z.2 - w.2 = 0 := by nlinarith [sq_nonneg (z.1 - w.1), sq_nonneg (z.2 - w.2)]
    ext
    · show w.1 = z.1
      linarith
    · show w.2 = z.2
      linarith
  · right
    have a : z.1 + w.1 = 0 := by nlinarith [sq_nonneg (z.1 + w.1), sq_nonneg (z.2 + w.2)]
    have b : z.2 + w.2 = 0 := by nlinarith [sq_nonneg (z.1 + w.1), sq_nonneg (z.2 + w.2)]
    ext
    · show w.1 = -z.1
      linarith
    · show w.2 = -z.2
      linarith

/-- Statement 3. -/
theorem a_knock_of_the_number_reverses_its_square (z : ℤ × ℤ) :
    gmul (gmul (0, 1) z) (gmul (0, 1) z) = -gmul z z := by
  ext <;> simp [gmul]

/-- Statement 4. -/
theorem a_corner_of_the_number_is_a_knock_of_its_square_doubled (z : ℤ × ℤ) :
    gmul (gmul (1, 1) z) (gmul (1, 1) z) = gmul (0, 2) (gmul z z) := by
  ext <;> simp [gmul] <;> ring

/-- Statement 5. -/
theorem two_knocks_of_the_number_reverse_it_and_leave_its_square_as_it_was (z : ℤ × ℤ) :
    gmul (0, 1) (gmul (0, 1) z) = -z ∧
      gmul (gmul (0, 1) (gmul (0, 1) z)) (gmul (0, 1) (gmul (0, 1) z)) = gmul z z := by
  constructor
  · ext <;> simp [gmul]
  · ext <;> simp [gmul]

/-- Statement 6. -/
theorem four_corners_of_the_number_reverse_it_four_times_over_and_leave_its_square_as_it_was_sixteen_times_over
    (z : ℤ × ℤ) :
    gmul (1, 1) (gmul (1, 1) (gmul (1, 1) (gmul (1, 1) z))) = ((-4 : ℤ) * z.1, (-4 : ℤ) * z.2) ∧
      gmul (gmul (1, 1) (gmul (1, 1) (gmul (1, 1) (gmul (1, 1) z))))
          (gmul (1, 1) (gmul (1, 1) (gmul (1, 1) (gmul (1, 1) z))))
        = ((16 : ℤ) * (gmul z z).1, (16 : ℤ) * (gmul z z).2) := by
  constructor
  · ext <;> simp [gmul] <;> ring
  · ext <;> simp [gmul] <;> ring

end APFSib.SquareOfANumber
