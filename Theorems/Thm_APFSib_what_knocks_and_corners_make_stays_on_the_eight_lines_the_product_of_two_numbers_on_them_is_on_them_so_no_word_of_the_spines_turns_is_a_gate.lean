/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_what_knocks_and_corners_make_stays_on_the_eight_lines_the_product_of_two_numbers_on_them_is_on_them_so_no_word_of_the_spines_turns_is_a_gate
title: What knocks and corners make stays on the eight lines. The product of two numbers on the eight lines is on
 them, so no word of the spine's turns is a gate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-03 20:50 Pacific: "Proceed", to this seat's next step of 20:44: chain
 index version 3 with the stopping line, then the join from the eighth turn to the Supplement's K3 steps short
 of the circle. A direction, NOT a ruling. The builder's record 105 (the author, 20:35: the spine stops at the
 eighth turn; the circle is a named import). This seat's file of 20:39 on the eight lines, imported. The
 builder's Def_APFPaper6_TurnRule (gmul, SUPPLIED by its own header) and his note of pass 351, section 3, which
 cites his file of 2026-11-28 for ticks alone; that file was not read for this one.
status: PROVED, of whole-number pairs under gmul. SUPPLIED: gmul; that a step's number is such a pair. NOT shown:
 that a number off the eight lines never comes back; typed for 2 + i only (this seat, 2026-11-27). No form of
 an input is typed or proposed.
statement: in words. A number is on the eight lines when one part is nought or the two parts are equal or
 opposite: when the product of its parts and the difference of their squares is nought.
 1. (the_product_of_two_numbers_has_its_lines_product_from_those_of_the_two) For any two numbers, that product
    for their two-part product is a sum of two terms, each with the like product of one of the two as a factor.
 2. (the_two_part_product_of_two_numbers_on_the_eight_lines_is_on_the_eight_lines) So the two-part product of
    two numbers on the eight lines is on the eight lines.
 3. (doing_nothing_the_knock_the_reverse_and_both_corners_are_on_the_eight_lines) Doing nothing, the knock, the
    knock back, the reverse, the left corner and both forms of the right corner are on the eight lines.
 4. (every_word_of_numbers_on_the_eight_lines_is_on_the_eight_lines) Every word of numbers on the eight lines,
    of any length, is on the eight lines.
 5. (no_word_of_numbers_on_the_eight_lines_is_two_and_one) So no such word is the pair (2, 1).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_number_is_off_the_eight_lines_exactly_when_the_mirror_takes_it_to_no_knock_of_itself_and_on_two_arms_the_knock_of_the_side_is_the_common_knock_after_two_knocks_of_one_arm

set_option autoImplicit false

namespace APFSib.SpineTurnsStayOnTheLines

open APFPaper6.TurnRule

/-- Statement 1. -/
theorem the_product_of_two_numbers_has_its_lines_product_from_those_of_the_two (z w : ℤ × ℤ) :
    (gmul z w).1 * (gmul z w).2 * ((gmul z w).1 * (gmul z w).1 - (gmul z w).2 * (gmul z w).2)
      = (z.1 * z.1 * z.1 * z.1 - 6 * (z.1 * z.1 * z.2 * z.2) + z.2 * z.2 * z.2 * z.2)
          * (w.1 * w.2 * (w.1 * w.1 - w.2 * w.2))
        + (z.1 * z.2 * (z.1 * z.1 - z.2 * z.2))
          * (w.1 * w.1 * w.1 * w.1 - 6 * (w.1 * w.1 * w.2 * w.2) + w.2 * w.2 * w.2 * w.2) := by
  simp only [gmul]
  ring

/-- Statement 2. -/
theorem the_two_part_product_of_two_numbers_on_the_eight_lines_is_on_the_eight_lines (z w : ℤ × ℤ)
    (hz : z.1 * z.2 * (z.1 * z.1 - z.2 * z.2) = 0) (hw : w.1 * w.2 * (w.1 * w.1 - w.2 * w.2) = 0) :
    (gmul z w).1 * (gmul z w).2 * ((gmul z w).1 * (gmul z w).1 - (gmul z w).2 * (gmul z w).2) = 0 := by
  rw [the_product_of_two_numbers_has_its_lines_product_from_those_of_the_two, hz, hw]
  ring

/-- Statement 3. -/
theorem doing_nothing_the_knock_the_reverse_and_both_corners_are_on_the_eight_lines :
    ∀ z ∈ ([(1, 0), (0, 1), (0, -1), (-1, 0), (1, 1), (1, -1), (-1, 1)] : List (ℤ × ℤ)),
      z.1 * z.2 * (z.1 * z.1 - z.2 * z.2) = 0 := by
  decide

/-- Statement 4. -/
theorem every_word_of_numbers_on_the_eight_lines_is_on_the_eight_lines (l : List (ℤ × ℤ))
    (h : ∀ z ∈ l, z.1 * z.2 * (z.1 * z.1 - z.2 * z.2) = 0) :
    (l.foldr gmul (1, 0)).1 * (l.foldr gmul (1, 0)).2
        * ((l.foldr gmul (1, 0)).1 * (l.foldr gmul (1, 0)).1
          - (l.foldr gmul (1, 0)).2 * (l.foldr gmul (1, 0)).2) = 0 := by
  induction l with
  | nil => simp
  | cons z t ih =>
    have ht : ∀ w ∈ t, w.1 * w.2 * (w.1 * w.1 - w.2 * w.2) = 0 :=
      fun w hw => h w (List.mem_cons.mpr (Or.inr hw))
    rw [List.foldr_cons]
    exact the_two_part_product_of_two_numbers_on_the_eight_lines_is_on_the_eight_lines z _
      (h z (List.mem_cons.mpr (Or.inl rfl))) (ih ht)

/-- Statement 5. -/
theorem no_word_of_numbers_on_the_eight_lines_is_two_and_one (l : List (ℤ × ℤ))
    (h : ∀ z ∈ l, z.1 * z.2 * (z.1 * z.1 - z.2 * z.2) = 0) : l.foldr gmul (1, 0) ≠ (2, 1) := by
  intro he
  have hl := every_word_of_numbers_on_the_eight_lines_is_on_the_eight_lines l h
  rw [he] at hl
  norm_num at hl

end APFSib.SpineTurnsStayOnTheLines
