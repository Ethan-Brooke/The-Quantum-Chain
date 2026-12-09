/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_with_the_third_side_the_product_of_the_first_two_nothing_is_square_to_all_three
title: Where the third axis's side is the product of the first two, nothing but nothing is square to all three, so a way's number has no room for the side of a fourth direction
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's ruling of 2026-11-21 08:14 HST: "Yes, and Honestly that sounds like standard 3d geometry
 if you think about it…?", to this seat's question "At a corner, is the quarter turn of what the way holds
 about the third axis, the one square to both headings?" (this seat's record,
 RULING_at_a_corner_the_quarter_turn_of_what_a_way_holds_is_about_the_third_axis_2026-11-21).
 Thm_APFPaper6_a_corner_that_is_a_quarter_turn_about_the_third_axis_makes_the_three_sides_square (pass 156).
consumes_inputs: none.
standing: PROVED ON THE HYPOTHESES NAMED. Nothing here is derived from the declared inputs. A statement
 about members a, b, d of any ring in which what gives nothing when doubled is nothing. a and b stand for
 the turns that go with two axes; by the theorem of pass 156, under the ruling, the third axis's turn is
 a times b.
statement: (with_the_third_side_the_product_of_the_first_two_nothing_is_square_to_all_three) Let a and b
 have square minus one and be square to each other. If d is square to a, to b, and to a times b, then d
 is nothing.
reading: by hand, this seat's. The side of a fourth direction would have to be square to the first three,
 by the same ruling at its corners. The ruling as worded speaks of the one axis square to both headings,
 which is there with three directions and not with four.
not_claimed: that space has three directions (nothing here derives it from the declared inputs); that a
 way's number is a member of such a ring; that a fourth direction's side must be square to the others
 (by hand); anything about more parts at a place.
-/
import Theorems.Thm_APFPaper6_a_corner_that_is_a_quarter_turn_about_the_third_axis_makes_the_three_sides_square
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.TypeStar

namespace APFPaper6.CornerSquare

variable {R : Type*} [Ring R]

theorem with_the_third_side_the_product_of_the_first_two_nothing_is_square_to_all_three
    (a b d : R) (ha : a * a = -1) (hb : b * b = -1) (hab : a * b = -(b * a))
    (halve : ∀ x : R, x + x = 0 → x = 0)
    (hda : d * a = -(a * d)) (hdb : d * b = -(b * d))
    (hdc : d * (a * b) = -((a * b) * d)) :
    d = 0 := by
  have h1 : d * (a * b) = (a * b) * d := by
    calc d * (a * b) = (d * a) * b := by rw [mul_assoc]
      _ = -(a * d) * b := by rw [hda]
      _ = -(a * (d * b)) := by rw [neg_mul, mul_assoc]
      _ = -(a * -(b * d)) := by rw [hdb]
      _ = (a * b) * d := by rw [mul_neg, neg_neg, mul_assoc]
  have e : (a * b) * d = -((a * b) * d) := h1.symm.trans hdc
  have h3 : (a * b) * d = 0 := halve _ (eq_neg_iff_add_eq_zero.mp e)
  have hsq : (a * b) * (a * b) = -1 :=
    (between_square_sides_the_corner_is_a_quarter_turn_about_their_product a b ha hb hab).1
  have h4 : (a * b) * ((a * b) * d) = -d := by rw [← mul_assoc, hsq, neg_mul, one_mul]
  rw [h3, mul_zero] at h4
  exact neg_eq_zero.mp h4.symm

end APFPaper6.CornerSquare
