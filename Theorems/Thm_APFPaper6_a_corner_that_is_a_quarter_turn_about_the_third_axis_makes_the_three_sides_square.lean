/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_a_corner_that_is_a_quarter_turn_about_the_third_axis_makes_the_three_sides_square
title: One corner of a way that is a quarter turn about the third axis makes the sides of all three axes square to one another; a quarter turn about any axis makes only the two sides it joins square
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 07:55 HST: "Let’s answer that question by building out the lean proofs.", to this
 seat's question "With three directions, is a corner between any two of the axes a quarter turn of what
 the way holds?". His ruling of 2026-11-19 07:30 HST (a corner of a way is a quarter turn of what it
 holds; this seat's record) and this seat's reading of it for three directions in pass 61 (a quarter turn
 about the axis square to both headings; NOT RULED). This seat's notes of passes 154 and 155 (the
 published automata read on the page; arXiv 1306.1934v2).
consumes_inputs: none.
standing: PROVED ON THE HYPOTHESES NAMED. Nothing here is derived from the declared inputs. A statement
 about three members a, b, c of any ring. They stand for the turns of a way's number that go with the
 three axes: a record along an axis, on a wave whose wave number has cosine p and sine q, is p less q
 times that axis's member. "Square" is said of two of them when their two products are opposite.
 The hypothesis `halve` says that what gives nothing when doubled is nothing.
statement:
 (a_corner_that_is_a_quarter_turn_about_the_third_axis_makes_the_three_sides_square) Let a and c have
 square minus one. If one plus c carries a to b and b to minus a (the corner from the first axis to the
 second is a quarter turn about the third), then c and a are square, b is c times a, c is a times b,
 a and b are square, and b and c are square.
 (between_square_sides_the_corner_is_a_quarter_turn_about_their_product) Conversely, if a and b have square
 minus one and are square, then a times b has square minus one, one plus a times b carries a to b and b
 to minus a, and taken twice it is twice a times b.
 (a_quarter_turn_between_two_sides_needs_them_square) If any member that can be undone carries a to b and
 b to minus a, and goes past the sum of the two products of a and b, then a and b are square. Nothing is
 said of a third.
 (the_rate_between_two_axes_is_the_rate_along_them_exactly_when_their_sides_are_square) For a and b of
 square minus one: a plus b has square minus two exactly when a and b are square.
 (with_the_three_sides_square_a_wave_along_the_body_slant_goes_at_the_same_rate) With all three pairs
 square, a plus b plus c has square minus three.
 (at_a_corner_between_square_sides_what_the_way_holds_is_carried_by_the_quarter_turn) With f for i on the
 far side (square minus one, going past a and b): the piece of a way that goes forward along the first
 axis and then forward along the second is the quarter turn, one plus a times b, on the piece that goes
 forward along the first. Stated without the two halves: (1 - f b)(1 - f a) = (1 + a b)(1 - f a).
 (a_record_can_be_undone_whatever_its_side) For p and q that go past a and each other: p less q a, times
 p plus q a, is p squared plus q squared. No squareness is used.
reading: by hand, this seat's. The square of a plus b standing for the squared rate of a long wave half
 way between two axes is by hand (first order in the wave number); the typed statement is the algebra.
not_claimed: that a corner of a way is a quarter turn about the third axis (pass 61's reading of the
 ruling; not ruled); that a way's number is such a member of a ring; that the rule on file is forced;
 anything about the published theorem beyond what the notes of passes 154 and 155 say; the speed of
 light; spin.
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.TypeStar

namespace APFPaper6.CornerSquare

variable {R : Type*} [Ring R]

theorem a_corner_that_is_a_quarter_turn_about_the_third_axis_makes_the_three_sides_square
    (a b c : R) (ha : a * a = -1) (hc : c * c = -1)
    (halve : ∀ x : R, x + x = 0 → x = 0)
    (h1 : (1 + c) * a = b * (1 + c)) (h2 : (1 + c) * b = -(a * (1 + c))) :
    c * a = -(a * c) ∧ b = c * a ∧ c = a * b ∧ a * b = -(b * a) ∧ b * c = -(c * b) := by
  have huu : (1 + c) * (1 + c) = c + c := by
    simp only [mul_add, add_mul, mul_one, one_mul]
    rw [hc]; abel
  have huw : (1 + c) * (1 - c) = 1 + 1 := by
    simp only [mul_sub, add_mul, mul_one, one_mul]
    rw [hc]; abel
  have hcca : c * (c * a) = -a := by rw [← mul_assoc, hc, neg_mul, one_mul]
  have e1 : (1 + c) * ((1 + c) * a) = -(a * ((1 + c) * (1 + c))) := by
    calc (1 + c) * ((1 + c) * a) = (1 + c) * (b * (1 + c)) := by rw [h1]
      _ = ((1 + c) * b) * (1 + c) := by rw [mul_assoc]
      _ = -(a * (1 + c)) * (1 + c) := by rw [h2]
      _ = -(a * ((1 + c) * (1 + c))) := by rw [neg_mul, mul_assoc]
  have l1 : (1 + c) * ((1 + c) * a) = c * a + c * a := by
    simp only [mul_add, add_mul, one_mul]
    rw [hcca]; abel
  have r1 : a * ((1 + c) * (1 + c)) = a * c + a * c := by rw [huu, mul_add]
  rw [l1, r1] at e1
  have hsum : (c * a + a * c) + (c * a + a * c) = 0 := by
    calc (c * a + a * c) + (c * a + a * c) = (c * a + c * a) + (a * c + a * c) := by abel
      _ = -(a * c + a * c) + (a * c + a * c) := by rw [e1]
      _ = 0 := neg_add_cancel _
  have hca : c * a = -(a * c) := eq_neg_of_add_eq_zero_left (halve _ hsum)
  have hac : a * c = -(c * a) := by rw [hca, neg_neg]
  have hcac : c * a * c = a := by
    rw [hca, neg_mul, mul_assoc, hc, mul_neg, mul_one, neg_neg]
  have e2 : ((1 + c) * a) * (1 - c) = b + b := by
    rw [h1, mul_assoc, huw, mul_add, mul_one]
  have l2 : ((1 + c) * a) * (1 - c) = c * a + c * a := by
    simp only [mul_sub, add_mul, mul_one, one_mul]
    rw [hcac, hac]; abel
  have hb2 : (b - c * a) + (b - c * a) = 0 := by
    calc (b - c * a) + (b - c * a) = (b + b) - (c * a + c * a) := by abel
      _ = 0 := by rw [← e2, l2, sub_self]
  have hb : b = c * a := sub_eq_zero.mp (halve _ hb2)
  have hab : a * b = c := by
    calc a * b = (a * c) * a := by rw [hb, mul_assoc]
      _ = c := by rw [hac, neg_mul, mul_assoc, ha, mul_neg, mul_one, neg_neg]
  have hba : b * a = -c := by rw [hb, mul_assoc, ha, mul_neg, mul_one]
  have hbc : b * c = a := by rw [hb]; exact hcac
  have hcb : c * b = -a := by rw [hb]; exact hcca
  exact ⟨hca, hb, hab.symm, by rw [hab, hba, neg_neg], by rw [hbc, hcb, neg_neg]⟩

theorem between_square_sides_the_corner_is_a_quarter_turn_about_their_product
    (a b : R) (ha : a * a = -1) (hb : b * b = -1) (hab : a * b = -(b * a)) :
    (a * b) * (a * b) = -1 ∧ (1 + a * b) * a = b * (1 + a * b)
      ∧ (1 + a * b) * b = -(a * (1 + a * b))
      ∧ (1 + a * b) * (1 + a * b) = a * b + a * b := by
  have hba : b * a = -(a * b) := by rw [hab, neg_neg]
  have haba : a * b * a = b := by
    rw [mul_assoc, hba, mul_neg, ← mul_assoc, ha, neg_mul, one_mul, neg_neg]
  have habb : a * b * b = -a := by rw [mul_assoc, hb, mul_neg, mul_one]
  have hbab : b * (a * b) = a := by
    rw [← mul_assoc, hba, neg_mul, mul_assoc, hb, mul_neg, mul_one, neg_neg]
  have haab : a * (a * b) = -b := by rw [← mul_assoc, ha, neg_mul, one_mul]
  have hsq : (a * b) * (a * b) = -1 := by
    calc (a * b) * (a * b) = a * (b * (a * b)) := by rw [mul_assoc]
      _ = -1 := by rw [hbab, ha]
  refine ⟨hsq, ?_, ?_, ?_⟩
  · simp only [mul_add, add_mul, mul_one, one_mul]
    rw [haba, hbab]; abel
  · simp only [mul_add, add_mul, mul_one, one_mul]
    rw [habb, haab]; abel
  · simp only [mul_add, add_mul, mul_one, one_mul]
    rw [hsq]; abel

theorem a_quarter_turn_between_two_sides_needs_them_square
    (a b u v : R) (halve : ∀ x : R, x + x = 0 → x = 0)
    (huv : u * v = 1) (h1 : u * a = b * u) (h2 : u * b = -(a * u))
    (hmid : u * (a * b + b * a) = (a * b + b * a) * u) :
    a * b = -(b * a) := by
  have key : u * (a * b + b * a) = -((a * b + b * a) * u) := by
    calc u * (a * b + b * a) = (u * a) * b + (u * b) * a := by simp only [mul_add, mul_assoc]
      _ = (b * u) * b + (-(a * u)) * a := by rw [h1, h2]
      _ = b * (u * b) + -(a * (u * a)) := by simp only [mul_assoc, neg_mul]
      _ = b * (-(a * u)) + -(a * (b * u)) := by rw [h2, h1]
      _ = -((a * b + b * a) * u) := by
        simp only [mul_neg, add_mul, mul_assoc]; abel
  have e : (a * b + b * a) * u = -((a * b + b * a) * u) := hmid.symm.trans key
  have hs : (a * b + b * a) * u = 0 := halve _ (eq_neg_iff_add_eq_zero.mp e)
  have h0 : a * b + b * a = 0 := by
    calc a * b + b * a = (a * b + b * a) * (u * v) := by rw [huv, mul_one]
      _ = ((a * b + b * a) * u) * v := by rw [mul_assoc]
      _ = 0 := by rw [hs, zero_mul]
  exact eq_neg_of_add_eq_zero_left h0

theorem the_rate_between_two_axes_is_the_rate_along_them_exactly_when_their_sides_are_square
    (a b : R) (ha : a * a = -1) (hb : b * b = -1) :
    (a + b) * (a + b) = -1 + -1 ↔ a * b = -(b * a) := by
  have hexp : (a + b) * (a + b) = (a * b + b * a) + (-1 + -1) := by
    simp only [mul_add, add_mul]
    rw [ha, hb]; abel
  constructor
  · intro h
    rw [hexp] at h
    have h' : (a * b + b * a) + (-1 + -1) = 0 + (-1 + -1) := by rw [zero_add]; exact h
    exact eq_neg_of_add_eq_zero_left (add_right_cancel h')
  · intro h
    rw [hexp, h, neg_add_cancel, zero_add]

theorem with_the_three_sides_square_a_wave_along_the_body_slant_goes_at_the_same_rate
    (a b c : R) (ha : a * a = -1) (hb : b * b = -1) (hc : c * c = -1)
    (hab : a * b = -(b * a)) (hbc : b * c = -(c * b)) (hac : a * c = -(c * a)) :
    (a + b + c) * (a + b + c) = -1 + -1 + -1 := by
  simp only [mul_add, add_mul]
  rw [ha, hb, hc, hab, hbc, hac]; abel

theorem at_a_corner_between_square_sides_what_the_way_holds_is_carried_by_the_quarter_turn
    (a b f : R) (ha : a * a = -1) (hab : a * b = -(b * a))
    (hf : f * f = -1) (hfa : f * a = a * f) (hfb : f * b = b * f) :
    (1 - f * b) * (1 - f * a) = (1 + a * b) * (1 - f * a) := by
  have hba : b * a = -(a * b) := by rw [hab, neg_neg]
  have p1 : f * b * (f * a) = a * b := by
    calc f * b * (f * a) = f * ((b * f) * a) := by simp only [mul_assoc]
      _ = f * ((f * b) * a) := by rw [← hfb]
      _ = (f * f) * (b * a) := by simp only [mul_assoc]
      _ = a * b := by rw [hf, hba, neg_mul_neg, one_mul]
  have p2 : a * b * (f * a) = f * b := by
    calc a * b * (f * a) = a * ((b * f) * a) := by simp only [mul_assoc]
      _ = a * ((f * b) * a) := by rw [← hfb]
      _ = (a * f) * (b * a) := by simp only [mul_assoc]
      _ = (f * a) * (b * a) := by rw [← hfa]
      _ = f * (a * (b * a)) := by simp only [mul_assoc]
      _ = f * b := by rw [hba, mul_neg, ← mul_assoc, ha, neg_mul, one_mul, neg_neg]
  simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul]
  rw [p1, p2]; abel

theorem a_record_can_be_undone_whatever_its_side
    (a p q : R) (ha : a * a = -1) (hpa : p * a = a * p) (hqa : q * a = a * q) (hpq : p * q = q * p) :
    (p - q * a) * (p + q * a) = p * p + q * q := by
  have m1 : q * a * p = p * (q * a) := by
    calc q * a * p = q * (a * p) := by rw [mul_assoc]
      _ = q * (p * a) := by rw [← hpa]
      _ = (q * p) * a := by rw [mul_assoc]
      _ = (p * q) * a := by rw [← hpq]
      _ = p * (q * a) := by rw [mul_assoc]
  have m2 : q * a * (q * a) = -(q * q) := by
    calc q * a * (q * a) = q * ((a * q) * a) := by simp only [mul_assoc]
      _ = q * ((q * a) * a) := by rw [← hqa]
      _ = (q * q) * (a * a) := by simp only [mul_assoc]
      _ = -(q * q) := by rw [ha, mul_neg, mul_one]
  simp only [mul_add, sub_mul]
  rw [m1, m2]; abel

end APFPaper6.CornerSquare
