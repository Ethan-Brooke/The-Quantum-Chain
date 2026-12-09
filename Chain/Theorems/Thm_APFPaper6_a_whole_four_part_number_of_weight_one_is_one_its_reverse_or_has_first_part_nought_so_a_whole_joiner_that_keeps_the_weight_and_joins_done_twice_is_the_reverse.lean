/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-04; not gated, not reviewed)
name: APFPaper6_a_whole_four_part_number_of_weight_one_is_one_its_reverse_or_has_first_part_nought_so_a_whole_joiner_that_keeps_the_weight_and_joins_done_twice_is_the_reverse
title: A whole four-part number of weight one is one, its reverse, or has first part nought; so a whole joiner that keeps the weight and joins anything, done twice, is the reverse, and comes back in four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 4 December, 08:19 Pacific: "See note from zip", read as Sib's
 DERIVATION of 08:12 and her MSG_sib_083, item 6: "Is 'the corner joining keeps the weight up to its size'
 something your lane, the inputs, can reach: from B04, or from your pass 351's step that loses nothing?" Sib's
 DERIVATION of 07:56, section 2: what goes with both knocks joins nothing (statement 6); what goes with the first
 knock joins the halves exactly when it turns the second round (statement 7); the joiner done twice is not
 derived. Sib's DERIVATION of 08:12, four-part statement 2: a number of weight one, taken twice, is the reverse
 exactly when its first part is nought. The builder's definitions of 19 November: Num4 over the whole numbers,
 qmul, weight (Def_APFPaper6_TurnRule3). Pass 351 for a step that loses nothing on finitely many states.
status: Theorems of whole-number arithmetic on the builder's four-part numbers. That the joiner is a WHOLE
 four-part number is the reading this file rests on: by hand, B06 bills epsilon for each record kept, so a count
 of records is whole, and the author's ruling of 18 November has a continuum only through finer resolutions.
 That the joiner keeps the weight is taken, as in Sib's table. Nothing is derived from the six inputs.
statement: in words.
 1. A whole four-part number of weight one has first part nought, or is one, or is the reverse of one.
 2. A four-part number of weight one with first part nought, taken twice, is the reverse of one.
 3. One and its reverse go with every four-part number.
 4. So a whole four-part number of weight one that fails to go with some four-part number, taken twice, is the
    reverse. Such is every joiner, by Sib's statement 6: what goes with both knocks joins nothing.
 5. A whole four-part number of weight one, taken four times, is one: it comes back in four.
 6. Control: (3, 4, 0, 0) is whole, keeps the weight up to its size (twenty-five), fails to go with the second
    axis, and taken twice is (-7, 24, 0, 0), which is not the reverse of its weight. So on whole numbers "up to
    its size" is not enough; weight one is.
what this shows, and what it does not:
 - On whole numbers, Sib's open item "the joiner done twice is the reverse" follows from two things: the joiner
   keeps the weight, and it joins. Neither motion (pass 350) nor the corner joining is needed. Wholeness does
   what continuity was asked to do: there are only eight whole numbers of weight one.
 - Not reached: "the corner joining keeps the weight up to its size" from B04 or from pass 351. The inputs do not
   speak of adding numbers. Pass 351 gives statement 5's kind of fact (coming back) for steps on finitely many
   states; statement 5 here is its arithmetic form for the eight.
 - Not shown: that the joiner is whole; that it keeps the weight; that it is a four-part number at all.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TurnRule3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace APFPaper6.TurnRule3

/-- 1. A whole four-part number of weight one has first part nought, or is one, or is the reverse of one. -/
theorem a_whole_four_part_number_of_weight_one_has_first_part_nought_or_is_one_or_its_reverse
    (u : Num4) (h : weight u = 1) :
    u.r = 0 ∨ u = ⟨1, 0, 0, 0⟩ ∨ u = ⟨-1, 0, 0, 0⟩ := by
  simp only [weight] at h
  by_cases hr : u.r = 0
  · exact Or.inl hr
  · right
    have h1 : 0 < u.r ^ 2 := by positivity
    have hx : u.x ^ 2 = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
    have hy : u.y ^ 2 = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
    have hz : u.z ^ 2 = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
    have hx0 : u.x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx
    have hy0 : u.y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy
    have hz0 : u.z = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz
    have hr2 : (u.r - 1) * (u.r + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hr2 with h2 | h2
    · left
      ext
      · show u.r = 1
        linarith
      · exact hx0
      · exact hy0
      · exact hz0
    · right
      ext
      · show u.r = -1
        linarith
      · exact hx0
      · exact hy0
      · exact hz0

/-- 2. A four-part number of weight one with first part nought, taken twice, is the reverse of one. -/
theorem with_weight_one_and_first_part_nought_taken_twice_it_is_the_reverse_of_one
    (u : Num4) (h : weight u = 1) (hr : u.r = 0) : qmul u u = ⟨-1, 0, 0, 0⟩ := by
  simp only [weight, hr] at h
  ext
  · simp only [qmul, hr]
    linear_combination (-1 : ℤ) * h
  · simp only [qmul, hr]
    ring
  · simp only [qmul, hr]
    ring
  · simp only [qmul, hr]
    ring

/-- 3. One and its reverse go with every four-part number. -/
theorem one_and_its_reverse_go_with_every_four_part_number (q : Num4) :
    qmul ⟨1, 0, 0, 0⟩ q = qmul q ⟨1, 0, 0, 0⟩ ∧ qmul ⟨-1, 0, 0, 0⟩ q = qmul q ⟨-1, 0, 0, 0⟩ := by
  constructor <;> ext <;> simp only [qmul] <;> ring

/-- 4. So a whole four-part number of weight one that fails to go with some four-part number, taken twice,
is the reverse of one. -/
theorem a_whole_joiner_that_keeps_the_weight_and_joins_done_twice_is_the_reverse
    (u : Num4) (h : weight u = 1) (hj : ∃ q : Num4, qmul u q ≠ qmul q u) : qmul u u = ⟨-1, 0, 0, 0⟩ := by
  obtain ⟨q, hq⟩ := hj
  rcases a_whole_four_part_number_of_weight_one_has_first_part_nought_or_is_one_or_its_reverse u h with
    hr | rfl | rfl
  · exact with_weight_one_and_first_part_nought_taken_twice_it_is_the_reverse_of_one u h hr
  · exact absurd (one_and_its_reverse_go_with_every_four_part_number q).1 hq
  · exact absurd (one_and_its_reverse_go_with_every_four_part_number q).2 hq

/-- 5. A whole four-part number of weight one, taken four times, is one. -/
theorem a_whole_four_part_number_of_weight_one_comes_back_in_four
    (u : Num4) (h : weight u = 1) : qmul (qmul u u) (qmul u u) = ⟨1, 0, 0, 0⟩ := by
  rcases a_whole_four_part_number_of_weight_one_has_first_part_nought_or_is_one_or_its_reverse u h with
    hr | rfl | rfl
  · rw [with_weight_one_and_first_part_nought_taken_twice_it_is_the_reverse_of_one u h hr]
    ext <;> simp only [qmul] <;> norm_num
  · ext <;> simp only [qmul] <;> norm_num
  · ext <;> simp only [qmul] <;> norm_num

/-- 6. Control: (3, 4, 0, 0) is whole, has weight twenty-five, fails to go with the second axis, and taken twice
is (-7, 24, 0, 0), not the reverse of its weight. -/
theorem three_four_keeps_the_weight_up_to_its_size_joins_and_done_twice_is_not_the_reverse :
    weight ⟨3, 4, 0, 0⟩ = 25 ∧
    qmul ⟨3, 4, 0, 0⟩ ⟨0, 0, 1, 0⟩ ≠ qmul ⟨0, 0, 1, 0⟩ ⟨3, 4, 0, 0⟩ ∧
    qmul ⟨3, 4, 0, 0⟩ ⟨3, 4, 0, 0⟩ = ⟨-7, 24, 0, 0⟩ ∧
    qmul ⟨3, 4, 0, 0⟩ ⟨3, 4, 0, 0⟩ ≠ ⟨-25, 0, 0, 0⟩ := by
  refine ⟨by simp only [weight]; norm_num, ?_, ?_, ?_⟩
  · intro hc
    have := congrArg Num4.z hc
    simp only [qmul] at this
    norm_num at this
  · ext <;> simp only [qmul] <;> norm_num
  · intro hc
    have := congrArg Num4.r hc
    simp only [qmul] at this
    norm_num at this

end APFPaper6.TurnRule3
