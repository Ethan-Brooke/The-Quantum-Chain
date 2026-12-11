/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_ways_from_one_start_lie_on_one_line_and_a_finer_direction_needs_two_starting_headings
title: Under the kept rule on the grid, the total over the ways from one place and heading that end with one heading always lies on one of four lines an eighth of a turn apart, so what two such totals count together has no second part; a direction between the eighth turns comes where two ways that began with two headings meet, and the smallest case gives (2, 1), whose product with itself is (3, 4)
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 14:28 HST, to this seat's question "Shall I type next where a direction
 finer than an eighth turn comes from in the grid world?": "Yes - all should be derivable". A direction;
 no ruling. Def_APFPaper6_TotalsOverWaysByEndHeading (this pass). Def_APFPaper6_TheKeptRule (pass 67).
 His ruling of 2026-11-19 09:56 HST that two ways meet only at the same place with the same heading.
 The 3-4-5 turn is the pull-back seat's of 2026-11-16.
consumes_inputs: none.
statement: on the grid world's own data for the kept rule.
 (every_total_from_one_start_to_one_end_heading_lies_on_one_line) for every number of records t,
 every place a and heading d, and every f that is nothing off one end heading g: the total over the
 ways from a with heading d, each way's number times f at its end, lies on the line of d and g.
 (a_number_on_its_line_is_not_between_the_eighth_turns) a number on any of the lines has its second
 part nothing, or its first, or its two parts equal, or opposite.
 (what_two_numbers_on_one_line_count_together_has_no_second_part) for two numbers on one line, the
 mirror of the one times the other has second part nothing.
 (a_way_straight_on_and_a_way_round_a_left_corner_meet_between_the_eighth_turns) one record, ending at
 the place (0, 1) with the heading north: the total from (0, 0) with the heading north is (1, 0), the
 total from (0, 0) with the heading east is (1, 1), and their sum (2, 1) has both parts, neither equal
 nor opposite.
 (one_record_of_the_table_on_two_headings_gives_the_same) the world's own table step, on the pattern
 with (1, 0) on east and on north and nothing on west and south, gives (2, 1) on north.
 (that_number_times_itself_is_the_three_four_number) the product of (2, 1) with itself is (3, 4).
reading: in the kept rule a way that begins with one heading never gives a direction between the eighth
 turns, however many ways meet. Such a direction is brought in by what is there to begin with: two
 ways with two headings whose numbers are not in the fixed relation of the lines.
not_claimed: that two ways with two headings at one place, holding (1, 0) each, ever arise from one
 way: by the first theorem they do NOT, since (1, 0) at one heading and (1, 0) at the next are not on
 one start's lines. Where such a pair comes from is NOT DERIVED. That the same holds with three
 directions: NOT LOOKED AT. That it holds for every rule that keeps the weight: by hand only. That
 the lines are a choice of how numbers are written and no more: by hand only. A chance. Born.
-/
import Definitions.Def_APFPaper6_TotalsOverWaysByEndHeading
import Theorems.Thm_APFPaper6_a_step_with_number_three_four_never_comes_back_and_keeps_every_share

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- Under the kept rule, the total over the ways from one place and heading that end with one
heading lies on the line of the two headings. -/
theorem every_total_from_one_start_to_one_end_heading_lies_on_one_line (t : ℕ) :
    ∀ (f : ℤ × ℤ → Dir4 → ℤ) (a : ℤ × ℤ) (d g : Dir4),
      (∀ (q : ℤ × ℤ) (g' : Dir4), g' ≠ g → f q g' = 0) → onLine d g (wayTotalK t f a d) := by
  induction t with
  | zero =>
    intro f a d g hf
    by_cases h : d = g
    · subst h
      cases d <;> simp [wayTotalK, onLine]
    · have h0 := hf a d h
      cases d <;> cases g <;> simp_all [wayTotalK, onLine]
  | succ t ih =>
    intro f a d g hf
    have h1 := ih f (stepTo a (moveDir Move.straight d)) (moveDir Move.straight d) g hf
    have h2 := ih f (stepTo a (moveDir Move.left d)) (moveDir Move.left d) g hf
    have h3 := ih f (stepTo a (moveDir Move.right d)) (moveDir Move.right d) g hf
    cases d <;> cases g <;>
      simp only [wayTotalK, sum3, moveDir, moveNumK, gmul, onLine] at h1 h2 h3 ⊢ <;> omega

/-- A number on any of the lines is not between the eighth turns. -/
theorem a_number_on_its_line_is_not_between_the_eighth_turns (d g : Dir4) (z : ℤ × ℤ)
    (h : onLine d g z) : z.2 = 0 ∨ z.1 = z.2 ∨ z.1 = 0 ∨ z.1 + z.2 = 0 := by
  cases d <;> cases g <;> simp only [onLine] at h <;> simp [h]

/-- For two numbers on one line, the mirror of the one times the other has no second part: what
two totals with the same ends count together is a whole number. -/
theorem what_two_numbers_on_one_line_count_together_has_no_second_part (d g : Dir4)
    (z w : ℤ × ℤ) (hz : onLine d g z) (hw : onLine d g w) : (gmul (gconj z) w).2 = 0 := by
  obtain ⟨z1, z2⟩ := z
  obtain ⟨w1, w2⟩ := w
  cases d <;> cases g <;> simp only [onLine] at hz hw <;> simp only [gmul, gconj] <;>
    first
      | (subst hz; subst hw; ring)
      | (have e1 : z1 = -z2 := by omega
         have e2 : w1 = -w2 := by omega
         subst e1; subst e2; ring)

/-- One record, ending at one place with the heading north: a way straight on and a way round a
left corner, from the same place with two headings, add to a number between the eighth turns. -/
theorem a_way_straight_on_and_a_way_round_a_left_corner_meet_between_the_eighth_turns :
    wayTotalK 1 (fun q g => if q = (0, 1) ∧ g = Dir4.north then 1 else 0) (0, 0) Dir4.north =
        (1, 0) ∧
      wayTotalK 1 (fun q g => if q = (0, 1) ∧ g = Dir4.north then 1 else 0) (0, 0) Dir4.east =
        (1, 1) ∧
      ((1 : ℤ) + 1 ≠ 0 ∧ (0 : ℤ) + 1 ≠ 0 ∧ (1 : ℤ) + 1 ≠ 0 + 1 ∧ ((1 : ℤ) + 1) + (0 + 1) ≠ 0) := by
  refine ⟨by decide, by decide, by decide⟩

/-- The world's own table step, on a pattern with (1, 0) on east and on north, gives (2, 1) on
north. -/
theorem one_record_of_the_table_on_two_headings_gives_the_same :
    (tableStepK ⟨(1, 0), (1, 0), (0, 0), (0, 0)⟩).north = (2, 1) := by
  decide

/-- The product of (2, 1) with itself is (3, 4). -/
theorem that_number_times_itself_is_the_three_four_number : gmul (2, 1) (2, 1) = (3, 4) := by
  decide

end APFPaper6.TurnRule
