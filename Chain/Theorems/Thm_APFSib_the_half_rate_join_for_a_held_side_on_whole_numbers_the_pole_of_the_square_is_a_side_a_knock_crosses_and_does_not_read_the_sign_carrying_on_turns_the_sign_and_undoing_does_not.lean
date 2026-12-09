/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_half_rate_join_for_a_held_side_on_whole_numbers_the_pole_of_the_square_is_a_side_a_knock_crosses_and_does_not_read_the_sign_carrying_on_turns_the_sign_and_undoing_does_not
title: The half-rate join for a held side, on whole numbers. The pole of the square is a side that a knock of the
 number crosses, and it does not read the number's sign. Brought back by carrying on, the sign is turned; brought
 back by undoing, it is not. So call 3's two readings are there, differing exactly on the pole
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-03 19:22 Pacific: "Let’s consult gage and quantum physics to answer the
 question and then proceed". A direction, NOT a ruling. The question was this seat's of 19:00: in the
 Supplement's circle, are the two poles the two sides of the held comparison, or one side with its sign turned?
 This seat's files of tonight on the square of a number and on call 3, both imported. The builder's record 104
 and his Def_APFPaper6_TurnRule (gmul, SUPPLIED by its own header).
status: PROVED, of whole-number pairs under gmul. SUPPLIED and not derived: gmul; that what is held of a number
 is its square (reading B of this seat's page of 19:00, taken here on the physics consulted, NOT ruled); that a
 turning-over of the side is a knock of the number. No form of an input is typed or proposed.
statement: in words. The pole of a number's square is whether the first part of the square is above nought. A
 sign of a number is whether its first part is above nought, or is nought with the second part above nought.
 1. (a_knock_of_the_number_turns_over_the_pole_of_its_square) Where the first part of the square is not nought,
    a knock of the number turns the pole over.
 2. (a_knock_keeps_the_first_part_of_the_square_off_nought) And leaves that first part not nought, so the knock
    is a step of such numbers.
 3. (the_pole_of_the_square_does_not_read_the_sign_of_the_number) A number and its reverse have the same pole.
 4. (two_knocks_turn_over_the_sign_of_a_number_that_is_not_nought) Two knocks turn over the sign of a number
    that is not nought.
 5. (brought_back_by_undoing_the_knock_the_number_is_as_it_was) A knock and then its undoing leave the number
    as it was.
 6. (where_the_step_is_a_knock_two_readings_that_differ_exactly_on_the_pole_of_the_square_step_by_the_quarter_turn)
    For any step of such numbers that acts as the knock, there are two readings that differ exactly where the
    pole is drawn and that step by the quarter turn at each knock.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_square_of_a_two_part_number_reads_it_up_to_its_sign_a_knock_of_the_number_reverses_the_square_and_a_corner_of_the_number_is_a_quarter_turn_of_the_square
import Theorems.Thm_APFSib_call_3_where_a_step_crosses_a_held_side_two_readings_that_differ_exactly_on_the_side_step_by_the_modulators_quarter_turn_exactly_when_the_step_done_twice_turns_over_a_sign

set_option autoImplicit false

namespace APFSib.HalfRateJoin

open APFPaper6.TurnRule APFSib.SquareOfANumber APFSib.CallThree

/-- Statement 1. -/
theorem a_knock_of_the_number_turns_over_the_pole_of_its_square (z : ℤ × ℤ)
    (h : (gmul z z).1 ≠ 0) :
    decide (0 < (gmul (gmul (0, 1) z) (gmul (0, 1) z)).1) = !decide (0 < (gmul z z).1) := by
  rw [a_knock_of_the_number_reverses_its_square z, Prod.fst_neg]
  by_cases hp : 0 < (gmul z z).1
  · have hn : ¬ (0 < -(gmul z z).1) := by omega
    rw [decide_eq_true hp, decide_eq_false hn]; rfl
  · have hn : 0 < -(gmul z z).1 := by omega
    rw [decide_eq_false hp, decide_eq_true hn]; rfl

/-- Statement 2. -/
theorem a_knock_keeps_the_first_part_of_the_square_off_nought (z : ℤ × ℤ)
    (h : (gmul z z).1 ≠ 0) : (gmul (gmul (0, 1) z) (gmul (0, 1) z)).1 ≠ 0 := by
  rw [a_knock_of_the_number_reverses_its_square z, Prod.fst_neg]
  omega

/-- Statement 3. -/
theorem the_pole_of_the_square_does_not_read_the_sign_of_the_number (z : ℤ × ℤ) :
    decide (0 < (gmul (-z) (-z)).1) = decide (0 < (gmul z z).1) := by
  rw [the_square_of_a_two_part_number_does_not_read_its_sign z]

/-- Statement 4. -/
theorem two_knocks_turn_over_the_sign_of_a_number_that_is_not_nought (z : ℤ × ℤ)
    (hz : z.1 ≠ 0 ∨ z.2 ≠ 0) :
    decide (0 < (gmul (0, 1) (gmul (0, 1) z)).1 ∨
        ((gmul (0, 1) (gmul (0, 1) z)).1 = 0 ∧ 0 < (gmul (0, 1) (gmul (0, 1) z)).2))
      = !decide (0 < z.1 ∨ (z.1 = 0 ∧ 0 < z.2)) := by
  rw [(two_knocks_of_the_number_reverse_it_and_leave_its_square_as_it_was z).1, Prod.fst_neg, Prod.snd_neg]
  by_cases hp : 0 < z.1 ∨ (z.1 = 0 ∧ 0 < z.2)
  · have hn : ¬ (0 < -z.1 ∨ (-z.1 = 0 ∧ 0 < -z.2)) := by omega
    rw [decide_eq_true hp, decide_eq_false hn]; rfl
  · have hn : 0 < -z.1 ∨ (-z.1 = 0 ∧ 0 < -z.2) := by omega
    rw [decide_eq_false hp, decide_eq_true hn]; rfl

/-- Statement 5. -/
theorem brought_back_by_undoing_the_knock_the_number_is_as_it_was (z : ℤ × ℤ) :
    gmul (0, -1) (gmul (0, 1) z) = z := by
  ext <;> simp [gmul]

/-- Statement 6. -/
theorem where_the_step_is_a_knock_two_readings_that_differ_exactly_on_the_pole_of_the_square_step_by_the_quarter_turn
    (re : {z : ℤ × ℤ // (gmul z z).1 ≠ 0} → {z : ℤ × ℤ // (gmul z z).1 ≠ 0})
    (hre : ∀ x, (re x).1 = gmul (0, 1) x.1) :
    ∃ a b : {z : ℤ × ℤ // (gmul z z).1 ≠ 0} → Bool,
      (∀ x, a (re x) = (!b x) ∧ b (re x) = a x) ∧
        ∀ x, xor (a x) (b x) = decide (0 < (gmul x.1 x.1).1) := by
  refine where_a_step_crosses_a_side_and_done_twice_turns_over_a_sign_two_readings_differ_exactly_on_the_side_and_step_by_the_quarter_turn_at_each_crossing
    re (fun x => decide (0 < (gmul x.1 x.1).1))
    (fun x => decide (0 < x.1.1 ∨ (x.1.1 = 0 ∧ 0 < x.1.2))) ?_ ?_
  · intro x
    show decide (0 < (gmul (re x).1 (re x).1).1) = !decide (0 < (gmul x.1 x.1).1)
    rw [hre x]
    exact a_knock_of_the_number_turns_over_the_pole_of_its_square x.1 x.2
  · intro x
    show decide (0 < (re (re x)).1.1 ∨ ((re (re x)).1.1 = 0 ∧ 0 < (re (re x)).1.2))
      = !decide (0 < x.1.1 ∨ (x.1.1 = 0 ∧ 0 < x.1.2))
    rw [hre (re x), hre x]
    refine two_knocks_turn_over_the_sign_of_a_number_that_is_not_nought x.1 ?_
    by_contra hc
    have h1 : x.1.1 = 0 := by_contra fun h => hc (Or.inl h)
    have h2 : x.1.2 = 0 := by_contra fun h => hc (Or.inr h)
    refine x.2 ?_
    simp [gmul, h1, h2]

end APFSib.HalfRateJoin
