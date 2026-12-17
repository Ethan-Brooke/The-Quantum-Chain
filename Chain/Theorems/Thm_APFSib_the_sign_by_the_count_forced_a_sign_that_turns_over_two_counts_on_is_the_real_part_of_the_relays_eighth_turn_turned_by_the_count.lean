/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_sign_by_the_count_forced_a_sign_that_turns_over_two_counts_on_is_the_real_part_of_the_relays_eighth_turn_turned_by_the_count
title: The sign by the count, forced: a sign that turns over two counts on is the real part of the relay's eighth
 turn turned by the count
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 09:25 Pacific: "Yes", to "Shall I try to derive the sign by the count from
 the tree?". Used: the tree's turn by the count (pass 755: placeCount, turnBy, the turn that makes the walk of the
 other hand), the common knock, and pass 754's relay three times.
status: RESEARCH, record 196. Not of record.
statement: in words. Read a Gaussian number c = a + b i as the first part of a way's number (a, b, 0, 0).
 1. The real part of c turned by the count n reads a, -b, -a, b as n is 0, 1, 2, 3 mod 4.
 2. Two counts on, it turns over.
 3. It is a sign (1 or -1) at every count exactly when both parts of c are signs.
 4. Both parts signs: c is 1 + i turned by a quarter turn 0, 1, 2 or 3 times; and 1 + i is the relay's eighth
    turn halved (the relay three times is 2 + 2i).
 5. The sign by the count, the real part of 1 - i turned by the count, is + + - - as n is 0, 1, 2, 3 mod 4.
 6. The sign by the count, forced: a sign at each count that turns over two counts on is the real part of the
    number (b 0) - (b 1) i turned by the count, and both its parts are signs.
 7. Over one period, four signs that sum to nought and are not the alternating sign are exactly those that turn
    over two counts on; and those are the four shifts of + + - -.
note: What it means. Sib 510 and Sib 523 put the sign by the count in by hand. Here it is read from the tree's turn
 by the count, the turn that makes the walk of the other hand (pass 755), given three conditions on a sign at each
 place: (i) it is 1 or -1 (at whole numbers the step is the knock step or its negative, Sib 523); (ii) it is read
 from the count; (iii) it turns over two counts on, as the turn by the count does. By 7, (iii) is the same as
 moving no node (summing to nought over a period) and reaching the mirror (not the alternating sign), which the
 script in this packet tests. Then the sign is + + - - up to which count the origin has mod 4, a relabelling, and
 its number is the relay's eighth turn halved, up to a quarter turn. WHAT IT DOES NOT SHOW. That (i) to (iii) are
 forced by the world; that the step is a word of the world; anything about masses. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_round_formalized_three_one_axis_steps_after_the_eighth_turn_the_relay_turns_the_three_maps_round_and_a_turn_at_each_place_by_its_count_gives_the_walk_of_the_other_hand

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid APFOne.RoundWalk APFSib.Links

namespace APFSib.SignByTheCount

/-- The knock on a number of the form (a + b i, 0). -/
theorem the_knock_on_a_first_part (a b : ℤ) : iTurn ⟨a, b, 0, 0⟩ = ⟨-b, a, 0, 0⟩ := by
  rw [the_common_knock]; simp

/-- 1. **The real part of a Gaussian number turned by the count.** For c = a + b i, the first part's real part of
c turned by the count n reads a, -b, -a, b as n is 0, 1, 2, 3 mod 4. -/
theorem the_real_part_of_a_number_turned_by_the_count (a b n : ℤ) :
    (turnBy n ⟨a, b, 0, 0⟩).r =
      if n % 4 = 0 then a else if n % 4 = 1 then -b else if n % 4 = 2 then -a else b := by
  have h4 : 0 ≤ n % 4 ∧ n % 4 < 4 := ⟨Int.emod_nonneg n (by norm_num), Int.emod_lt_of_pos n (by norm_num)⟩
  unfold turnBy
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h <;>
    simp [h, Function.iterate_succ_apply', the_knock_on_a_first_part]

/-- 2. **Two counts on, it turns over.** -/
theorem two_counts_on_the_real_part_turns_over (a b n : ℤ) :
    (turnBy (n + 2) ⟨a, b, 0, 0⟩).r = -(turnBy n ⟨a, b, 0, 0⟩).r := by
  rw [the_real_part_of_a_number_turned_by_the_count, the_real_part_of_a_number_turned_by_the_count]
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h <;>
    · have : (n + 2) % 4 = (n % 4 + 2) % 4 := by omega
      simp only [this, h]; norm_num

/-- 3. **It is a sign at every count exactly when both parts of c are signs.** -/
theorem the_real_part_is_a_sign_at_every_count_iff_both_parts_are_signs (a b : ℤ) :
    (∀ n : ℤ, (turnBy n ⟨a, b, 0, 0⟩).r * (turnBy n ⟨a, b, 0, 0⟩).r = 1) ↔ (a * a = 1 ∧ b * b = 1) := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [the_real_part_of_a_number_turned_by_the_count] at h0 h1
    norm_num at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨ha, hb⟩ n
    rw [the_real_part_of_a_number_turned_by_the_count]
    split_ifs <;> linarith

/-- 4. **Both parts signs: c is the relay's eighth turn, halved, times a quarter turn.** The relay three times is
2 + 2i (pass 754); a number whose parts are both signs is 1 + i turned by the knock 0, 1, 2 or 3 times. -/
theorem the_relay_three_times_is_twice_one_plus_i :
    relay (relay (relay ⟨1, 0, 0, 0⟩)) = scaleN 2 ⟨1, 1, 0, 0⟩ := by
  rw [the_relay_three_times_turns_by_two_plus_two_i]; simp [scaleN]

theorem both_parts_signs_is_one_plus_i_turned_by_a_quarter_turn (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    ∃ k : ℤ, 0 ≤ k ∧ k < 4 ∧ turnBy k ⟨1, 1, 0, 0⟩ = ⟨a, b, 0, 0⟩ := by
  have ha' : a = 1 ∨ a = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ha with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hb' : b = 1 ∨ b = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hb with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact ⟨0, by norm_num, by norm_num, by simp [turnBy]⟩
  · exact ⟨3, by norm_num, by norm_num, by simp [turnBy, Function.iterate_succ_apply', the_knock_on_a_first_part]⟩
  · exact ⟨1, by norm_num, by norm_num, by simp [turnBy, the_knock_on_a_first_part]⟩
  · exact ⟨2, by norm_num, by norm_num, by simp [turnBy, Function.iterate_succ_apply', the_knock_on_a_first_part]⟩

/-- 5. **The sign by the count** is the real part of 1 - i turned by the count: + + - - as n is 0, 1, 2, 3 mod 4. -/
theorem the_sign_by_the_count_is_plus_plus_minus_minus (n : ℤ) :
    (turnBy n ⟨1, -1, 0, 0⟩).r = if n % 4 = 0 ∨ n % 4 = 1 then 1 else -1 := by
  rw [the_real_part_of_a_number_turned_by_the_count]
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h <;> simp [h]

/-- 6. **The sign by the count, forced.** A sign at each count (b n is 1 or -1) that turns over two counts on is
the real part of a number turned by the count, the number (b 0) - (b 1) i, whose parts are both signs. -/
theorem a_sign_that_turns_over_two_counts_on_is_the_real_part_of_a_number_turned_by_the_count
    (b : ℤ → ℤ) (hs : ∀ n, b n * b n = 1) (h2 : ∀ n, b (n + 2) = -b n) :
    (∀ n, b n = (turnBy n ⟨b 0, -b 1, 0, 0⟩).r) ∧ b 0 * b 0 = 1 ∧ (-b 1) * (-b 1) = 1 := by
  refine ⟨?_, hs 0, by linarith [hs 1]⟩
  set g : ℤ → ℤ := fun n => (turnBy n ⟨b 0, -b 1, 0, 0⟩).r with hg
  have g2 : ∀ n, g (n + 2) = -g n := fun n => two_counts_on_the_real_part_turns_over _ _ n
  have key : ∀ n : ℤ, b n = g n ∧ b (n + 1) = g (n + 1) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [hg, the_real_part_of_a_number_turned_by_the_count]
      · simp [hg, the_real_part_of_a_number_turned_by_the_count]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have e : (m : ℤ) + 1 + 1 = m + 2 := by ring
      rw [e, h2, g2, ih.1]
    | pred m ih =>
      have e1 : -(m : ℤ) - 1 + 1 = -m := by ring
      refine ⟨?_, by rw [e1]; exact ih.1⟩
      have hb : b (-(m : ℤ) - 1 + 2) = -b (-m - 1) := h2 _
      have hgg : g (-(m : ℤ) - 1 + 2) = -g (-m - 1) := g2 _
      have e2 : -(m : ℤ) - 1 + 2 = -m + 1 := by ring
      rw [e2] at hb hgg
      linarith [ih.2]
  exact fun n => (key n).1

/-- 7. **Over one period.** Four signs that sum to nought and are not the alternating sign are exactly those that
turn over two counts on. -/
theorem over_a_period_summing_to_nought_and_not_alternating_is_turning_over_two_counts_on
    (b0 b1 b2 b3 : ℤ) (h0 : b0 = 1 ∨ b0 = -1) (h1 : b1 = 1 ∨ b1 = -1) (h2 : b2 = 1 ∨ b2 = -1)
    (h3 : b3 = 1 ∨ b3 = -1) :
    (b0 + b1 + b2 + b3 = 0 ∧ ¬(b1 = -b0 ∧ b2 = b0 ∧ b3 = -b0)) ↔ (b2 = -b0 ∧ b3 = -b1) := by
  omega

/-- 7. And those are the four shifts of + + - -. -/
theorem turning_over_two_counts_on_over_a_period_is_a_shift_of_plus_plus_minus_minus
    (b0 b1 b2 b3 : ℤ) (h0 : b0 = 1 ∨ b0 = -1) (h1 : b1 = 1 ∨ b1 = -1) (h2 : b2 = -b0) (h3 : b3 = -b1) :
    (b0, b1, b2, b3) = (1, 1, -1, -1) ∨ (b0, b1, b2, b3) = (1, -1, -1, 1) ∨
      (b0, b1, b2, b3) = (-1, -1, 1, 1) ∨ (b0, b1, b2, b3) = (-1, 1, 1, -1) := by
  subst h2 h3
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> simp

end APFSib.SignByTheCount
