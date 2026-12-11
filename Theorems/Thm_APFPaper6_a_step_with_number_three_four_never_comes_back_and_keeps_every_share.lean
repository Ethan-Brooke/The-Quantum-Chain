/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_a_step_with_number_three_four_never_comes_back_and_keeps_every_share
title: The product with (3, 4), repeated any number of times, never brings a number back to its own direction, to its reverse, or to a quarter turn either way; the product with any one number multiplies every count by one whole number and so keeps every share; so the turns between the quarter turns are among the steps today's conditions allow, each at a cost in count
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 14:21 HST: "Yes. I thought we had the circle figured out…". His rulings
 on where the circle is: 2026-11-14 12:47 HST, "Yes, reread as proposed" (RULING_continuity_reread_2026-11-14,
 this seat's); 2026-11-18 15:17 HST and 15:39 HST, to the pull-back seat
 (RULING_a_context_has_finitely_many_held_states_and_a_continuum_only_through_finer_contexts_2026-11-18;
 RULING_a_family_of_finer_resolutions_is_more_contexts_joined_by_ways_between_them_2026-11-18).
 THE 3-4-5 TURN IS THE PULL-BACK SEAT'S, typed on 2026-11-16:
 Thm_APFPaper5_K3_the_345_turn_never_returns_and_never_turns_a_side_over (in that seat's bundle v54,
 sha256 begins 6a47a25bc52c5bda), read today by its title and the names of its statements. The first
 two theorems here restate what this seat needs of it, on this seat's product of two-part numbers;
 that file is not imported. Pass 115 of this seat (the_conditions_can_be_met_by_the_product_with_any_number).
consumes_inputs: none.
statement: ordinary arithmetic of pairs of whole numbers. The product is gmul of pass 60.
 (the_three_four_turn_repeated_keeps_its_two_parts_off_the_fives) the product with (3, 4) applied n
 times to (3, 4) has first part 3 and second part 4, each taken off the nearest lower multiple of 5.
 (the_three_four_turn_repeated_never_comes_back) so neither part is ever nothing. A number is back in
 its own direction or its reverse only when the second part of what multiplies it is nothing, and a
 quarter turn either way only when the first is.
 (the_product_with_any_number_multiplies_every_count_by_one_whole_number) where the count is the two
 squares of the number.
 (the_product_with_any_number_keeps_every_share) the count of one number times the count of another
 carried on equals the same the other way round; and what two count together is multiplied by the same
 whole number as each count.
 (the_three_four_turn_multiplies_every_count_by_twenty_five).
reading: the four quarter turns are the only products that keep every count (pass 114). Every other
 product is a turn that costs count. The product with (3, 4) is one that never comes back. It is among
 the steps the conditions of pass 115 allow: that pass's world holds for any one pair.
not_claimed: that the grid world's own rule has a step, a way or a round trip whose number is (3, 4):
 NOT TYPED; one branch of the kept rule multiplies by (1, 0), (1, 1) or (-1, 1). That a family of
 contexts joined by ways exists, has a limit, or that the limit is a circle: his rulings say where a
 continuum can come from and do not claim one. That a share is a chance. Born.
-/
import Theorems.Thm_APFPaper6_what_is_read_now_fixes_the_number_and_checks_against_gauge_and_quantum_structure

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- The product with (3, 4), applied any number of times to a pair whose parts leave 3 and 4 over
fives, gives a pair whose parts leave 3 and 4 over fives. -/
theorem the_three_four_turn_repeated_keeps_its_two_parts_off_the_fives (n : ℕ) (z : ℤ × ℤ)
    (h1 : z.1 % 5 = 3) (h2 : z.2 % 5 = 4) :
    (Nat.iterate (gmul (3, 4)) n z).1 % 5 = 3 ∧ (Nat.iterate (gmul (3, 4)) n z).2 % 5 = 4 := by
  induction n generalizing z with
  | zero => exact ⟨h1, h2⟩
  | succ n ih =>
    refine ih (gmul (3, 4) z) ?_ ?_
    · unfold gmul
      dsimp only
      omega
    · unfold gmul
      dsimp only
      omega

/-- So repeated any number of times from (3, 4) itself, neither part is ever nothing: the turn
never comes back to its own direction, its reverse, or a quarter turn either way. -/
theorem the_three_four_turn_repeated_never_comes_back (n : ℕ) :
    (Nat.iterate (gmul (3, 4)) n (3, 4)).1 ≠ 0 ∧ (Nat.iterate (gmul (3, 4)) n (3, 4)).2 ≠ 0 := by
  have h := the_three_four_turn_repeated_keeps_its_two_parts_off_the_fives n (3, 4) (by decide)
    (by decide)
  constructor
  · intro h0
    rw [h0] at h
    omega
  · intro h0
    rw [h0] at h
    omega

/-- The product with any one number multiplies every count by one whole number, where the count is
the two squares of the number. -/
theorem the_product_with_any_number_multiplies_every_count_by_one_whole_number (k a : ℤ × ℤ) :
    (gmul k a).1 ^ 2 + (gmul k a).2 ^ 2 = (k.1 ^ 2 + k.2 ^ 2) * (a.1 ^ 2 + a.2 ^ 2) := by
  unfold gmul
  dsimp only
  ring

/-- So it keeps every share: the counts of two numbers stand to each other after it as before; and
what two count together is multiplied by the same whole number. -/
theorem the_product_with_any_number_keeps_every_share (k a b : ℤ × ℤ) :
    ((gmul k a).1 ^ 2 + (gmul k a).2 ^ 2) * (b.1 ^ 2 + b.2 ^ 2) =
        (a.1 ^ 2 + a.2 ^ 2) * ((gmul k b).1 ^ 2 + (gmul k b).2 ^ 2) ∧
      (gmul k a).1 * (gmul k b).1 + (gmul k a).2 * (gmul k b).2 =
        (k.1 ^ 2 + k.2 ^ 2) * (a.1 * b.1 + a.2 * b.2) := by
  unfold gmul
  dsimp only
  constructor
  · ring
  · ring

/-- The product with (3, 4) multiplies every count by twenty-five. -/
theorem the_three_four_turn_multiplies_every_count_by_twenty_five (a : ℤ × ℤ) :
    (gmul (3, 4) a).1 ^ 2 + (gmul (3, 4) a).2 ^ 2 = 25 * (a.1 ^ 2 + a.2 ^ 2) := by
  unfold gmul
  dsimp only
  ring

end APFPaper6.TurnRule
