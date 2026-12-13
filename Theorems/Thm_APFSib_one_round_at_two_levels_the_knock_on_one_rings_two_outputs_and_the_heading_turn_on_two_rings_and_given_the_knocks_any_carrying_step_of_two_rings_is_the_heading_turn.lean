/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_one_round_at_two_levels_the_knock_on_one_rings_two_outputs_and_the_heading_turn_on_two_rings_and_given_the_knocks_any_carrying_step_of_two_rings_is_the_heading_turn
title: One round at two levels: the knock on one ring's two outputs and the heading turn on two rings are the
 round; the heading turn is the knock twice after an exchange; and given the knocks, any carrying step of two rings
 by powers of i is the heading turn
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder's MSG 355 (2026-12-12 19:40), T1; the author to Sib, 19:43 ("keep pushing on this yourself"),
 a direction, not a ruling. Used: the master's StripForm (pass 605: reenter, crossOne, round), the occupant's ring
 words D and P, Sib's headTurn (K2 pass 7); this packet's carryStep, roundOnFirstOutputs, roundOnSecondOutputs and
 commonKnock.
status: PROVED (standard axioms). No definitions.
statement: in words. round (a, b) = (-b, a).
 1. Times i, read on a number's two parts, is the round (over the reals).
 2-3. The knock D k sends ring k's number to i times it and leaves the others; read on ring k's two outputs it is
    the round.
 4. headTurn j k = D j * D j * P (swap j k): the heading turn is the knock twice on one ring after the exchange of
    the two (for any j and k).
 5. The exchange P reads each ring off its partner.
 6-7. For j /= k, the heading turn read on the two rings' numbers is the round (over the complex numbers), and it
    leaves every other ring; equivalently it sends the second negated to the first and the first to the second.
 8-11. D k ^ m is i^m on ring k; four knocks are home; two knocks are the sign of that ring; the heading turn twice
    is the sign of each of the two rings.
 12. headTurn j k = carryStep j k 1 (-1).
 13. carryStep sends each of the two rings to the other times its number.
 14. A power of i is its power by the remainder of four.
 15-16. For j /= k and any p, q: carryStep j k (i^p) (i^q) = D j^(q+2) * D k^p * headTurn j k, and
    headTurn j k = D j^(3(q+2)) * D k^(3p) * carryStep j k (i^p) (i^q): given the knocks, any one carrying step of
    two rings by powers of i gives the heading turn, and the heading turn gives every one.
 17-18. A carrying step twice multiplies each of the two rings by the product of its numbers; it is the sign of
    each exactly when the numbers multiply to -1.
 19. The round on two rings is the round on their first outputs together with the round on their second outputs,
    in either order.
 20. The round on two rings respects the common knock.
 21-22. The round on the first outputs alone, or on the second outputs alone, does not.
 23. Every move the knocks generate (the real algebra of the D k) keeps each ring's number on its ring: it is
    diagonal.
 24. So for j /= k the heading turn is not among them: the one-ring round does not give the two-ring round.
note: What it shows. The builder's reading checks: the knock and the heading turn are one round, on a ring's two
 outputs and on two rings' numbers (1-3, 6). Given the knocks, record 144's "turn its own headings" is equivalent to
 any one step that carries each of two rings to the other by a power of i (15-16), so the round-or-mirror choice on
 two rings is no constraint once the knocks are in. Read on outputs, the heading turn is the modulator's own round
 done on two rings' first outputs and on their second outputs together (19), and the common knock is what pairs them
 (20-22). What is not shown: that the occupant may carry one ring's number to another ring at all; that is the open
 step, and nothing here derives it; 23-24 show it is not a consequence of the knocks alone.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether
import Definitions.Def_APFSib_ACarryingStepOfTwoRingsEachToTheOtherByANumberTheRoundOnTheirFirstOrSecondOutputsAndTheCommonKnock

set_option autoImplicit false

namespace APFSib.MobiusOccupant.OneRoundTwoLevels

open APFOccupant.StripForm APFOccupant.RingWords APFSib.HeadingTurn APFSib.MobiusOccupant Matrix Complex

variable {n : ℕ}

theorem times_i_read_on_a_numbers_two_parts_is_the_round (z : ℂ) :
    ((I * z).re, (I * z).im) = round (z.re, z.im) := by
  simp [APFOccupant.StripForm.round, APFOccupant.StripForm.crossOne, APFOccupant.StripForm.reenter]

theorem the_knock_of_one_ring_sends_its_number_to_i_times_it_and_leaves_the_others
    (k : Fin n) (v : Fin n → ℂ) (a : Fin n) :
    (D k *ᵥ v) a = if a = k then I * v a else v a := by
  by_cases h : a = k
  · subst h; simp [D, mulVec_diagonal]
  · simp [D, mulVec_diagonal, h]

theorem the_knock_of_one_ring_read_on_that_rings_two_marks_is_the_round
    (k : Fin n) (v : Fin n → ℂ) :
    (((D k *ᵥ v) k).re, ((D k *ᵥ v) k).im) = round ((v k).re, (v k).im) := by
  rw [the_knock_of_one_ring_sends_its_number_to_i_times_it_and_leaves_the_others, if_pos rfl]
  exact times_i_read_on_a_numbers_two_parts_is_the_round (v k)

theorem the_heading_turn_is_twice_the_knock_of_one_ring_after_the_exchange_of_the_two
    (j k : Fin n) : headTurn j k = D j * D j * P (Equiv.swap j k) := by
  ext a b
  rw [D, diagonal_mul_diagonal, diagonal_mul]
  simp only [headTurn, P, of_apply, Function.update_apply, Pi.one_apply, Equiv.swap_apply_def]
  by_cases haj : a = j <;> by_cases hak : a = k <;> by_cases hbj : b = j <;> by_cases hbk : b = k <;>
    simp_all
  all_goals first
    | (intro h; subst h; simp_all)
    | (by_cases hab : a = b <;> simp_all [eq_comm])

theorem the_exchange_of_rings_reads_each_ring_off_its_partner (σ : Equiv.Perm (Fin n))
    (v : Fin n → ℂ) (a : Fin n) : (P σ *ᵥ v) a = v (σ a) := by
  simp [P, mulVec, dotProduct]

theorem the_heading_turn_of_two_rings_read_on_their_two_numbers_is_the_round
    (j k : Fin n) (hjk : j ≠ k) (v : Fin n → ℂ) :
    ((headTurn j k *ᵥ v) j, (headTurn j k *ᵥ v) k) = round (v j, v k) ∧
      ∀ a, a ≠ j → a ≠ k → (headTurn j k *ᵥ v) a = v a := by
  have hm : ∀ a, (headTurn j k *ᵥ v) a =
      (D j *ᵥ (D j *ᵥ (P (Equiv.swap j k) *ᵥ v))) a := by
    intro a
    rw [the_heading_turn_is_twice_the_knock_of_one_ring_after_the_exchange_of_the_two, ← mulVec_mulVec,
      ← mulVec_mulVec]
  refine ⟨?_, ?_⟩
  · rw [hm, hm]
    simp only [the_knock_of_one_ring_sends_its_number_to_i_times_it_and_leaves_the_others,
      the_exchange_of_rings_reads_each_ring_off_its_partner, Equiv.swap_apply_left,
      Equiv.swap_apply_right, if_pos, if_neg hjk.symm]
    simp [APFOccupant.StripForm.round, APFOccupant.StripForm.crossOne,
      APFOccupant.StripForm.reenter, ← mul_assoc]
  · intro a haj hak
    rw [hm, the_knock_of_one_ring_sends_its_number_to_i_times_it_and_leaves_the_others, if_neg haj,
      the_knock_of_one_ring_sends_its_number_to_i_times_it_and_leaves_the_others, if_neg haj,
      the_exchange_of_rings_reads_each_ring_off_its_partner, Equiv.swap_apply_of_ne_of_ne haj hak]

theorem the_heading_turn_of_two_rings_sends_the_second_negated_to_the_first_and_the_first_to_the_second
    (j k : Fin n) (hjk : j ≠ k) (v : Fin n → ℂ) (a : Fin n) :
    (headTurn j k *ᵥ v) a = if a = j then -v k else if a = k then v j else v a := by
  obtain ⟨h1, h2⟩ := the_heading_turn_of_two_rings_read_on_their_two_numbers_is_the_round j k hjk v
  simp only [APFOccupant.StripForm.round, APFOccupant.StripForm.crossOne,
    APFOccupant.StripForm.reenter, Prod.mk.injEq] at h1
  by_cases haj : a = j
  · subst haj; rw [if_pos rfl, h1.1]
  · by_cases hak : a = k
    · subst hak; rw [if_neg haj, if_pos rfl, h1.2]
    · rw [if_neg haj, if_neg hak, h2 a haj hak]

theorem a_power_of_the_knock_of_one_ring_is_that_power_of_i_on_that_ring (k : Fin n) (m : ℕ) :
    D k ^ m = diagonal (Function.update 1 k (I ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, D, diagonal_mul_diagonal]
    congr 1
    ext a
    by_cases h : a = k
    · subst h; simp [pow_succ]
    · simp [h]

theorem the_knock_of_one_ring_four_times_is_home (k : Fin n) : D k ^ 4 = 1 := by
  rw [a_power_of_the_knock_of_one_ring_is_that_power_of_i_on_that_ring, Complex.I_pow_four]
  simp

theorem the_knock_of_one_ring_twice_is_the_sign_of_that_ring (k : Fin n) :
    D k ^ 2 = diagonal (Function.update 1 k (-1)) := by
  rw [a_power_of_the_knock_of_one_ring_is_that_power_of_i_on_that_ring, Complex.I_sq]

theorem the_heading_turn_twice_is_the_sign_of_each_of_the_two_rings (j k : Fin n) (hjk : j ≠ k) :
    headTurn j k * headTurn j k = D j ^ 2 * D k ^ 2 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => funext fun a => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    the_knock_of_one_ring_twice_is_the_sign_of_that_ring,
    the_knock_of_one_ring_twice_is_the_sign_of_that_ring, mulVec_diagonal, mulVec_diagonal]
  simp only [the_heading_turn_of_two_rings_sends_the_second_negated_to_the_first_and_the_first_to_the_second
    j k hjk]
  by_cases haj : a = j
  · subst haj; simp [hjk, Ne.symm hjk]
  · by_cases hak : a = k
    · subst hak; simp [haj]
    · simp [haj, hak]

theorem the_heading_turn_is_the_carrying_step_with_numbers_one_and_minus_one (j k : Fin n) :
    headTurn j k = carryStep j k 1 (-1) := by
  ext a b
  simp [headTurn, carryStep]

theorem the_carrying_step_sends_each_of_the_two_rings_to_the_other_times_its_number
    (j k : Fin n) (hjk : j ≠ k) (u w : ℂ) (v : Fin n → ℂ) (a : Fin n) :
    (carryStep j k u w *ᵥ v) a = if a = j then w * v k else if a = k then u * v j else v a := by
  simp only [mulVec, dotProduct, carryStep, of_apply]
  by_cases haj : a = j
  · subst haj; simp [hjk]
  · by_cases hak : a = k
    · subst hak; simp [haj]
    · simp [haj, hak, eq_comm]

theorem a_power_of_i_is_its_power_by_the_remainder_of_four (m : ℕ) : I ^ m = I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem with_the_knocks_a_carrying_step_by_powers_of_i_is_the_heading_turn
    (j k : Fin n) (hjk : j ≠ k) (p q : ℕ) :
    carryStep j k (I ^ p) (I ^ q) = D j ^ (q + 2) * D k ^ p * headTurn j k := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => funext fun a => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    a_power_of_the_knock_of_one_ring_is_that_power_of_i_on_that_ring,
    a_power_of_the_knock_of_one_ring_is_that_power_of_i_on_that_ring, mulVec_diagonal, mulVec_diagonal,
    the_carrying_step_sends_each_of_the_two_rings_to_the_other_times_its_number j k hjk,
    the_heading_turn_of_two_rings_sends_the_second_negated_to_the_first_and_the_first_to_the_second j k hjk]
  by_cases haj : a = j
  · subst haj; simp [hjk, pow_add]
  · by_cases hak : a = k
    · subst hak; simp [haj]
    · simp [haj, hak]

theorem with_the_knocks_the_heading_turn_is_any_carrying_step_by_powers_of_i
    (j k : Fin n) (hjk : j ≠ k) (p q : ℕ) :
    headTurn j k = D j ^ (3 * (q + 2)) * D k ^ (3 * p) * carryStep j k (I ^ p) (I ^ q) := by
  have hj : I ^ (3 * (q + 2)) * I ^ q = -1 := by
    rw [← pow_add, a_power_of_i_is_its_power_by_the_remainder_of_four,
      show (3 * (q + 2) + q) % 4 = 2 by omega, Complex.I_sq]
  have hk : I ^ (3 * p) * I ^ p = 1 := by
    rw [← pow_add, a_power_of_i_is_its_power_by_the_remainder_of_four,
      show (3 * p + p) % 4 = 0 by omega, pow_zero]
  refine Matrix.toLin'.injective (LinearMap.ext fun v => funext fun a => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    a_power_of_the_knock_of_one_ring_is_that_power_of_i_on_that_ring,
    a_power_of_the_knock_of_one_ring_is_that_power_of_i_on_that_ring, mulVec_diagonal, mulVec_diagonal,
    the_carrying_step_sends_each_of_the_two_rings_to_the_other_times_its_number j k hjk,
    the_heading_turn_of_two_rings_sends_the_second_negated_to_the_first_and_the_first_to_the_second j k hjk]
  by_cases haj : a = j
  · subst haj
    simp only [if_pos, Function.update_apply, if_neg hjk, Pi.one_apply, one_mul]
    rw [← mul_assoc, hj, neg_one_mul]
  · by_cases hak : a = k
    · subst hak
      simp only [if_neg haj, if_pos, Function.update_apply, Pi.one_apply]
      rw [one_mul, ← mul_assoc, hk, one_mul]
    · simp [haj, hak]

theorem a_carrying_step_twice_multiplies_each_of_the_two_rings_by_the_product_of_its_numbers
    (j k : Fin n) (hjk : j ≠ k) (u w : ℂ) :
    carryStep j k u w * carryStep j k u w =
      diagonal (Function.update (Function.update 1 j (u * w)) k (u * w)) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => funext fun a => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, mulVec_diagonal]
  simp only [the_carrying_step_sends_each_of_the_two_rings_to_the_other_times_its_number j k hjk]
  by_cases haj : a = j
  · subst haj; simp [hjk, Ne.symm hjk]; ring
  · by_cases hak : a = k
    · subst hak; simp [haj]; ring
    · simp [haj, hak]
theorem a_carrying_step_twice_is_the_sign_of_each_of_the_two_rings_exactly_when_its_numbers_multiply_to_minus_one
    (j k : Fin n) (hjk : j ≠ k) (u w : ℂ) :
    carryStep j k u w * carryStep j k u w = D j ^ 2 * D k ^ 2 ↔ u * w = -1 := by
  rw [a_carrying_step_twice_multiplies_each_of_the_two_rings_by_the_product_of_its_numbers j k hjk,
    the_knock_of_one_ring_twice_is_the_sign_of_that_ring,
    the_knock_of_one_ring_twice_is_the_sign_of_that_ring, diagonal_mul_diagonal]
  constructor
  · intro h
    have := congrFun (diagonal_injective h) k
    simpa [Function.update_apply, hjk.symm] using this
  · intro h
    rw [h]
    congr 1
    ext a
    by_cases haj : a = j
    · subst haj; simp [hjk]
    · by_cases hak : a = k
      · subst hak; simp [haj]
      · simp [haj, hak]

theorem the_round_on_two_rings_is_the_round_on_their_first_outputs_with_the_round_on_their_second_outputs
    (x : ℂ × ℂ) : roundOnSecondOutputs (roundOnFirstOutputs x) = round x ∧
      roundOnFirstOutputs (roundOnSecondOutputs x) = round x := by
  obtain ⟨z, w⟩ := x
  simp only [roundOnFirstOutputs, roundOnSecondOutputs, APFOccupant.StripForm.round,
    APFOccupant.StripForm.crossOne, APFOccupant.StripForm.reenter]
  refine ⟨?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp

theorem the_round_on_two_rings_respects_the_common_knock (x : ℂ × ℂ) :
    round (commonKnock x) = commonKnock (round x) := by
  obtain ⟨z, w⟩ := x
  simp [commonKnock, APFOccupant.StripForm.round, APFOccupant.StripForm.crossOne,
    APFOccupant.StripForm.reenter]

theorem the_round_on_the_first_outputs_alone_does_not_respect_the_common_knock :
    roundOnFirstOutputs (commonKnock (1, 0)) ≠ commonKnock (roundOnFirstOutputs (1, 0)) := by
  intro h
  have := congrArg (fun x : ℂ × ℂ => x.2.im) h
  simp [roundOnFirstOutputs, commonKnock] at this

theorem the_round_on_the_second_outputs_alone_does_not_respect_the_common_knock :
    roundOnSecondOutputs (commonKnock (1, 0)) ≠ commonKnock (roundOnSecondOutputs (1, 0)) := by
  intro h
  have := congrArg (fun x : ℂ × ℂ => x.1.im) h
  simp [roundOnSecondOutputs, commonKnock] at this

theorem every_move_the_knocks_generate_keeps_each_rings_number_on_its_ring
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M ∈ Algebra.adjoin ℝ (Set.range (D (n := n)))) :
    ∃ d : Fin n → ℂ, M = diagonal d := by
  induction hM using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨_, rfl⟩
  | algebraMap r =>
    exact ⟨fun _ => (r : ℂ), by
      rw [Algebra.algebraMap_eq_smul_one]
      ext a b
      by_cases hab : a = b
      · subst hab; simp [Complex.real_smul]
      · simp [hab]⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, rfl⟩ := hx; obtain ⟨e, rfl⟩ := hy
    exact ⟨d + e, diagonal_add d e⟩
  | mul x y _ _ hx hy =>
    obtain ⟨d, rfl⟩ := hx; obtain ⟨e, rfl⟩ := hy
    exact ⟨d * e, diagonal_mul_diagonal d e⟩

theorem the_heading_turn_of_two_rings_is_not_among_the_moves_the_knocks_generate
    (j k : Fin n) (hjk : j ≠ k) :
    headTurn j k ∉ Algebra.adjoin ℝ (Set.range (D (n := n))) := by
  intro h
  obtain ⟨d, hd⟩ := every_move_the_knocks_generate_keeps_each_rings_number_on_its_ring _ h
  have := congrFun (congrFun hd j) k
  simp [headTurn, diagonal_apply_ne _ hjk] at this
