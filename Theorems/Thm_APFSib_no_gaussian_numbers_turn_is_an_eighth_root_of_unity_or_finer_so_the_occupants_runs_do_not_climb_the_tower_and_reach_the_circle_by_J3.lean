/-
APF Foundation Ledger — theorem node (Sib, counting pass 5, 2026-12-11; not gated, not reviewed)
name: APFSib_no_gaussian_numbers_turn_is_an_eighth_root_of_unity_or_finer_so_the_occupants_runs_do_not_climb_the_tower_and_reach_the_circle_by_J3
title: No Gaussian number's turn is an eighth root of unity or finer, so the occupant's runs do not climb the tower and reach the circle by J3
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 08:20 ("Proceed"), to this seat's item 3 of 08:13: the occupant's runs do not
 climb the tower. Built on the master's turnOf (row 550's definition file) and counting pass 2. A run's number is a
 Gaussian number (the master's runNum).
status: PROVED (standard axioms). Of any nonzero Gaussian number.
statement: (0) An integer square is eight times an integer square only for nought (from the irrationality of the
 square root of two). (1) No Gaussian number's turn has fourth power minus one. (2) If a power of two of a Gaussian
 number's turn is one, its fourth power is one: no such turn is an eighth root of unity or finer.
note: What it says of the circle. The tower of counting pass 3 reaches its dense turns through the 2 to the k-th roots;
 a run's number is Gaussian, so a run's turn is never one of them past the fourth. The occupant's dense turns (row
 550) come from J3, a link whose number never comes back, an irrational angle. So the tower and the occupant reach
 the circle by two different routes, and J3 stays in the count for the circle's end.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_call_29_by_theorem_every_turn_is_a_rotation_and_the_two_senses_of_the_counters_forced_quarter_turn_are_the_turns_of_one_plus_and_one_minus_i
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace APFSib.TurnFromCounting

open APFOccupant.Crossings Complex

lemma no_square_eight_times_a_square (x y : ℤ) (h : x ^ 2 = 8 * y ^ 2) : y = 0 := by
  by_contra hy
  set q : ℚ := x / (2 * y)
  have hq : q ^ 2 = 2 := by
    have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
    have h' : (x : ℚ) ^ 2 = 8 * (y : ℚ) ^ 2 := by exact_mod_cast h
    simp only [q]; field_simp; linarith
  apply irrational_sqrt_two
  refine ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast hq

/-- **1. No Gaussian number's turn has fourth power minus one.** -/
theorem no_turn_of_a_gaussian_number_has_fourth_power_minus_one (z : GaussianInt) (hz : (z : ℂ) ≠ 0) :
    ((turnOf z : Circle) : ℂ) ^ 4 ≠ -1 := by
  intro h
  rw [turnOf_eq z hz] at h
  have hc : (starRingEnd ℂ) (z : ℂ) ≠ 0 := by rwa [map_ne_zero]
  rw [div_pow, div_eq_iff (pow_ne_zero 4 hc)] at h
  rw [GaussianInt.toComplex_def] at h hz
  set a : ℤ := z.re
  set b : ℤ := z.im
  have hre := congrArg Complex.re h
  simp only [map_add, map_mul, map_intCast, conj_I] at hre
  have key : (a : ℝ) ^ 4 - 6 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 + (b : ℝ) ^ 4 = 0 := by
    have e1 : (((a : ℂ) + (b : ℂ) * I) ^ 4).re = (a : ℝ) ^ 4 - 6 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 + (b : ℝ) ^ 4 := by
      simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
    have e2 : (-1 * ((a : ℂ) + (b : ℂ) * -I) ^ 4).re =
        -((a : ℝ) ^ 4 - 6 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 + (b : ℝ) ^ 4) := by
      simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
    rw [e1, e2] at hre; linarith
  have keyZ : (a ^ 2 - 3 * b ^ 2) ^ 2 = 8 * (b ^ 2) ^ 2 := by
    have : (a : ℝ) ^ 4 - 6 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 + (b : ℝ) ^ 4 = ((a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 : ℤ) : ℝ) := by
      push_cast; ring
    rw [this] at key
    have k2 : a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 = 0 := by exact_mod_cast key
    linarith [k2]
  have hb2 := no_square_eight_times_a_square _ _ keyZ
  have hb : b = 0 := by simpa using hb2
  have ha : a = 0 := by
    rw [hb] at keyZ; simp at keyZ; exact keyZ
  apply hz; rw [ha, hb]; simp

lemma turnOf_sq (z : GaussianInt) (hz : (z : ℂ) ≠ 0) :
    ((turnOf (z ^ 2) : Circle) : ℂ) = ((turnOf z : Circle) : ℂ) ^ 2 := by
  have hz2 : ((z ^ 2 : GaussianInt) : ℂ) ≠ 0 := by rw [map_pow]; exact pow_ne_zero 2 hz
  rw [turnOf_eq _ hz2, turnOf_eq _ hz, map_pow, map_pow, div_pow]

/-- **2. No Gaussian number's turn is an eighth root of unity or finer:** if a power of two of it is one, its
fourth power is one. -/
theorem no_turn_of_a_gaussian_number_is_an_eighth_root_or_finer (n : ℕ) :
    ∀ z : GaussianInt, (z : ℂ) ≠ 0 → ((turnOf z : Circle) : ℂ) ^ (2 ^ n) = 1 →
      ((turnOf z : Circle) : ℂ) ^ 4 = 1 := by
  induction n with
  | zero => intro z _ h; simp at h; rw [h, one_pow]
  | succ n ih =>
    intro z hz h
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [show (4 : ℕ) = 2 ^ (0 + 1) * 2 by norm_num, pow_mul, h, one_pow]
      · simpa using h
    · have hz2 : ((z ^ 2 : GaussianInt) : ℂ) ≠ 0 := by rw [map_pow]; exact pow_ne_zero 2 hz
      have h2 : ((turnOf (z ^ 2) : Circle) : ℂ) ^ (2 ^ n) = 1 := by
        rw [turnOf_sq z hz, ← pow_mul, ← pow_succ']; exact h
      have h8 := ih (z ^ 2) hz2 h2
      rw [turnOf_sq z hz, ← pow_mul] at h8
      set w := ((turnOf z : Circle) : ℂ)
      have hsq : (w ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact h8
      rw [sq] at hsq
      rcases mul_self_eq_one_iff.mp hsq with hh | hh
      · exact hh
      · exact absurd hh (no_turn_of_a_gaussian_number_has_fourth_power_minus_one z hz)

end APFSib.TurnFromCounting
