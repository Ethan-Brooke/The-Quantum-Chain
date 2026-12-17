/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-16; not gated, not reviewed)
name: APFBuilder_the_carried_rings_flavour_masses_are_odd_multiples_of_the_lightest_the_next_is_three_times_it_and_the_coins_return_period_is_the_lightest_flavours_beat_period
title: The carried ring's flavour masses are odd multiples of the lightest; the next is three times it; and the coin's
 return period is the lightest flavour's beat period
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-16 16:36 Pacific: "yes", to: "Should I work next on what
 could set n, the number of rings the occupant carries?" Rows 2229 and 2230 (APFBuilder.CarriedRing and
 APFBuilder.CarriedRingFlavours).
status: RESEARCH. No definition is added. A flavour's mass is read as half the least gap between its two levels, as in
 row 2230.
statement: 1. Every flavour's mass is q pi/(4n) for a positive odd integer q. 2. For n of two or more, the flavour
 j = n - 1 has mass exactly 3 pi/(4n). 3. No flavour has a mass strictly between pi/(4n) and 3 pi/(4n). 4. At rest,
 the lightest flavour's two levels are exp(i pi/(4n)) and exp(-i pi/(4n)), up to the common phase, and 4n times their
 gap is 2 pi: the coin's return period 4n (row 2229) is the beat period of those two levels, so n counts the
 occupant's own clock in ticks and is the lightest mass in other units.
note: So n is not a parameter beside the mass: fixing n is fixing the mass. Statements 2 and 3 say an occupant of n
 rings carries, beside its lightest flavour, one at exactly three times it and nothing between. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_the_carried_rings_n_flavours_are_distinct_and_carry_the_whole_state_and_each_flavours_least_half_gap_is_its_half_angles_distance_from_the_nearest_multiple_of_pi

set_option autoImplicit false

namespace APFBuilder.CarriedRingTower

/-- **1. Every flavour's mass is an odd multiple of pi/(4n).** -/
theorem every_flavours_mass_is_an_odd_multiple_of_pi_over_4n (n : ℕ) (hn : n ≠ 0) (θ : ℝ)
    (h : Complex.exp (θ * Complex.I) ^ n = Complex.I) :
    ∃ q : ℤ, Odd q ∧ 0 < q ∧ Real.arccos |Real.cos (θ / 2)| = q * Real.pi / (4 * n) := by
  obtain ⟨k, hk⟩ := APFBuilder.CarriedRing.each_flavours_half_angle_is_an_odd_multiple_of_pi_over_4n n hn θ h
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = round (θ / 2 / Real.pi) := ⟨_, rfl⟩
  have hround : |θ / 2 - (m : ℝ) * Real.pi| ≤ Real.pi / 2 := by
    have e : θ / 2 - (m : ℝ) * Real.pi = Real.pi * (θ / 2 / Real.pi - round (θ / 2 / Real.pi)) := by
      rw [hm]
      field_simp
    rw [e, abs_mul, abs_of_pos Real.pi_pos]
    have := abs_sub_round (θ / 2 / Real.pi)
    nlinarith [Real.pi_pos]
  rw [APFBuilder.CarriedRingFlavours.arccos_of_the_size_of_cos_x_is_the_distance_of_x_from_a_multiple_of_pi
    _ _ hround, hk]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hne : (4 * k + 1 - 4 * ((n : ℤ) * m) : ℤ) ≠ 0 := by
    generalize (n : ℤ) * m = t
    omega
  refine ⟨|4 * k + 1 - 4 * ((n : ℤ) * m)|, ?_, abs_pos.mpr hne, ?_⟩
  · rw [odd_abs]
    exact ⟨2 * k - 2 * ((n : ℤ) * m), by ring⟩
  · have e : (4 * k + 1) * Real.pi / (4 * n) - (m : ℝ) * Real.pi =
        ((4 * k + 1 - 4 * ((n : ℤ) * m) : ℤ) : ℝ) * (Real.pi / (4 * n)) := by
      push_cast
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (4 * n)), Int.cast_abs]
    ring

/-- **2. For n of two or more, the flavour j = n - 1 has mass exactly 3 pi/(4n).** -/
theorem for_two_rings_or_more_the_flavour_j_equal_n_minus_one_has_mass_exactly_three_pi_over_4n
    (n : ℕ) (hn : 2 ≤ n) :
    Complex.exp ((((1 + 4 * ((n - 1 : ℕ) : ℝ)) * Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I) ^ n = Complex.I ∧
      Real.arccos |Real.cos (((1 + 4 * ((n - 1 : ℕ) : ℝ)) * Real.pi / (2 * n)) / 2)| =
        3 * Real.pi / (4 * n) := by
  have hn0 : n ≠ 0 := by omega
  refine ⟨APFBuilder.CarriedRingFlavours.the_jth_flavour_is_an_nth_root_of_i n hn0 (n - 1), ?_⟩
  have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have e : ((1 + 4 * ((n - 1 : ℕ) : ℝ)) * Real.pi / (2 * n)) / 2 - ((1 : ℤ) : ℝ) * Real.pi =
      -(3 * Real.pi / (4 * n)) := by
    rw [hc]
    field_simp
    ring
  have hle : |((1 + 4 * ((n - 1 : ℕ) : ℝ)) * Real.pi / (2 * n)) / 2 - ((1 : ℤ) : ℝ) * Real.pi| ≤
      Real.pi / 2 := by
    rw [e, abs_neg, abs_of_pos (by positivity : 0 < 3 * Real.pi / (4 * n))]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  rw [APFBuilder.CarriedRingFlavours.arccos_of_the_size_of_cos_x_is_the_distance_of_x_from_a_multiple_of_pi
    _ _ hle, e, abs_neg, abs_of_pos (by positivity : 0 < 3 * Real.pi / (4 * n))]

/-- **3. No flavour has a mass strictly between pi/(4n) and 3 pi/(4n).** -/
theorem no_flavour_has_mass_strictly_between_pi_over_4n_and_three_times_it (n : ℕ) (hn : n ≠ 0) (θ : ℝ)
    (h : Complex.exp (θ * Complex.I) ^ n = Complex.I) :
    ¬ (Real.pi / (4 * n) < Real.arccos |Real.cos (θ / 2)| ∧
      Real.arccos |Real.cos (θ / 2)| < 3 * Real.pi / (4 * n)) := by
  obtain ⟨q, ⟨r, hr⟩, _, hq⟩ := every_flavours_mass_is_an_odd_multiple_of_pi_over_4n n hn θ h
  rintro ⟨h1, h2⟩
  rw [hq] at h1 h2
  have hc : (0 : ℝ) < 4 * n := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    linarith
  rw [div_lt_div_iff_of_pos_right hc] at h1 h2
  have h1' : (1 : ℝ) < q := by nlinarith [Real.pi_pos]
  have h2' : (q : ℝ) < 3 := by nlinarith [Real.pi_pos]
  have h1'' : (1 : ℤ) < q := by exact_mod_cast h1'
  have h2'' : q < (3 : ℤ) := by exact_mod_cast h2'
  omega

/-- **4. The coin's return period 4n is the beat period of the lightest flavour's two levels at rest.** -/
theorem the_coins_return_period_4n_is_the_beat_period_of_the_lightest_flavours_two_levels_at_rest
    (n : ℕ) (hn : n ≠ 0) :
    Real.cos (Real.pi / (4 * n)) = Real.cos ((Real.pi / (2 * n)) / 2) * Real.cos 0 ∧
      Real.cos (-(Real.pi / (4 * n))) = Real.cos ((Real.pi / (2 * n)) / 2) * Real.cos 0 ∧
      (4 * n : ℝ) * (Real.pi / (4 * n) - -(Real.pi / (4 * n))) = 2 * Real.pi := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have e : (Real.pi / (2 * n)) / 2 = Real.pi / (4 * n) := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e, Real.cos_zero, mul_one]
  · rw [Real.cos_neg, e, Real.cos_zero, mul_one]
  · field_simp
    ring

end APFBuilder.CarriedRingTower
