/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-16; not gated, not reviewed)
name: APFBuilder_the_carried_rings_n_flavours_are_distinct_and_carry_the_whole_state_and_each_flavours_least_half_gap_is_its_half_angles_distance_from_the_nearest_multiple_of_pi
title: The carried ring's n flavours are distinct and carry the whole state, and each flavour's least half gap is its
 half angle's distance from the nearest multiple of pi
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-16 16:23 Pacific: "Yes", to: "Should I prove those two
 numerical links in Lean next, so the mass claim is fully proved?" The two links are the ones row 2229 left to
 carried_ring_check.py: that the n flavours are distinct and together carry the whole state, and that a flavour's mass
 is its half angle's distance from the nearest multiple of pi. Row 2229 (APFBuilder.CarriedRing), statements 6 to 9.
status: RESEARCH. No definition is added. A flavour's walk at momentum k is its coin of half angle theta/2 (row
 2229, statement 7, with the common phase exp(theta i/2) taken off, which moves both levels alike and leaves the gap
 as it is) after the hand shift diag(exp(k i), exp(-k i)). Its two levels are the roots of the step's characteristic
 polynomial. The flavour's mass is read as half the least gap between its two levels over all momenta, as in
 carried_ring_check.py and the 15:39 NOTE; that reading of "mass" is the usual one for a Dirac walk and is not itself
 derived here.
statement: 1. For n above nought and every j, exp((1+4j) pi i/(2n)) is an n-th root of i. 2. For j below n these n
 flavours are distinct. 3. Every n-th root of i is one of them. 4. Their readings carry the whole state: the n by n
 table of the j-th flavour's k-th power has nonzero determinant, so a state of n complex ring numbers is fixed by its n
 readings and every list of readings comes from one state. 5. A flavour reads a Gaussian state of the n rings as the
 sum over the rings of each ring's number times the flavour's power. 6. For a two by two step and a level z, the
 determinant of the step less z is z^2 - trace z + det. 7. One flavour's step at momentum k has trace 2 cos(theta/2)
 cos k and determinant 1. 8. So exp(w i) is a level of it exactly when cos w = cos(theta/2) cos k. 9. The half gap
 arccos(cos(theta/2) cos k) is at least arccos |cos(theta/2)| at every momentum, and that value is reached (at k = 0
 or k = pi). 10. arccos |cos x| is the distance of x from a multiple m pi whenever that distance is at most pi/2.
 11. So every flavour's mass is at least pi/(4n). 12. The flavour at theta = pi/(2n) has mass exactly pi/(4n).
note: What sets n is open, and the odd-multiple tower does not match the observed generations. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_the_n_rings_carried_with_the_occupant_make_a_step_whose_nth_power_is_the_knock_the_coin_comes_back_after_4n_and_each_flavours_half_angle_is_an_odd_multiple_of_pi_over_4n
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false

open Polynomial

namespace APFBuilder.CarriedRingFlavours

/-- **1. The j-th flavour is an n-th root of i.** -/
theorem the_jth_flavour_is_an_nth_root_of_i (n : ℕ) (hn : n ≠ 0) (j : ℕ) :
    Complex.exp ((((1 + 4 * j) * Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I) ^ n = Complex.I := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← Complex.exp_nat_mul]
  have e : (n : ℂ) * ((((1 + 4 * j) * Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + (j : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

/-- **2. The n flavours are distinct.** -/
theorem the_n_flavours_are_distinct (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (fun j : Fin n =>
      Complex.exp ((((1 + 4 * (j : ℕ)) * Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I)) := by
  intro a b hab
  simp only at hab
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h2 : ((((1 + 4 * ((a : ℕ) : ℝ)) * Real.pi / (2 * n) - (1 + 4 * ((b : ℕ) : ℝ)) * Real.pi / (2 * n)
      - k * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast at hk ⊢
    linear_combination hk
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have h4 := Complex.ofReal_eq_zero.mp h3
    have h5 : (4 * (((a : ℕ) : ℝ) - (b : ℕ)) - 4 * n * k) * (Real.pi / (2 * n)) = 0 := by
      rw [← h4]
      field_simp
      ring
    rcases mul_eq_zero.mp h5 with h6 | h6
    · have hz : ((a : ℕ) : ℤ) - (b : ℕ) = (n : ℤ) * k := by
        have h7 : ((a : ℕ) : ℝ) - (b : ℕ) = (n : ℝ) * k := by linarith
        exact_mod_cast h7
      have ha := a.isLt
      have hb := b.isLt
      have hn0 : (0 : ℤ) ≤ n := by positivity
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with h | h | h
        · have : (n : ℤ) * k ≤ -n := by nlinarith
          omega
        · exact h
        · have : (n : ℤ) * k ≥ n := by nlinarith
          omega
      rw [hk0, mul_zero, sub_eq_zero] at hz
      exact Fin.ext (by exact_mod_cast hz)
    · exfalso
      have : Real.pi / (2 * n) ≠ 0 := div_ne_zero Real.pi_ne_zero (mul_ne_zero (by norm_num) hnr)
      exact this h6
  · exact absurd h3 Complex.I_ne_zero

/-- **3. Every n-th root of i is one of the n flavours.** -/
theorem every_nth_root_of_i_is_one_of_the_n_flavours (n : ℕ) (hn : n ≠ 0) (ζ : ℂ)
    (h : ζ ^ n = Complex.I) :
    ∃ j : Fin n, ζ = Complex.exp ((((1 + 4 * (j : ℕ)) * Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I) := by
  have hp : (X ^ n - C Complex.I : ℂ[X]) ≠ 0 := (monic_X_pow_sub_C _ hn).ne_zero
  have hf := the_n_flavours_are_distinct n hn
  have hroot : ∀ z : ℂ, z ^ n = Complex.I → z ∈ (X ^ n - C Complex.I : ℂ[X]).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    simp [hz]
  have hsub : Finset.image (fun j : Fin n =>
      Complex.exp ((((1 + 4 * (j : ℕ)) * Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I)) Finset.univ ⊆
      (X ^ n - C Complex.I : ℂ[X]).roots.toFinset := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact hroot _ (the_jth_flavour_is_an_nth_root_of_i n hn j)
  have hcard : (X ^ n - C Complex.I : ℂ[X]).roots.toFinset.card ≤ (Finset.image (fun j : Fin n =>
      Complex.exp ((((1 + 4 * (j : ℕ)) * Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I)) Finset.univ).card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    calc (X ^ n - C Complex.I : ℂ[X]).roots.toFinset.card
        ≤ Multiset.card (X ^ n - C Complex.I : ℂ[X]).roots := Multiset.toFinset_card_le _
      _ ≤ (X ^ n - C Complex.I : ℂ[X]).natDegree := card_roots' _
      _ = n := natDegree_X_pow_sub_C
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hz := hroot ζ h
  rw [← heq] at hz
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz
  exact ⟨j, hj.symm⟩

/-- **4. The flavours' readings carry the whole state.** The table of the j-th flavour's k-th power has nonzero
determinant. -/
theorem the_flavour_readings_carry_the_whole_state (n : ℕ) (hn : n ≠ 0) :
    (Matrix.of (fun j k : Fin n =>
      Complex.exp ((((1 + 4 * (j : ℕ)) * Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I) ^ (k : ℕ))).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  apply hv
  have hp : (∑ k : Fin n, C (v k) * X ^ (k : ℕ) : ℂ[X]) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (the_n_flavours_are_distinct n hn)
    · intro j
      have hj := congrFun hMv j
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [eval_finsetSum]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      rw [← hj]
      apply Finset.sum_congr rfl
      intro k _
      ring
    · rw [Fintype.card_fin]
      calc (∑ k : Fin n, C (v k) * X ^ (k : ℕ) : ℂ[X]).natDegree ≤ n - 1 :=
            natDegree_sum_le_of_forall_le _ _
              (fun (k : Fin n) _ => (natDegree_C_mul_X_pow_le _ _).trans (by have := k.isLt; omega))
        _ < n := by omega
  funext k
  have hk := congrArg (fun p : ℂ[X] => p.coeff (k : ℕ)) hp
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hk
  rw [Finset.sum_eq_single k] at hk
  · simpa using hk
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- **5. A flavour reads a Gaussian state of the n rings as the sum over the rings.** -/
theorem a_flavour_reads_a_gaussian_state_of_the_n_rings_as_the_sum_over_the_rings (n : ℕ) (ζ : ℂ)
    (φ : AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt)) →+* ℂ)
    (hroot : φ (AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt))) = ζ)
    (hof : ∀ g : GaussianInt, φ (AdjoinRoot.of (X ^ n - C (⟨0, 1⟩ : GaussianInt)) g) = GaussianInt.toComplex g)
    (g : Fin n → GaussianInt) :
    φ (∑ k : Fin n, AdjoinRoot.of (X ^ n - C (⟨0, 1⟩ : GaussianInt)) (g k) *
        AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt)) ^ (k : ℕ)) =
      ∑ k : Fin n, GaussianInt.toComplex (g k) * ζ ^ (k : ℕ) := by
  simp [map_sum, map_mul, map_pow, hroot, hof]

/-- **6. The determinant of a two by two step less a level z.** -/
theorem the_determinant_of_a_two_by_two_less_a_level (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    (A - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = z ^ 2 - A.trace * z + A.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp
  ring

/-- **7. One flavour's step at momentum k: trace 2 cos(theta/2) cos k, determinant 1.** -/
theorem one_flavours_step_at_momentum_k_has_trace_twice_cos_half_angle_cos_k_and_determinant_one
    (θ k : ℝ) :
    (!![Complex.exp (k * Complex.I), 0; 0, Complex.exp (-k * Complex.I)] *
        !![(Real.cos (θ / 2) : ℂ), -Complex.I * Real.sin (θ / 2);
           -Complex.I * Real.sin (θ / 2), (Real.cos (θ / 2) : ℂ)]).trace =
      2 * Real.cos (θ / 2) * Real.cos k ∧
    (!![Complex.exp (k * Complex.I), 0; 0, Complex.exp (-k * Complex.I)] *
        !![(Real.cos (θ / 2) : ℂ), -Complex.I * Real.sin (θ / 2);
           -Complex.I * Real.sin (θ / 2), (Real.cos (θ / 2) : ℂ)]).det = 1 := by
  have hab : Complex.exp (k * Complex.I) * Complex.exp (-k * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  have hsc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rw [Matrix.mul_fin_two]
  constructor
  · rw [Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [Complex.ofReal_cos k, Complex.cos]
    ring
  · rw [Matrix.det_fin_two_of]
    linear_combination (Real.cos (θ / 2) : ℂ) ^ 2 * hab + (Real.sin (θ / 2) : ℂ) ^ 2 * hab + hsc -
      (Complex.exp (k * Complex.I) * Complex.exp (-k * Complex.I)) * (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

/-- **8. exp(w i) is a level exactly when cos w = cos(theta/2) cos k.** -/
theorem a_level_exp_w_i_of_one_flavour_at_momentum_k_is_had_exactly_when_cos_w_is_cos_half_angle_cos_k
    (θ k w : ℝ) :
    (!![Complex.exp (k * Complex.I), 0; 0, Complex.exp (-k * Complex.I)] *
        !![(Real.cos (θ / 2) : ℂ), -Complex.I * Real.sin (θ / 2);
           -Complex.I * Real.sin (θ / 2), (Real.cos (θ / 2) : ℂ)] -
        Complex.exp (w * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ↔
      Real.cos w = Real.cos (θ / 2) * Real.cos k := by
  obtain ⟨htr, hdet⟩ := one_flavours_step_at_momentum_k_has_trace_twice_cos_half_angle_cos_k_and_determinant_one θ k
  rw [the_determinant_of_a_two_by_two_less_a_level, htr, hdet]
  have hw : Complex.exp (w * Complex.I) * Complex.exp (-w * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  have hcw : ((Real.cos w : ℝ) : ℂ) = (Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  have e : Complex.exp (w * Complex.I) ^ 2 - 2 * (Real.cos (θ / 2) : ℂ) * (Real.cos k : ℂ) *
      Complex.exp (w * Complex.I) + 1 =
      2 * Complex.exp (w * Complex.I) * (((Real.cos w - Real.cos (θ / 2) * Real.cos k : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, hcw]
    linear_combination -hw
  rw [e]
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · norm_num at h2
      · exact absurd h2 (Complex.exp_ne_zero _)
    · have := Complex.ofReal_eq_zero.mp h1
      linarith
  · intro h0
    rw [h0, sub_self, Complex.ofReal_zero, mul_zero]

/-- **9. The half gap at every momentum is at least arccos |cos(theta/2)|, and that value is reached.** -/
theorem the_half_gap_at_every_momentum_is_at_least_arccos_of_the_size_of_cos_half_angle_and_is_reached
    (θ : ℝ) :
    (∀ k : ℝ, Real.arccos |Real.cos (θ / 2)| ≤ Real.arccos (Real.cos (θ / 2) * Real.cos k)) ∧
    ∃ k : ℝ, Real.cos (θ / 2) * Real.cos k = |Real.cos (θ / 2)| := by
  constructor
  · intro k
    apply Real.arccos_le_arccos
    calc Real.cos (θ / 2) * Real.cos k ≤ |Real.cos (θ / 2) * Real.cos k| := le_abs_self _
      _ = |Real.cos (θ / 2)| * |Real.cos k| := abs_mul _ _
      _ ≤ |Real.cos (θ / 2)| * 1 := by
          apply mul_le_mul_of_nonneg_left (Real.abs_cos_le_one k) (abs_nonneg _)
      _ = |Real.cos (θ / 2)| := mul_one _
  · rcases le_or_gt 0 (Real.cos (θ / 2)) with h | h
    · exact ⟨0, by rw [Real.cos_zero, mul_one, abs_of_nonneg h]⟩
    · exact ⟨Real.pi, by rw [Real.cos_pi, mul_neg_one, abs_of_neg h]⟩

/-- **10. arccos |cos x| is the distance of x from a multiple of pi, when that distance is at most pi/2.** -/
theorem arccos_of_the_size_of_cos_x_is_the_distance_of_x_from_a_multiple_of_pi (x : ℝ) (m : ℤ)
    (h : |x - m * Real.pi| ≤ Real.pi / 2) :
    Real.arccos |Real.cos x| = |x - m * Real.pi| := by
  have hx : x = (x - m * Real.pi) + m * Real.pi := by ring
  have hc : |Real.cos x| = Real.cos |x - m * Real.pi| := by
    rw [Real.cos_abs]
    conv_lhs => rw [hx]
    rw [Real.cos_add, Real.cos_int_mul_pi, Real.sin_int_mul_pi, mul_zero, sub_zero, abs_mul,
      abs_neg_one_zpow, mul_one, abs_of_nonneg]
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [abs_le.mp h]
  rw [hc, Real.arccos_cos (abs_nonneg _) (by linarith [Real.pi_pos])]

/-- **11. Every flavour's mass is at least pi/(4n).** -/
theorem every_flavours_mass_is_at_least_pi_over_4n (n : ℕ) (hn : n ≠ 0) (θ : ℝ)
    (h : Complex.exp (θ * Complex.I) ^ n = Complex.I) :
    Real.pi / (4 * n) ≤ Real.arccos |Real.cos (θ / 2)| := by
  obtain ⟨k, hk⟩ := APFBuilder.CarriedRing.each_flavours_half_angle_is_an_odd_multiple_of_pi_over_4n n hn θ h
  have hround : |θ / 2 - (round (θ / 2 / Real.pi) : ℤ) * Real.pi| ≤ Real.pi / 2 := by
    have e : θ / 2 - (round (θ / 2 / Real.pi) : ℤ) * Real.pi =
        Real.pi * (θ / 2 / Real.pi - round (θ / 2 / Real.pi)) := by
      field_simp
    rw [e, abs_mul, abs_of_pos Real.pi_pos]
    have := abs_sub_round (θ / 2 / Real.pi)
    nlinarith [Real.pi_pos]
  rw [arccos_of_the_size_of_cos_x_is_the_distance_of_x_from_a_multiple_of_pi _ _ hround, hk]
  exact APFBuilder.CarriedRing.an_odd_multiple_of_pi_over_4n_stays_at_least_pi_over_4n_from_every_multiple_of_pi
    n hn k _

/-- **12. The flavour at theta = pi/(2n) has mass exactly pi/(4n).** -/
theorem the_flavour_at_theta_pi_over_2n_has_mass_exactly_pi_over_4n (n : ℕ) (hn : n ≠ 0) :
    Real.arccos |Real.cos ((Real.pi / (2 * n)) / 2)| = Real.pi / (4 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have e : (Real.pi / (2 * n)) / 2 = Real.pi / (4 * n) := by
    field_simp
    ring
  have h0 : (0 : ℝ) ≤ Real.pi / (4 * n) := by positivity
  have h1 : Real.pi / (4 * n) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have := arccos_of_the_size_of_cos_x_is_the_distance_of_x_from_a_multiple_of_pi (Real.pi / (4 * n)) 0
    (by simpa [abs_of_nonneg h0] using h1)
  rw [e, this]
  simp [abs_of_nonneg h0]

end APFBuilder.CarriedRingFlavours
