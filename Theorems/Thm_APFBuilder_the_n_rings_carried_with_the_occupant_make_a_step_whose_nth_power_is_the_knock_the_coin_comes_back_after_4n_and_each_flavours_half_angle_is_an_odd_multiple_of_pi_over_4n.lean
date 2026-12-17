/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-16; not gated, not reviewed)
name: APFBuilder_the_n_rings_carried_with_the_occupant_make_a_step_whose_nth_power_is_the_knock_the_coin_comes_back_after_4n_and_each_flavours_half_angle_is_an_odd_multiple_of_pi_over_4n
title: The n rings carried with the occupant make a step whose n-th power is the knock. The coin comes back after 4n,
 and each flavour's half angle is an odd multiple of pi over 4n
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-16 15:35 Pacific: "Yes", to testing whether record 214's
 recovery wipes out the per-round record leak; and 16:05: "Both", to typing the carried-ring result and carrying
 Sib's 534 to 538. The builder's NOTE of 15:39 (carry the field with the particle; recovery_check.py and
 carried_ring_check.py, zip 45db93e4). Record 141 (call 8): a ring's number is Gaussian. Record 144: the occupant
 re-enters one ring alone. Record 214: a held occupant, disturbed, is held again some finite time later. Rows 2220,
 2221 and 2222.
status: RESEARCH. No definition is added. The n rings are read as the Gaussian whole numbers with a root of
 X^n - i adjoined: ring j holds the coefficient of the root's j-th power, the step is multiplication by the root, so
 it passes each ring's number on and brings the last round to the first with one knock. The script knocks ring 0 as
 it is left and this file knocks the number coming round; the two differ by a relabelling of the rings. The coin is
 written in the two sides of the hand exchange (P+ and P-): it leaves the plus side and turns the minus side by the
 step, which is V = P+ (x) 1 + P- (x) S.
statement: 1. The step done n times is the knock, i. 2. For n above nought the n rings are a basis (the powers of the
 root below n), and the step takes the last ring round to the first with one knock. 3. The knock comes back exactly
 when 4 divides the count. 4. The step done 4n times is nothing, and for n above nought it comes back exactly when 4n
 divides the count. 5. The coin done m times turns the minus side by the step done m times; done 2n times it is the
 hand exchange (minus side reversed); done 4n times it is nothing. 6. Each n-th root of i in the complex numbers reads
 the carried rings as one flavour: a ring map sending the root to it and each Gaussian number to itself. 7. A flavour
 with phase exp(theta i) has the coin (1 + exp(theta i))/2 on each hand and (1 - exp(theta i))/2 across, which is
 exp(theta i / 2) times cos(theta/2) and -i exp(theta i / 2) sin(theta/2): a common phase times the coin of half angle
 theta/2. 8. If exp(theta i)^n = i, the half angle is (4k+1) pi/(4n) for an integer k. 9. Such a half angle stays at
 least pi/(4n) from every multiple of pi. 10. theta = pi/(2n) is such a flavour, at half angle exactly pi/(4n).
note: Not typed here. That the n flavours of 6 are n distinct ones that together carry the whole state, and that a
 flavour's mass is its half angle's distance from the nearest multiple of pi (the Dirac walk's dispersion, cos w =
 cos(theta/2) cos k). Both are checked numerically in carried_ring_check.py (n up to 16, mismatch 5.4e-15), not
 proved. What sets n is open, and the odd-multiple tower does not match the observed generations. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

open Polynomial

namespace APFBuilder.CarriedRing

/-- **1. The step done n times is the knock.** Every ring is passed once round and knocked once. -/
theorem the_step_done_n_times_is_the_knock (n : ℕ) :
    AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt)) ^ n =
      AdjoinRoot.of (X ^ n - C (⟨0, 1⟩ : GaussianInt)) ⟨0, 1⟩ := by
  have h := AdjoinRoot.mk_self (f := (X ^ n - C (⟨0, 1⟩ : GaussianInt)))
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

/-- **2. The n rings, and the step on them.** The powers of the root below n are a basis over the Gaussian whole
numbers; the step passes ring j to ring j+1 and takes the last ring round to the first with one knock. -/
theorem the_n_rings_are_a_basis_and_the_step_passes_each_ring_on_the_last_to_the_first_with_one_knock
    (n : ℕ) (hn : n ≠ 0) :
    (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (⟨0, 1⟩ : GaussianInt) hn)).dim = n ∧
    (∀ j, (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (⟨0, 1⟩ : GaussianInt) hn)).basis j =
        AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt)) ^ (j : ℕ)) ∧
    AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt)) *
        AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt)) ^ (n - 1) =
      AdjoinRoot.of (X ^ n - C (⟨0, 1⟩ : GaussianInt)) ⟨0, 1⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [AdjoinRoot.powerBasis'_dim]
  · intro j
    simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  · rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    exact the_step_done_n_times_is_the_knock n

/-- **3. The knock comes back exactly when 4 divides the count.** -/
theorem the_knock_comes_back_exactly_when_four_divides (q : ℕ) :
    (⟨0, 1⟩ : GaussianInt) ^ q = 1 ↔ 4 ∣ q := by
  have h4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by decide
  constructor
  · intro h
    have h' : (⟨0, 1⟩ : GaussianInt) ^ (q % 4) = 1 := by
      have e := Nat.div_add_mod q 4
      rw [← e, pow_add, pow_mul, h4, one_pow, one_mul] at h
      exact h
    have hlt : q % 4 < 4 := Nat.mod_lt q (by norm_num)
    apply Nat.dvd_of_mod_eq_zero
    interval_cases hr : q % 4
    · rfl
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
  · rintro ⟨k, rfl⟩
    rw [pow_mul, h4, one_pow]

/-- **4a. The step done 4n times is nothing.** -/
theorem the_step_done_four_n_times_is_nothing (n : ℕ) :
    AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt)) ^ (4 * n) = 1 := by
  rw [mul_comm, pow_mul, the_step_done_n_times_is_the_knock, ← map_pow,
    (the_knock_comes_back_exactly_when_four_divides 4).mpr dvd_rfl, map_one]

/-- **4b. For n above nought, the step comes back exactly when 4n divides the count.** -/
theorem the_step_comes_back_exactly_when_four_n_divides (n : ℕ) (hn : n ≠ 0) (m : ℕ) :
    AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt)) ^ m = 1 ↔ 4 * n ∣ m := by
  constructor
  · intro h
    have hmon : (X ^ n - C (⟨0, 1⟩ : GaussianInt)).Monic := monic_X_pow_sub_C _ hn
    have hdim : (AdjoinRoot.powerBasis' hmon).dim = n := by
      simp [AdjoinRoot.powerBasis'_dim]
    have hr : m % n < (AdjoinRoot.powerBasis' hmon).dim := by
      rw [hdim]; exact Nat.mod_lt m (Nat.pos_of_ne_zero hn)
    have h0 : 0 < (AdjoinRoot.powerBasis' hmon).dim := by
      rw [hdim]; exact Nat.pos_of_ne_zero hn
    have hsplit : AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt)) ^ m =
        ((⟨0, 1⟩ : GaussianInt) ^ (m / n)) • (AdjoinRoot.powerBasis' hmon).basis ⟨m % n, hr⟩ := by
      simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_pow, ← the_step_done_n_times_is_the_knock,
        ← pow_mul, ← pow_add, Nat.div_add_mod]
    have hone : (1 : AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt))) =
        (AdjoinRoot.powerBasis' hmon).basis ⟨0, h0⟩ := by
      simp [PowerBasis.coe_basis]
    rw [hsplit, hone] at h
    have h' := congrArg (AdjoinRoot.powerBasis' hmon).basis.repr h
    rw [map_smul, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one] at h'
    rcases (Finsupp.single_eq_single_iff _ _ _ _).mp h' with ⟨hj, hc⟩ | ⟨_, h1⟩
    · have hmod : m % n = 0 := Fin.mk.inj_iff.mp hj
      obtain ⟨k, hk⟩ := (the_knock_comes_back_exactly_when_four_divides _).mp hc
      refine ⟨k, ?_⟩
      have e := Nat.div_add_mod m n
      rw [hmod, add_zero, hk] at e
      rw [← e]
      ring
    · exact absurd h1 one_ne_zero
  · rintro ⟨k, rfl⟩
    rw [pow_mul, the_step_done_four_n_times_is_nothing, one_pow]

/-- **5a. The coin, written on the two sides of the hand exchange, leaves the plus side and turns the minus side by
the step; done m times it turns the minus side by the step done m times.** -/
theorem the_coin_done_m_times_turns_the_minus_side_by_the_step_done_m_times (n m : ℕ)
    (s : AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt)) × AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt))) :
    (fun t : AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt)) × AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt)) =>
        (t.1, AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt)) * t.2))^[m] s =
      (s.1, AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt)) ^ m * s.2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [pow_succ', mul_assoc]

/-- **5b. The coin done 2n times is the hand exchange: the plus side kept, the minus side reversed.** -/
theorem the_coin_done_two_n_times_is_the_hand_exchange (n : ℕ)
    (s : AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt)) × AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt))) :
    (fun t : AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt)) × AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt)) =>
        (t.1, AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt)) * t.2))^[2 * n] s = (s.1, -s.2) := by
  rw [the_coin_done_m_times_turns_the_minus_side_by_the_step_done_m_times, mul_comm 2 n, pow_mul,
    the_step_done_n_times_is_the_knock, ← map_pow]
  have h2 : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by decide
  rw [h2, map_neg, map_one, neg_one_mul]

/-- **5c. The coin done 4n times is nothing.** -/
theorem the_coin_done_four_n_times_is_nothing (n : ℕ)
    (s : AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt)) × AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt))) :
    (fun t : AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt)) × AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt)) =>
        (t.1, AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt)) * t.2))^[4 * n] s = s := by
  rw [the_coin_done_m_times_turns_the_minus_side_by_the_step_done_m_times,
    the_step_done_four_n_times_is_nothing, one_mul]

/-- **6. Each n-th root of i in the complex numbers reads the carried rings as one flavour.** -/
theorem each_nth_root_of_i_reads_the_carried_rings_as_one_flavour (n : ℕ) (ζ : ℂ)
    (h : ζ ^ n = Complex.I) :
    ∃ φ : AdjoinRoot (X ^ n - C (⟨0, 1⟩ : GaussianInt)) →+* ℂ,
      φ (AdjoinRoot.root (X ^ n - C (⟨0, 1⟩ : GaussianInt))) = ζ ∧
      ∀ g : GaussianInt, φ (AdjoinRoot.of (X ^ n - C (⟨0, 1⟩ : GaussianInt)) g) = GaussianInt.toComplex g := by
  have hz : (X ^ n - C (⟨0, 1⟩ : GaussianInt)).eval₂ GaussianInt.toComplex ζ = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, h]
    simp [GaussianInt.toComplex_def]
  exact ⟨AdjoinRoot.lift GaussianInt.toComplex ζ hz, AdjoinRoot.lift_root hz, fun g => AdjoinRoot.lift_of hz⟩

/-- **7. One flavour's coin is a common phase times the coin of its half angle.** On a flavour with phase
exp(theta i), the coin's entry on each hand is (1 + exp(theta i))/2 and across is (1 - exp(theta i))/2. -/
theorem one_flavours_coin_is_a_common_phase_times_the_coin_of_its_half_angle (θ : ℝ) :
    (1 + Complex.exp (θ * Complex.I)) / 2 =
        Complex.exp ((θ / 2 : ℝ) * Complex.I) * Complex.cos ((θ / 2 : ℝ)) ∧
    (1 - Complex.exp (θ * Complex.I)) / 2 =
        -Complex.I * Complex.exp ((θ / 2 : ℝ) * Complex.I) * Complex.sin ((θ / 2 : ℝ)) := by
  have hab : Complex.exp ((θ / 2 : ℝ) * Complex.I) * Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  have haa : Complex.exp (θ * Complex.I) =
      Complex.exp ((θ / 2 : ℝ) * Complex.I) * Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Complex.cos, Complex.sin, haa]
  constructor
  · linear_combination (-1 / 2 : ℂ) * hab
  · linear_combination (-1 / 2 : ℂ) * hab +
      ((Complex.exp ((θ / 2 : ℝ) * Complex.I) * Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((θ / 2 : ℝ) * Complex.I) * Complex.exp ((θ / 2 : ℝ) * Complex.I)) / 2) * Complex.I_sq

/-- **8. Each flavour's half angle is an odd multiple of pi/(4n).** -/
theorem each_flavours_half_angle_is_an_odd_multiple_of_pi_over_4n (n : ℕ) (hn : n ≠ 0) (θ : ℝ)
    (h : Complex.exp (θ * Complex.I) ^ n = Complex.I) :
    ∃ k : ℤ, θ / 2 = (4 * k + 1) * Real.pi / (4 * n) := by
  have hI : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have h' : Complex.exp (n * (θ * Complex.I)) = Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) := by
    rw [hI, Complex.exp_nat_mul]
    exact h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h'
  refine ⟨k, ?_⟩
  have h2 : (((n : ℝ) * θ - (Real.pi / 2 + k * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast at hk ⊢
    linear_combination hk
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have h4 := Complex.ofReal_eq_zero.mp h3
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [eq_div_iff (mul_ne_zero (by norm_num) hn')]
    linear_combination 2 * h4
  · exact absurd h3 Complex.I_ne_zero

/-- **9. Such a half angle stays at least pi/(4n) from every multiple of pi.** -/
theorem an_odd_multiple_of_pi_over_4n_stays_at_least_pi_over_4n_from_every_multiple_of_pi
    (n : ℕ) (hn : n ≠ 0) (k m : ℤ) :
    Real.pi / (4 * n) ≤ |(4 * k + 1) * Real.pi / (4 * n) - m * Real.pi| := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hne : (4 * k + 1 - 4 * ((n : ℤ) * m) : ℤ) ≠ 0 := by
    generalize (n : ℤ) * m = t
    omega
  have hodd : (1 : ℝ) ≤ |((4 * k + 1 - 4 * ((n : ℤ) * m) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have e : (4 * k + 1) * Real.pi / (4 * n) - m * Real.pi =
      ((4 * k + 1 - 4 * ((n : ℤ) * m) : ℤ) : ℝ) * (Real.pi / (4 * n)) := by
    push_cast
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (4 * n))]
  exact le_mul_of_one_le_left (by positivity) hodd

/-- **10. theta = pi/(2n) is a flavour, at half angle exactly pi/(4n).** -/
theorem the_lightest_flavour_is_had_at_theta_pi_over_2n (n : ℕ) (hn : n ≠ 0) :
    Complex.exp ((Real.pi / (2 * n) : ℝ) * Complex.I) ^ n = Complex.I ∧
      (Real.pi / (2 * n)) / 2 = (4 * (0 : ℤ) + 1) * Real.pi / (4 * n) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor
  · rw [← Complex.exp_nat_mul]
    have e : (n : ℂ) * (((Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp
    rw [e, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  · push_cast
    field_simp
    ring

end APFBuilder.CarriedRing
