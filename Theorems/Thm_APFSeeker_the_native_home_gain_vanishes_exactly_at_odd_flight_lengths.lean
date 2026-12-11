/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_native_home_gain_vanishes_exactly_at_odd_flight_lengths
title: The home gain of the original flight at every length
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 116 home-gain calculation and Seeker 117 original observation criterion.
status: Exact on the supplied original native flight.
statement: The actual home gain is zero at every odd length and nonzero at every even length, with the native phase and magnitude.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheNativeComplexHomeAmplitude
import Theorems.Thm_APFSeeker_the_axis_shifts_select_the_middle_entry_in_each_symmetric_power
import Theorems.Thm_APFSeeker_the_trace_of_a_transfer_power_is_the_difference_of_two_homogeneous_traces

set_option autoImplicit false

namespace Seeker.Gain118
open Grid118 Middle118 FlightSymbol

theorem zeroLength : gain 0 = (1,0) := rfl

private theorem twiceAmplitude (r : ℕ) :
    2 * amplitude (2*r+2) = center (r+1)^3 - 8*Complex.I * center r^3 := by
  change 2 * (((gain _).1 : ℂ) + ((gain _).2 : ℂ) * Complex.I) = _
  rw [← trace_gain, Character118.trace_difference, det_lap,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single_mul_apply]
  rw [show 2*r+2 = 2*(r+1) by omega, Axis118.middleTrace, neg_zero, zero_add,
    Axis118.middleTrace]

/-- Each positive multiple of four returns a real central-binomial gain. -/
theorem four (m : ℕ) (hm : 0 < m) :
    amplitude (4*m) = ((Nat.choose (2*m) m : ℂ)^3) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have h := twiceAmplitude (2*k+1)
  rw [show 2*(2*k+1)+2 = 4*(k+1) by omega, show 2*k+1+1 = 2*(k+1) by omega,
    evenCenter, oddCenter] at h
  apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero] at h
  rw [mul_comm]
  exact h

/-- Two modulo four gives a strictly imaginary return in the original orientation. -/
theorem fourPlusTwo (m : ℕ) :
    amplitude (4*m+2) = -4*Complex.I * (Nat.choose (2*m) m : ℂ)^3 := by
  have h := twiceAmplitude (2*m)
  rw [show 2*(2*m)+2 = 4*m+2 by omega, oddCenter, evenCenter] at h
  simp only [zero_pow (by decide : 3 ≠ 0), zero_sub] at h
  linear_combination h / 2

private theorem choose_ne (m : ℕ) : (Nat.choose (2*m) m : ℂ) ≠ 0 := by
  exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (show m ≤ 2*m by omega))

/-- The original integer home reading vanishes precisely at odd flight lengths. -/
theorem zeroIff (n : ℕ) : FlightSymbol.gain n = (0,0) ↔ n % 2 = 1 := by
  refine ⟨?_, odd_gain n⟩
  intro hg
  have ha : amplitude n = 0 := by simp [amplitude, hg]
  by_contra he
  by_cases hn : n=0
  · subst n
    rw [zeroLength] at hg
    contradiction
  by_cases hd : n % 4 = 0
  · have step : n = 4*(n/4) := by omega
    rw [step, four _ (by omega)] at ha
    exact (div_ne_zero (pow_ne_zero _ (choose_ne _)) (by norm_num)) ha
  · have step : n = 4*(n/4)+2 := by omega
    rw [step, fourPlusTwo] at ha
    exact (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (pow_ne_zero _ (choose_ne _))) ha

end Seeker.Gain118

