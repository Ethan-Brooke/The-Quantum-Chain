/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-16; not gated, not reviewed)
name: APFBuilder_the_roots_of_one_among_gaussian_whole_numbers_are_the_four_units_so_a_whole_field_state_kept_by_a_hold_up_to_a_whole_phase_gives_only_quarter_turns
title: The roots of one among Gaussian whole numbers are the four units. So a whole field state kept by a hold up to a
 whole phase gives only quarter turns
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-16 14:52 Pacific: "Yes", to this seat's question: "Shall I try
 to derive which numbers the raw form's state carries (K4's real multiples or record 141's Gaussian numbers), since
 the light-mass route now turns on that?" Record 141 (call 8): a ring's number is Gaussian. Sib 400 and 401: Z[i] from
 oriented multiplicity and the knock; the ratios of two rings' numbers are exactly the Gaussian rationals. Rows 2220
 and 2221.
status: RESEARCH. No definition is added.
statement: 1. A Gaussian whole number whose m-th power is one, for some m above nought, is 1, -1, i or -i. 2. So if a
 step that comes back after m steps takes a nonzero Gaussian state to c times itself, with c a Gaussian whole number,
 then c is one of the four units: the field hands a passing way nothing, the knock, or the eighth turn.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace APFBuilder.GaussianRootsOfOne

/-- **1. The roots of one among Gaussian whole numbers are the four units.** -/
theorem the_roots_of_one_are_the_four_units (c : GaussianInt) (m : ℕ) (hm : m ≠ 0) (h : c ^ m = 1) :
    c = 1 ∨ c = -1 ∨ c = ⟨0, 1⟩ ∨ c = ⟨0, -1⟩ := by
  have hpow : ∀ k : ℕ, (c ^ k).norm = c.norm ^ k := by
    intro k
    induction k with
    | zero => simp [Zsqrtd.norm_one]
    | succ k ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]
  have h1 : c.norm ^ m = 1 := by rw [← hpow, h, Zsqrtd.norm_one]
  have h2 : c.norm = 1 := (pow_eq_one_iff_of_nonneg (GaussianInt.norm_nonneg c) hm).mp h1
  obtain ⟨a, b⟩ := c
  have h3 : a * a + b * b = 1 := by
    have e : (⟨a, b⟩ : GaussianInt).norm = a * a - (-1) * b * b := rfl
    rw [e] at h2
    linarith
  have ha1 : a ≤ 1 := by nlinarith [mul_self_nonneg b, mul_self_nonneg (a - 1)]
  have ha2 : -1 ≤ a := by nlinarith [mul_self_nonneg b, mul_self_nonneg (a + 1)]
  have hb1 : b ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg (b - 1)]
  have hb2 : -1 ≤ b := by nlinarith [mul_self_nonneg a, mul_self_nonneg (b + 1)]
  interval_cases a <;> interval_cases b <;> simp_all [Zsqrtd.ext_iff]

/-- **2. A nonzero Gaussian state kept by a step that comes back, up to a whole phase, has one of the four units
as its phase.** Stated for one ring's number: if `c ^ m * z = z` with `z ≠ 0`, then `c ^ m = 1`, and so `c` is a unit. -/
theorem a_kept_state_has_a_unit_phase (c z : GaussianInt) (m : ℕ) (hm : m ≠ 0) (hz : z ≠ 0)
    (h : c ^ m * z = z) : c = 1 ∨ c = -1 ∨ c = ⟨0, 1⟩ ∨ c = ⟨0, -1⟩ := by
  have hc : c ^ m = 1 := by
    have h' : (c ^ m - 1) * z = 0 := by rw [sub_mul, one_mul, h, sub_self]
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hz
  exact the_roots_of_one_are_the_four_units c m hm hc

end APFBuilder.GaussianRootsOfOne
