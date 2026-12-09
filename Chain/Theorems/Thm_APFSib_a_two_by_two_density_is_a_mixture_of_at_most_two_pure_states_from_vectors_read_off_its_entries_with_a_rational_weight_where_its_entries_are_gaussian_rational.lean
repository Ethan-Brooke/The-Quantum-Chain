/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_a_two_by_two_density_is_a_mixture_of_at_most_two_pure_states_from_vectors_read_off_its_entries_with_a_rational_weight_where_its_entries_are_gaussian_rational
title: Every two by two density matrix is a mixture of at most two pure states, the first corner's and the one of the vector made of its off-corner and one minus its first corner, and where its entries are Gaussian-rational the weight is rational and the vectors are Gaussian-rational
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 15:22 Pacific: "proceed" (Amendment F, item 3 of Sib's half:
 saturation under the closure reading; "states need mixtures"). The builder's rows 104 and 107 (Density,
 GaussRat, and states_dense). The builder's MSG_167: the bridge will take St as finite rational mixtures of the
 numbers held at a place.
status: Theorems about the SUPPLIED target, for two by two matrices. No world is named.
statement: in words.
 1. A two by two density has a real first corner, its second corner is one minus the first, and its lower
    off-corner is the conjugate of the upper.
 2. The off-corner's square size is at most the first corner times one minus it.
 3. Where the first corner a is not one, the density is lambda times the pure state of (1, 0) plus one over one
    minus a times the outer square of the vector (c, 1 - a), where c is the off-corner and lambda is a minus the
    square size of c over one minus a; lambda is not negative.
 4. Where the first corner is one, the density is the pure state of (1, 0).
 5. Where the entries are Gaussian-rational, lambda is rational, and the vector (c, 1 - a) is Gaussian-rational.
 6. So, with the builder's density of Gaussian-rational densities, the closure reading's state part at rank two
    is met by any fragment whose states include the rational mixtures of the pure states of Gaussian-rational
    vectors; the bridge planned in MSG_167 is of that kind once its states are carried to their density matrices
    (by hand; not typed here, since the bridge is not yet filed).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Definitions.Def_APFTarget_TwoReadingsOfSaturationTheClosureReadingAndTheGaussianRationalReadingAndTheStrongTargetHeldToTheClosureReading
set_option autoImplicit false
open APFTarget

namespace APFSib.Mixtures

open APFTarget

/-- 1. The entries of a two by two density. -/
theorem entries_of_a_two_by_two_density (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Density M) :
    (M 0 0).im = 0 ∧ M 1 1 = 1 - M 0 0 ∧ M 1 0 = star (M 0 1) := by
  obtain ⟨⟨hH, _⟩, htr⟩ := hM
  have h00 := hH 0 0
  have him : (M 0 0).im = 0 := by
    have := congrArg Complex.im h00
    simp at this
    linarith
  refine ⟨him, ?_, hH 0 1⟩
  unfold tr at htr
  rw [Fin.sum_univ_two] at htr
  rw [← htr]; ring

/-- The quadratic form at rank two, written out. -/
theorem form_two (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (∑ i, ∑ j, star (v i) * M i j * v j) =
      star (v 0) * M 0 0 * v 0 + star (v 0) * M 0 1 * v 1 + (star (v 1) * M 1 0 * v 0 + star (v 1) * M 1 1 * v 1) := by
  simp [Fin.sum_univ_two]

/-- The off-corner of a two by two density is no larger than the corners allow. -/
theorem corner_bound (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Density M) :
    Complex.normSq (M 0 1) ≤ (M 0 0).re * (1 - (M 0 0).re) := by
  obtain ⟨him, h11, h10⟩ := entries_of_a_two_by_two_density M hM
  have e00 : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hq := hM.1.2 ![((1 - (M 0 0).re : ℝ) : ℂ), -star (M 0 1)]
  have h1 := hM.1.2 ![0, 1]
  have h2 := hM.1.2 ![-(M 0 1), 1]
  rw [form_two] at hq h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h11, h10] at hq h1 h2
  rw [e00] at hq h1 h2
  simp only [Complex.ofReal_re] at hq h1 h2
  have eq : (star ((1 - (M 0 0).re : ℝ) : ℂ) * ((M 0 0).re : ℂ) * ((1 - (M 0 0).re : ℝ) : ℂ) +
      star ((1 - (M 0 0).re : ℝ) : ℂ) * M 0 1 * -star (M 0 1) +
      (star (-star (M 0 1)) * star (M 0 1) * ((1 - (M 0 0).re : ℝ) : ℂ) +
        star (-star (M 0 1)) * (1 - ((M 0 0).re : ℂ)) * -star (M 0 1))).re =
      (1 - (M 0 0).re) * ((M 0 0).re * (1 - (M 0 0).re) - Complex.normSq (M 0 1)) := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have e1 : (star (0 : ℂ) * ((M 0 0).re : ℂ) * 0 + star (0 : ℂ) * M 0 1 * 1 +
      (star (1 : ℂ) * star (M 0 1) * 0 + star (1 : ℂ) * (1 - ((M 0 0).re : ℂ)) * 1)).re = 1 - (M 0 0).re := by
    simp
  have e2 : (star (-(M 0 1)) * ((M 0 0).re : ℂ) * -(M 0 1) + star (-(M 0 1)) * M 0 1 * 1 +
      (star (1 : ℂ) * star (M 0 1) * -(M 0 1) + star (1 : ℂ) * (1 - ((M 0 0).re : ℂ)) * 1)).re =
      (M 0 0).re * Complex.normSq (M 0 1) - 2 * Complex.normSq (M 0 1) + (1 - (M 0 0).re) := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  rw [eq] at hq
  rw [e1] at h1
  rw [e2] at h2
  rcases lt_or_eq_of_le h1 with hlt | heq
  · nlinarith [Complex.normSq_nonneg (M 0 1)]
  · have ha : (M 0 0).re = 1 := by linarith
    rw [ha] at h2 ⊢
    nlinarith [Complex.normSq_nonneg (M 0 1)]

/-- Where the first corner is not one, a two by two density is a mixture of two pure states. -/
theorem a_two_by_two_density_is_a_mixture_of_two_pure_states (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Density M)
    (ha : (M 0 0).re ≠ 1) :
    0 ≤ (M 0 0).re - Complex.normSq (M 0 1) / (1 - (M 0 0).re) ∧
      M = (((M 0 0).re - Complex.normSq (M 0 1) / (1 - (M 0 0).re) : ℝ) : ℂ) •
          Matrix.of (fun i j => (![1, 0] : Fin 2 → ℂ) i * star ((![1, 0] : Fin 2 → ℂ) j)) +
        ((1 / (1 - (M 0 0).re) : ℝ) : ℂ) •
          Matrix.of (fun i j => (![M 0 1, ((1 - (M 0 0).re : ℝ) : ℂ)] : Fin 2 → ℂ) i *
            star ((![M 0 1, ((1 - (M 0 0).re : ℝ) : ℂ)] : Fin 2 → ℂ) j)) := by
  obtain ⟨him, h11, h10⟩ := entries_of_a_two_by_two_density M hM
  have e00 : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hcb := corner_bound M hM
  have hle : (M 0 0).re ≤ 1 := by
    have h1 := hM.1.2 ![0, 1]
    rw [form_two] at h1
    simp [h11] at h1
    linarith
  have hlt : (M 0 0).re < 1 := lt_of_le_of_ne hle ha
  have hpos : 0 < 1 - (M 0 0).re := by linarith
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_iff₀ hpos]
    linarith
  · generalize hA : (M 0 0).re = a at e00 hcb hlt hpos ⊢
    generalize hC : M 0 1 = c at hcb h10 ⊢
    have hne : (1 - a) ≠ 0 := ne_of_gt hpos
    have hneC : (1 - (a : ℂ)) ≠ 0 := by
      intro h; apply hne; exact_mod_cast h
    ext i j
    fin_cases i <;> fin_cases j
    · show M 0 0 = _
      rw [e00]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      field_simp
      simp [Complex.star_def]
      ring
    · show M 0 1 = _
      rw [hC]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      push_cast
      field_simp
      simp [Complex.star_def]
    · show M 1 0 = _
      rw [h10]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      push_cast
      field_simp
      simp [Complex.star_def]
    · show M 1 1 = _
      rw [h11, e00]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      push_cast
      field_simp
      simp [Complex.star_def]
      ring

/-- Where the first corner is one, a two by two density is the first pure state. -/
theorem where_the_first_corner_is_one_it_is_the_first_pure_state (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Density M)
    (ha : (M 0 0).re = 1) :
    M = Matrix.of (fun i j => (![1, 0] : Fin 2 → ℂ) i * star ((![1, 0] : Fin 2 → ℂ) j)) := by
  obtain ⟨him, h11, h10⟩ := entries_of_a_two_by_two_density M hM
  have hcb := corner_bound M hM
  rw [ha] at hcb
  have hc0 : M 0 1 = 0 := by
    have : Complex.normSq (M 0 1) = 0 := le_antisymm (by linarith) (Complex.normSq_nonneg _)
    exact Complex.normSq_eq_zero.mp this
  have e00 : M 0 0 = 1 := Complex.ext (by simp [ha]) (by simp [him])
  ext i j
  fin_cases i <;> fin_cases j
  · show M 0 0 = _
    simp [e00]
  · show M 0 1 = _
    simp [hc0]
  · show M 1 0 = _
    simp [h10, hc0]
  · show M 1 1 = _
    simp [h11, e00]

/-- With Gaussian-rational entries, the weight of the first pure state is rational. -/
theorem with_gaussian_rational_entries_the_weight_is_rational (M : Matrix (Fin 2) (Fin 2) ℂ) (hq : GaussRat M) :
    ∃ q : ℚ, (M 0 0).re - Complex.normSq (M 0 1) / (1 - (M 0 0).re) = q := by
  obtain ⟨p, _, hp, _⟩ := hq 0 0
  obtain ⟨cr, ci, hcr, hci⟩ := hq 0 1
  refine ⟨p - (cr ^ 2 + ci ^ 2) / (1 - p), ?_⟩
  rw [Complex.normSq_apply, hp, hcr, hci]
  push_cast
  ring

end APFSib.Mixtures
