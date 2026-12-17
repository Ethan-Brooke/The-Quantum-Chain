/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_the_whole_number_Dirac_round_at_a_pythagorean_mass_angle_the_Dirac_round_times_r_and_the_eighth_turn_has_whole_number_blocks_on_the_worlds_round
title: The whole-number Dirac round: at a Pythagorean mass angle, the Dirac round times r and the eighth turn has
 whole-number blocks on the world's round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 21:05 Pacific: "yes", to "Shall I type the whole-number Dirac round now?"
 (Sib's assessment of 21:01: the Dirac round of rows 1655 to 1657 uses cos and sin of a real mass angle, and the
 world's numbers are whole Gaussian numbers).
status: PROVED (standard axioms).
statement: in words. The eighth turn is 2 + 2i. The world's round symbol, as a matrix, is the eighth turn times
 row 1655's round, `roundM` (row 1656, `the_rounds_matrix_acts_as_the_symbol_over_the_eighth_turn`).
 1. Every Pythagorean point gives a mass angle: for whole numbers p, q, r with p² + q² = r² and r > 0 there is a
    real μ with cos μ = p / r and sin μ = q / r.
 2. At such a mass angle, at every real momentum, r times the eighth turn times row 1655's Dirac round is the
    four-block matrix whose blocks are: p times the world's round; the coupling (q i (2 + 2i)) times one, twice;
    and p i times the adjoint of the world's round. Every coefficient is a Gaussian integer: p, p i and
    q i (2 + 2i) = −2q + 2q i.
 3. The first block acts on a way's two parts as the world's round symbol (row 1648's `symb`).
 4. That whole-number round times its adjoint is 8 r² times one: unitary up to one common scale, the same for
    every state.
 5. For the triangle 3, 4, 5: a mass angle with cos 3/5 and sin 4/5 exists, and five times the eighth turn times
    the Dirac round at it has blocks 3 times the world's round, (−8 + 8i) times one, and 3i times the round's
    adjoint.
note: What it shows. The world's whole Gaussian numbers carry the Dirac round exactly, up to one common scalar
 r (2 + 2i), at every mass angle whose cosine and sine are rational. That scalar is the same for every state: it
 keeps every ray and multiplies every weight by 8 r² (statement 4). It is not of modulus one, so record 218, which
 forgets only phases of modulus one and keeps the weight, does not make it idle; that the common weight factor is
 idle is not claimed here. The world's own round symbol already multiplies every weight by 8. What it does not show. (a) That the world has a word
 coupling the two hands: the coupling's form is still supplied (MSG builder 448, 450). (b) The mass's value. (c)
 The continuum: rows 1655 to 1657 take the angle per round to be the mass times t / n, which goes to nought; a
 fixed Pythagorean angle is a fixed angle per round, so the limit would need Pythagorean angles chosen at each
 scale. They are dense on the circle (call 30's kind of fact), but their denominators grow; not typed here. (d)
 That the adjoint of the world's round is a word of the world: in position space it is the ticks undone in the
 reverse order, each with the relay's adjoint, which has Gaussian entries; by hand, not typed. Research packet,
 Closet; not a count change. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here
 says a trace, a weight or a share is a probability.
-/
import Theorems.Thm_APFOne_the_Dirac_round_is_unitary_a_mass_coupling_forces_the_second_hand_to_be_the_first_reversed_and_the_Dirac_Hamiltonian_squared_is_momentum_squared_plus_mass_squared

set_option autoImplicit false

namespace APFSib.WholeNumberDirac

open APFOne.WeylStep APFOne.DiracWalk Matrix Complex

/-- **1.** Every Pythagorean point gives a mass angle. -/
theorem a_pythagorean_point_gives_a_mass_angle (p q r : ℤ) (hr : 0 < r) (h : p ^ 2 + q ^ 2 = r ^ 2) :
    ∃ μ : ℝ, Real.cos μ = p / r ∧ Real.sin μ = q / r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hR : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 = (r : ℝ) ^ 2 := by exact_mod_cast h
  set z : ℂ := ⟨(p : ℝ) / r, (q : ℝ) / r⟩ with hzdef
  have hsq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_mk]
    field_simp
    linear_combination hR
  have hn : ‖z‖ = 1 := by
    have h0 := norm_nonneg z
    nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg (‖z‖ + 1)]
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨Complex.arg z, ?_, ?_⟩
  · rw [Complex.cos_arg hz, hn, div_one]
  · rw [Complex.sin_arg, hn, div_one]

/-- The eighth turn's conjugate, times i, is the eighth turn. -/
theorem i_times_the_eighth_turns_conjugate_is_the_eighth_turn :
    I * star (2 + 2 * I : ℂ) = 2 + 2 * I := by
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_I, map_ofNat]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **2.** At a Pythagorean mass angle, r times the eighth turn times the Dirac round has whole-number blocks on
the world's round. -/
theorem the_Dirac_round_at_a_pythagorean_angle_times_r_and_the_eighth_turn_has_whole_number_blocks
    (p q r : ℤ) (hr : (r : ℝ) ≠ 0) (μ : ℝ) (hc : Real.cos μ = p / r) (hs : Real.sin μ = q / r)
    (k : ℝ × ℝ × ℝ) :
    ((r : ℂ) * (2 + 2 * I)) • diracRound μ k 1 =
      Matrix.fromBlocks ((p : ℂ) • ((2 + 2 * I) • roundM (kC 1 k)))
        (((q : ℂ) * I * (2 + 2 * I)) • (1 : M2)) (((q : ℂ) * I * (2 + 2 * I)) • (1 : M2))
        (((p : ℂ) * I) • ((2 + 2 * I) • roundM (kC 1 k))ᴴ) := by
  have hR := at_a_real_momentum_the_rounds_adjoint_is_the_round_reversed 1 k
  simp only [Complex.ofReal_one] at hR
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hcC : Complex.cos ((1 : ℂ) * μ) = (p : ℂ) / r := by
    rw [one_mul, ← Complex.ofReal_cos, hc]
    push_cast
    ring
  have hsC : Complex.sin ((1 : ℂ) * μ) = (q : ℂ) / r := by
    rw [one_mul, ← Complex.ofReal_sin, hs]
    push_cast
    ring
  rw [diracRound, hcC, hsC, fromBlocks_smul, conjTranspose_smul, hR, smul_smul, smul_smul, smul_smul, smul_smul,
    smul_smul]
  congr 1
  · congr 1
    field_simp
  · congr 1
    field_simp
  · congr 1
    field_simp
  · congr 1
    have hst : star (2 + 2 * I : ℂ) = 2 - 2 * I := by
      simp only [Complex.star_def, map_add, map_mul, map_ofNat, Complex.conj_I]
      ring
    rw [hst]
    field_simp
    linear_combination (p : ℂ) * Complex.I_sq

/-- The coupling is the Gaussian integer −2q + 2q i, and p i is the Gaussian integer 0 + p i. -/
theorem the_coefficients_are_gaussian_integers (p q : ℤ) :
    (q : ℂ) * I * (2 + 2 * I) = ((-2 * q : ℤ) : ℂ) + ((2 * q : ℤ) : ℂ) * I ∧
      (p : ℂ) * I = ((0 : ℤ) : ℂ) + (p : ℂ) * I := by
  refine ⟨?_, by simp⟩
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **3.** The first block acts on a way's two parts as the world's round symbol. -/
theorem the_first_block_acts_as_the_worlds_round (κ : ℂ × ℂ × ℂ) (v : C2) :
    ((2 + 2 * I) • roundM κ) *ᵥ toVec v = toVec (symb κ v) := by
  rw [smul_mulVec, the_rounds_matrix_acts_as_the_symbol_over_the_eighth_turn]
  have hne : (2 + 2 * I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  ext i
  fin_cases i <;> simp [toVec, hne]

/-- **4.** The whole-number Dirac round times its adjoint is 8 r² times one, at every real momentum. -/
theorem the_whole_number_Dirac_round_times_its_adjoint_is_eight_r_squared
    (p q r : ℤ) (hr : (r : ℝ) ≠ 0) (μ : ℝ) (hc : Real.cos μ = p / r) (hs : Real.sin μ = q / r)
    (k : ℝ × ℝ × ℝ) :
    let D : M4 := Matrix.fromBlocks ((p : ℂ) • ((2 + 2 * I) • roundM (kC 1 k)))
        (((q : ℂ) * I * (2 + 2 * I)) • (1 : M2)) (((q : ℂ) * I * (2 + 2 * I)) • (1 : M2))
        (((p : ℂ) * I) • ((2 + 2 * I) • roundM (kC 1 k))ᴴ)
    D * Dᴴ = ((8 * r ^ 2 : ℤ) : ℂ) • (1 : M4) := by
  intro D
  have e := the_Dirac_round_at_a_pythagorean_angle_times_r_and_the_eighth_turn_has_whole_number_blocks p q r hr μ
    hc hs k
  have hU := at_every_real_momentum_and_mass_angle_the_Dirac_round_is_unitary μ k 1
  simp only [Complex.ofReal_one] at hU
  have hUU : diracRound μ k 1 * (diracRound μ k 1)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hU
  show D * Dᴴ = _
  rw [show D = ((r : ℂ) * (2 + 2 * I)) • diracRound μ k 1 from e.symm, conjTranspose_smul, smul_mul_smul_comm,
    hUU]
  congr 1
  simp only [Complex.star_def, map_mul, map_add, Complex.conj_I, map_ofNat, map_intCast]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **5.** The triangle 3, 4, 5: a mass angle with cos 3/5 and sin 4/5, and five times the eighth turn times the
Dirac round at it has blocks 3 times the world's round, (−8 + 8i) times one, and 3i times the round's adjoint. -/
theorem the_three_four_five_mass_angle :
    ∃ μ : ℝ, Real.cos μ = 3 / 5 ∧ Real.sin μ = 4 / 5 ∧ ∀ k : ℝ × ℝ × ℝ,
      ((5 : ℂ) * (2 + 2 * I)) • diracRound μ k 1 =
        Matrix.fromBlocks ((3 : ℂ) • ((2 + 2 * I) • roundM (kC 1 k)))
          ((-8 + 8 * I : ℂ) • (1 : M2)) ((-8 + 8 * I : ℂ) • (1 : M2))
          ((3 * I : ℂ) • ((2 + 2 * I) • roundM (kC 1 k))ᴴ) := by
  obtain ⟨μ, h1, h2⟩ := a_pythagorean_point_gives_a_mass_angle 3 4 5 (by norm_num) (by norm_num)
  have hc : Real.cos μ = ((3 : ℤ) : ℝ) / ((5 : ℤ) : ℝ) := by rw [h1]
  have hs : Real.sin μ = ((4 : ℤ) : ℝ) / ((5 : ℤ) : ℝ) := by rw [h2]
  refine ⟨μ, by rw [h1]; norm_num, by rw [h2]; norm_num, fun k => ?_⟩
  have e := the_Dirac_round_at_a_pythagorean_angle_times_r_and_the_eighth_turn_has_whole_number_blocks 3 4 5
    (by norm_num) μ hc hs k
  have hq : ((4 : ℤ) : ℂ) * I * (2 + 2 * I) = -8 + 8 * I := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hq] at e
  push_cast at e
  exact e

end APFSib.WholeNumberDirac
