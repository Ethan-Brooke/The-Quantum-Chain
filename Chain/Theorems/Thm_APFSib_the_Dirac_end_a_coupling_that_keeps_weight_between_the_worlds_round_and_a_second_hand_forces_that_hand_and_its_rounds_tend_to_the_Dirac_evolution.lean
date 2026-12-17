/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_Dirac_end_a_coupling_that_keeps_weight_between_the_worlds_round_and_a_second_hand_forces_that_hand_and_its_rounds_tend_to_the_Dirac_evolution
title: The Dirac end: a coupling that keeps weight between the world's round and a second hand forces that hand,
 and its rounds tend to the Dirac evolution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 06:58 Pacific: "Good - let's do it", to this seat's step 1, the Dirac walk
 made a counted end and the count run. Used: rows 1648 (symb), 1655 to 1657 (the Dirac walk).
status: RESEARCH, record 196. Not of record.
statement: in words.
 1. The coupling forces the second hand. At a tick s whose mass angle s mu has cos and sin not nought, if the two-hand
    round W s is (hform) the world's round on one hand, read as a matrix through its symbol with the eighth turn taken
    off, an unknown round B on the other, each times cos of the mass angle, coupled by i sin of it, and (hkeep) it
    keeps weight, then B is the world's round reversed and W s is row 1655's Dirac round.
 2. The Dirac end. For any two-hand round W meeting hform and hkeep at every tick, at a mass mu not nought and a time
    t not nought, n rounds at ticks t / n tend to the Dirac evolution through t.
 The choices that rows 1655 to 1657 build into the Dirac round's definition are here open hypotheses: the coupling's
 form and the mass angle per tick (hform), weight kept (hkeep), mass not nought. The relay is still taken as defined.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_Dirac_round_is_unitary_a_mass_coupling_forces_the_second_hand_to_be_the_first_reversed_and_the_Dirac_Hamiltonian_squared_is_momentum_squared_plus_mass_squared
import Theorems.Thm_APFOne_as_the_grid_shrinks_n_Dirac_rounds_tend_to_the_Dirac_evolution_which_solves_the_Dirac_equation_and_at_zero_mass_the_hands_decouple

set_option autoImplicit false

open APFOne.WeylStep APFOne.DiracWalk Matrix

namespace APFSib.DiracEnd

/-- The world's round, read through its symbol with the eighth turn taken off, has one matrix: row 1655's round. -/
theorem a_matrix_acting_as_the_symbol_over_the_eighth_turn_is_the_round (κ : ℂ × ℂ × ℂ) (R : M2)
    (hR : ∀ v : C2, R *ᵥ toVec v =
      toVec ((2 + 2 * Complex.I)⁻¹ * (symb κ v).1, (2 + 2 * Complex.I)⁻¹ * (symb κ v).2)) :
    R = roundM κ := by
  have h : ∀ w : Fin 2 → ℂ, R *ᵥ w = roundM κ *ᵥ w := by
    intro w
    have hw : toVec (w 0, w 1) = w := by
      funext i; fin_cases i <;> rfl
    rw [← hw, hR, the_rounds_matrix_acts_as_the_symbol_over_the_eighth_turn]
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

/-- 1. The coupling forces the second hand: at a tick whose mass angle has cos and sin not nought, a weight-keeping
two-hand round of the coupled form is row 1655's Dirac round. -/
theorem the_coupling_forces_the_second_hand_and_the_two_hand_round_is_the_Dirac_round (μ : ℝ) (k : ℝ × ℝ × ℝ)
    (W : ℝ → M4) (s : ℝ)
    (hform : ∃ R B : M2, (∀ v : C2, R *ᵥ toVec v =
        toVec ((2 + 2 * Complex.I)⁻¹ * (symb (kC s k) v).1, (2 + 2 * Complex.I)⁻¹ * (symb (kC s k) v).2)) ∧
      W s = Matrix.fromBlocks (Complex.cos ((s : ℂ) * μ) • R)
        ((Complex.I * Complex.sin ((s : ℂ) * μ)) • (1 : M2))
        ((Complex.I * Complex.sin ((s : ℂ) * μ)) • (1 : M2)) (Complex.cos ((s : ℂ) * μ) • B))
    (hkeep : W s * (W s)ᴴ = 1) (hc : Real.cos (s * μ) ≠ 0) (hs : Real.sin (s * μ) ≠ 0) :
    W s = diracRound μ k (s : ℂ) := by
  obtain ⟨R, B, hR, hW⟩ := hform
  have hR' := a_matrix_acting_as_the_symbol_over_the_eighth_turn_is_the_round (kC s k) R hR
  have hcos : Complex.cos ((s : ℂ) * μ) = ((Real.cos (s * μ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.ofReal_mul]
  have hsin : Complex.sin ((s : ℂ) * μ) = ((Real.sin (s * μ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.ofReal_mul]
  rw [hW, hcos, hsin] at hkeep
  have hB := a_mass_coupling_forces_the_second_hand_to_be_the_first_reversed _ _ hc hs R B hkeep
  rw [hW, hB, hR', at_a_real_momentum_the_rounds_adjoint_is_the_round_reversed]
  rfl

/-- 2. The Dirac end: a weight-keeping two-hand round of the coupled form at every tick, at a mass and a time not
nought, taken n times at ticks t / n, tends to the Dirac evolution through t. -/
theorem the_Dirac_end_rounds_of_a_weight_keeping_coupling_of_the_worlds_round_to_a_second_hand_tend_to_the_Dirac_evolution
    (μ : ℝ) (k : ℝ × ℝ × ℝ) (t : ℝ) (W : ℝ → M4)
    (hform : ∀ s : ℝ, ∃ R B : M2, (∀ v : C2, R *ᵥ toVec v =
        toVec ((2 + 2 * Complex.I)⁻¹ * (symb (kC s k) v).1, (2 + 2 * Complex.I)⁻¹ * (symb (kC s k) v).2)) ∧
      W s = Matrix.fromBlocks (Complex.cos ((s : ℂ) * μ) • R)
        ((Complex.I * Complex.sin ((s : ℂ) * μ)) • (1 : M2))
        ((Complex.I * Complex.sin ((s : ℂ) * μ)) • (1 : M2)) (Complex.cos ((s : ℂ) * μ) • B))
    (hkeep : ∀ s : ℝ, W s * (W s)ᴴ = 1) (hmass : μ ≠ 0) (ht : t ≠ 0) :
    Filter.Tendsto (fun n : ℕ => W (t / n) ^ n) Filter.atTop (nhds (diracEvol μ k t)) := by
  have hx : Filter.Tendsto (fun n : ℕ => t / n * μ) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat t).mul_const μ
  have hcos : Filter.Tendsto (fun n : ℕ => Real.cos (t / n * μ)) Filter.atTop (nhds 1) := by
    have := (Real.continuous_cos.tendsto 0).comp hx
    rw [Real.cos_zero] at this
    exact this
  have hev : ∀ᶠ n : ℕ in Filter.atTop, Real.cos (t / n * μ) ≠ 0 ∧ Real.sin (t / n * μ) ≠ 0 := by
    filter_upwards [(tendsto_order.1 hcos).1 0 one_pos, (tendsto_order.1 hx).1 (-Real.pi) (by linarith [Real.pi_pos]),
      (tendsto_order.1 hx).2 Real.pi Real.pi_pos, Filter.eventually_ge_atTop 1] with n h0 h1 h2 h3
    refine ⟨h0.ne', fun hz => ?_⟩
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have := (Real.sin_eq_zero_iff_of_lt_of_lt h1 h2).1 hz
    exact mul_ne_zero (div_ne_zero ht hn) hmass this
  refine (n_Dirac_rounds_at_t_over_n_tend_to_the_Dirac_evolution_through_t μ k t).congr' ?_
  filter_upwards [hev] with n hn
  rw [the_coupling_forces_the_second_hand_and_the_two_hand_round_is_the_Dirac_round μ k W (t / n) (hform _) (hkeep _)
    hn.1 hn.2]

end APFSib.DiracEnd
