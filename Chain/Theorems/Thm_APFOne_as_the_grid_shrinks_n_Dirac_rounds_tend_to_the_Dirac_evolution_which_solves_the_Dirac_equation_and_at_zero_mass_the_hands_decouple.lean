/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 760; research, record 196)
name: APFOne_as_the_grid_shrinks_n_Dirac_rounds_tend_to_the_Dirac_evolution_which_solves_the_Dirac_equation_and_at_zero_mass_the_hands_decouple
title: As the grid shrinks, n Dirac rounds tend to the Dirac evolution, which solves the Dirac equation; at zero
 mass the hands decouple
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 20:00 Pacific: "Here it comes. Proceed". The continuum limit of the
 Dirac round of the companion node, as pass 758 took the Weyl round's.
status: PROVED, matrices on complex parts with Mathlib's operator norm (a C-star algebra), the grid's tick with no
 links; research rows under record 196. No claim beyond the statement.
statement: (1) A step at s times a has slope minus i a times its map at nought; a step at nought is one. (2) The
 round's slope at nought is minus i times the momentum on the maps, the reversed round's i times it. (3) **The Dirac
 round's slope at nought is minus i times the Dirac Hamiltonian.** (4) For unitaries the n-th powers differ by at
 most n times the difference, and **a unitary path through one with slope X at nought, taken at t over n and raised
 to the n, tends to exp(t X)** when exp(r X) is unitary for real r. (5) The Dirac Hamiltonian is its own adjoint;
 (6) so the Dirac evolution is unitary. (7) The Dirac round at nought is one. (8) **n Dirac rounds at t over n tend
 to the Dirac evolution through time t.** (9) **The Dirac evolution solves the Dirac equation:** i dψ/dt = H ψ. (10)
 At zero mass the hands decouple into the round and the round reversed.
note: What it means. With grid spacing and mass angle both t over n, per pass 759's units (a round lasts a spacing),
 n rounds of the coupled walk tend to exp(-i t H), H = α·k + β μ: the free Dirac equation with mass μ, the mass
 angle per round over the spacing. At zero mass (10) it is the two Weyl walks of passes 758 and 759, one per hand.
 WHAT IT DOES NOT SHOW. The mass's value; that the coupling's form is the only local one; links; makings; any
 weight read as a probability. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_Dirac_round_is_unitary_a_mass_coupling_forces_the_second_hand_to_be_the_first_reversed_and_the_Dirac_Hamiltonian_squared_is_momentum_squared_plus_mass_squared
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
set_option autoImplicit false

open APFOne.WeylStep Matrix
open scoped Matrix.Norms.L2Operator

namespace APFOne.DiracWalk

/-- 1. A step at s times a has slope minus i a times its map at nought. -/
theorem a_step_at_s_times_a_has_slope_minus_i_a_times_its_map_at_nought (a : ℂ) (g : M2) :
    HasDerivAt (fun s : ℂ => stepM (s * a) g) (-(Complex.I * a) • g) 0 := by
  have hl : HasDerivAt (fun s : ℂ => s * a) a 0 := by simpa using (hasDerivAt_id (0 : ℂ)).mul_const a
  have hc := (Complex.hasDerivAt_cos (0 * a)).comp (0 : ℂ) hl
  have hs := (Complex.hasDerivAt_sin (0 * a)).comp (0 : ℂ) hl
  have := (hc.smul_const (1 : M2)).fun_sub ((hs.const_mul Complex.I).smul_const g)
  simp only [zero_mul, Complex.sin_zero, neg_zero, Complex.cos_zero, one_mul, zero_smul, zero_sub] at this
  rw [neg_smul]
  exact this


/-- 1. A step at nought is one. -/
theorem a_step_at_nought_is_one (g : M2) : stepM 0 g = 1 := by simp [stepM]

/-- 2. The round's slope at nought is minus i times the momentum on the maps, -/
theorem the_rounds_slope_at_nought_is_minus_i_times_the_momentum_on_the_maps (k : ℝ × ℝ × ℝ) :
    HasDerivAt (fun s : ℂ => roundM (kC s k)) (-Complex.I • kDotG k) 0 := by
  have h1 := a_step_at_s_times_a_has_slope_minus_i_a_times_its_map_at_nought (k.1 : ℂ) gX
  have h3 := a_step_at_s_times_a_has_slope_minus_i_a_times_its_map_at_nought (k.2.2 : ℂ) gZ
  have h2 := a_step_at_s_times_a_has_slope_minus_i_a_times_its_map_at_nought (k.2.1 : ℂ) gY
  have := (h1.fun_mul h3).fun_mul h2
  simp only [zero_mul, a_step_at_nought_is_one, Matrix.mul_one, Matrix.one_mul] at this
  have e : (fun s : ℂ => roundM (kC s k)) = fun s : ℂ => stepM (s * k.1) gX * stepM (s * k.2.2) gZ *
      stepM (s * k.2.1) gY := by
    funext s; rfl
  have hv : -Complex.I • kDotG k =
      -(Complex.I * k.1) • gX + -(Complex.I * k.2.2) • gZ + -(Complex.I * k.2.1) • gY := by
    simp only [kDotG, smul_add, smul_smul, neg_mul, neg_smul]
    abel
  rw [e, hv]
  exact this


/-- 2. and the reversed round's is i times it. -/
theorem the_reversed_rounds_slope_at_nought_is_i_times_the_momentum_on_the_maps (k : ℝ × ℝ × ℝ) :
    HasDerivAt (fun s : ℂ => roundBackM (kC s k)) (Complex.I • kDotG k) 0 := by
  have h2 := a_step_at_s_times_a_has_slope_minus_i_a_times_its_map_at_nought (-(k.2.1 : ℂ)) gY
  have h3 := a_step_at_s_times_a_has_slope_minus_i_a_times_its_map_at_nought (-(k.2.2 : ℂ)) gZ
  have h1 := a_step_at_s_times_a_has_slope_minus_i_a_times_its_map_at_nought (-(k.1 : ℂ)) gX
  have := (h2.fun_mul h3).fun_mul h1
  simp only [zero_mul, a_step_at_nought_is_one, Matrix.mul_one, Matrix.one_mul] at this
  have e : (fun s : ℂ => roundBackM (kC s k)) = fun s : ℂ => stepM (s * -(k.2.1 : ℂ)) gY * stepM (s * -(k.2.2 : ℂ)) gZ *
      stepM (s * -(k.1 : ℂ)) gX := by
    funext s; simp only [roundBackM, kC, mul_neg]
  have hv : Complex.I • kDotG k =
      -(Complex.I * -(k.2.1 : ℂ)) • gY + -(Complex.I * -(k.2.2 : ℂ)) • gZ + -(Complex.I * -(k.1 : ℂ)) • gX := by
    simp only [kDotG, smul_add, smul_smul, mul_neg, neg_neg]
    abel
  rw [e, hv]
  exact this

/-- 3. **The Dirac round's slope at nought is minus i times the Dirac Hamiltonian.** -/
theorem the_Dirac_rounds_slope_at_nought_is_minus_i_times_the_Dirac_Hamiltonian (μ : ℝ) (k : ℝ × ℝ × ℝ) :
    HasDerivAt (diracRound μ k) (-Complex.I • diracH μ k) 0 := by
  let E11 : M2 →ₗ[ℂ] M4 :=
    { toFun := fun X => fromBlocks X 0 0 0
      map_add' := fun X Y => by simp [fromBlocks_add]
      map_smul' := fun c X => by simp [fromBlocks_smul] }
  let E12 : M2 →ₗ[ℂ] M4 :=
    { toFun := fun X => fromBlocks 0 X 0 0
      map_add' := fun X Y => by simp [fromBlocks_add]
      map_smul' := fun c X => by simp [fromBlocks_smul] }
  let E21 : M2 →ₗ[ℂ] M4 :=
    { toFun := fun X => fromBlocks 0 0 X 0
      map_add' := fun X Y => by simp [fromBlocks_add]
      map_smul' := fun c X => by simp [fromBlocks_smul] }
  let E22 : M2 →ₗ[ℂ] M4 :=
    { toFun := fun X => fromBlocks 0 0 0 X
      map_add' := fun X Y => by simp [fromBlocks_add]
      map_smul' := fun c X => by simp [fromBlocks_smul] }
  have hl : HasDerivAt (fun s : ℂ => s * μ) (μ : ℂ) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).mul_const (μ : ℂ)
  have hc := (Complex.hasDerivAt_cos (0 * μ)).comp (0 : ℂ) hl
  have hs := (Complex.hasDerivAt_sin (0 * μ)).comp (0 : ℂ) hl
  have hA := hc.smul (the_rounds_slope_at_nought_is_minus_i_times_the_momentum_on_the_maps k)
  have hD := hc.smul (the_reversed_rounds_slope_at_nought_is_i_times_the_momentum_on_the_maps k)
  have hB := (hs.const_mul Complex.I).smul_const (1 : M2)
  have h11 := (LinearMap.toContinuousLinearMap E11).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hA
  have h12 := (LinearMap.toContinuousLinearMap E12).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hB
  have h21 := (LinearMap.toContinuousLinearMap E21).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hB
  have h22 := (LinearMap.toContinuousLinearMap E22).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hD
  have hsum := ((h11.fun_add h12).fun_add h21).fun_add h22
  have e : diracRound μ k = fun s : ℂ =>
      (LinearMap.toContinuousLinearMap E11) (Complex.cos (s * μ) • roundM (kC s k)) +
      (LinearMap.toContinuousLinearMap E12) ((Complex.I * Complex.sin (s * μ)) • (1 : M2)) +
      (LinearMap.toContinuousLinearMap E21) ((Complex.I * Complex.sin (s * μ)) • (1 : M2)) +
      (LinearMap.toContinuousLinearMap E22) (Complex.cos (s * μ) • roundBackM (kC s k)) := by
    funext s
    simp only [diracRound, LinearMap.coe_toContinuousLinearMap', E11, E12, E21, E22, LinearMap.coe_mk,
      AddHom.coe_mk, fromBlocks_add, add_zero, zero_add]
  rw [e]
  refine hsum.congr_deriv ?_
  have r0 : roundM (kC 0 k) = 1 := by simp [roundM, kC, a_step_at_nought_is_one]
  have b0 : roundBackM (kC 0 k) = 1 := by simp [roundBackM, kC, a_step_at_nought_is_one]
  simp only [LinearMap.coe_toContinuousLinearMap', E11, E12, E21, E22, LinearMap.coe_mk, AddHom.coe_mk,
    fromBlocks_add, add_zero, zero_add, Function.comp_apply, zero_mul, Complex.cos_zero, Complex.sin_zero, neg_zero,
    zero_smul, one_smul, one_mul, r0, b0, diracH, fromBlocks_smul, smul_neg, neg_smul]
  rw [fromBlocks_neg]
  simp only [neg_neg, smul_smul]


/-- 4. For unitaries, the n-th powers differ by at most n times the difference. -/
theorem for_unitaries_the_nth_powers_differ_by_at_most_n_times_the_difference {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [Nontrivial A]
    (a b : A) (ha : a ∈ unitary A) (hb : b ∈ unitary A) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      rw [pow_succ' a n, pow_succ' b n, mul_sub, sub_mul]; abel
    have hna : ‖a‖ = 1 := CStarRing.norm_of_mem_unitary ha
    have hnb : ‖b ^ n‖ = 1 := CStarRing.norm_of_mem_unitary (pow_mem hb n)
    rw [e]
    calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖ ≤ ‖a * (a ^ n - b ^ n)‖ + ‖(a - b) * b ^ n‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b ^ n‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = ‖a ^ n - b ^ n‖ + ‖a - b‖ := by rw [hna, hnb, one_mul, mul_one]
      _ ≤ n * ‖a - b‖ + ‖a - b‖ := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

/-- 4. **A unitary path through one with slope X at nought, taken at t over n and raised to the n, tends to exp(t X)**, when exp(r X) is unitary for real r. -/
theorem a_unitary_path_with_slope_X_at_nought_taken_at_t_over_n_to_the_n_tends_to_exp_t_X {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [CStarRing A]
    [Nontrivial A] (f : ℂ → A) (X : A) (hf0 : f 0 = 1) (hd : HasDerivAt f X 0) (hu : ∀ r : ℝ, f r ∈ unitary A)
    (hX : ∀ r : ℝ, NormedSpace.exp ((r : ℂ) • X) ∈ unitary A) (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => f ((t / n : ℝ) : ℂ) ^ n) Filter.atTop (nhds (NormedSpace.exp ((t : ℂ) • X))) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hEd : HasDerivAt (fun s : ℂ => NormedSpace.exp (s • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const' (𝕂 := ℂ) X 0
  have hg : HasDerivAt (fun s => f s - NormedSpace.exp (s • X)) 0 0 := by
    have := hd.fun_sub hEd
    rw [sub_self] at this
    exact this
  have hlo : (fun s => f s - NormedSpace.exp (s • X)) =o[nhds 0] (fun s : ℂ => s) := by
    rw [hasDerivAt_iff_isLittleO] at hg
    simpa [hf0] using hg
  have ht : Filter.Tendsto (fun n : ℕ => ((t / n : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat t)
    rw [Complex.ofReal_zero] at this
    exact this
  have h1 := hlo.comp_tendsto ht
  have h2 := (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℂ)) Filter.atTop).smul_isLittleO h1
  have h3 : (fun n : ℕ => (n : ℂ) • ((fun s : ℂ => s) ∘ fun n : ℕ => ((t / n : ℝ) : ℂ)) n) =O[Filter.atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound |t| ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, smul_eq_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_div, Nat.abs_cast, norm_one, mul_one]
    rw [mul_div_cancel₀ _ hn']
  have h5 := (Asymptotics.isLittleO_one_iff ℝ).mp (h2.trans_isBigO h3)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h6 := h5.norm
  rw [norm_zero] at h6
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_ h6
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpow : NormedSpace.exp (((t / n : ℝ) : ℂ) • X) ^ n = NormedSpace.exp ((t : ℂ) • X) := by
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2
    push_cast
    field_simp
  rw [← hpow]
  calc ‖f ((t / n : ℝ) : ℂ) ^ n - NormedSpace.exp (((t / n : ℝ) : ℂ) • X) ^ n‖ ≤
        n * ‖f ((t / n : ℝ) : ℂ) - NormedSpace.exp (((t / n : ℝ) : ℂ) • X)‖ :=
        for_unitaries_the_nth_powers_differ_by_at_most_n_times_the_difference _ _ (hu _) (by simpa using hX (t / n)) n
    _ = _ := by simp [norm_smul]


/-- 5. The momentum on the three maps is its own adjoint, -/
theorem the_momentum_on_the_three_maps_is_its_own_adjoint (k : ℝ × ℝ × ℝ) : (kDotG k)ᴴ = kDotG k := by
  simp [kDotG, conjTranspose_add, conjTranspose_smul, the_first_map_is_its_own_adjoint, the_second_map_is_its_own_adjoint, the_third_map_is_its_own_adjoint]

/-- 5. and so is the Dirac Hamiltonian. -/
theorem the_Dirac_Hamiltonian_is_its_own_adjoint (μ : ℝ) (k : ℝ × ℝ × ℝ) : (diracH μ k)ᴴ = diracH μ k := by
  simp [diracH, fromBlocks_conjTranspose, conjTranspose_smul, the_momentum_on_the_three_maps_is_its_own_adjoint]

/-- 6. The Dirac evolution is unitary at every real time. -/
theorem the_Dirac_evolution_is_unitary (μ : ℝ) (k : ℝ × ℝ × ℝ) (r : ℝ) :
    NormedSpace.exp ((r : ℂ) • (-Complex.I • diracH μ k)) ∈ unitary M4 := by
  let _ : NormedAlgebra ℚ M4 := NormedAlgebra.restrictScalars ℚ ℂ M4
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose, conjTranspose_smul, conjTranspose_smul, the_Dirac_Hamiltonian_is_its_own_adjoint]
  simp [Complex.conj_ofReal, smul_smul]

/-- 7. The Dirac round at nought is one. -/
theorem the_Dirac_round_at_nought_is_one (μ : ℝ) (k : ℝ × ℝ × ℝ) : diracRound μ k 0 = 1 := by
  simp [diracRound, roundM, roundBackM, kC, a_step_at_nought_is_one, fromBlocks_one]

/-- 8. **n Dirac rounds at t over n tend to the Dirac evolution through time t.** -/
theorem n_Dirac_rounds_at_t_over_n_tend_to_the_Dirac_evolution_through_t (μ : ℝ) (k : ℝ × ℝ × ℝ) (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => diracRound μ k ((t / n : ℝ) : ℂ) ^ n) Filter.atTop (nhds (diracEvol μ k t)) :=
  a_unitary_path_with_slope_X_at_nought_taken_at_t_over_n_to_the_n_tends_to_exp_t_X (diracRound μ k) _ (the_Dirac_round_at_nought_is_one μ k) (the_Dirac_rounds_slope_at_nought_is_minus_i_times_the_Dirac_Hamiltonian μ k)
    (at_every_real_momentum_and_mass_angle_the_Dirac_round_is_unitary μ k) (the_Dirac_evolution_is_unitary μ k) t

/-- 9. **The Dirac evolution solves the Dirac equation:** its slope in time is minus i times the Dirac Hamiltonian after it. -/
theorem the_Dirac_evolution_solves_the_Dirac_equation (μ : ℝ) (k : ℝ × ℝ × ℝ) (t : ℝ) :
    HasDerivAt (diracEvol μ k) ((-Complex.I • diracH μ k) * diracEvol μ k t) t := by
  have hE := hasDerivAt_exp_smul_const' (𝕂 := ℂ) (-Complex.I • diracH μ k) (t : ℂ)
  have := HasDerivAt.scomp t hE (Complex.ofRealCLM.hasDerivAt (x := t))
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at this
  exact this


/-- 10. At zero mass the hands decouple into the round and the round reversed. -/
theorem at_zero_mass_the_hands_decouple_into_the_round_and_the_round_reversed (k : ℝ × ℝ × ℝ) (s : ℂ) :
    diracRound 0 k s = fromBlocks (roundM (kC s k)) 0 0 (roundBackM (kC s k)) := by
  simp [diracRound]

end APFOne.DiracWalk
