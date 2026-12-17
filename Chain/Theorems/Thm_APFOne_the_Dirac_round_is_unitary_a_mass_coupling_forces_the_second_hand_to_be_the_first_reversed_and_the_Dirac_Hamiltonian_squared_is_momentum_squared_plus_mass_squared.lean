/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 760; research, record 196)
name: APFOne_the_Dirac_round_is_unitary_a_mass_coupling_forces_the_second_hand_to_be_the_first_reversed_and_the_Dirac_Hamiltonian_squared_is_momentum_squared_plus_mass_squared
title: The Dirac round is unitary, a mass coupling forces the second hand to be the first reversed, and the Dirac
 Hamiltonian squared is momentum squared plus mass squared
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 20:00 Pacific: "Here it comes. Proceed", after this seat named mass as
 the next target (16:03): coupling the two hands into a Dirac walk. Used: pass 757's symbol and one-axis steps;
 pass 758's relay three times.
status: PROVED, matrices on complex parts, the grid's tick with no links; research rows under record 196. No claim
 beyond the statement.
statement: (1) Each of the walk's maps done twice is nothing done; (2) each is its own adjoint; (3) any two
 anticommute. (4) A step at minus t undoes the step at t. (5) **The round reversed undoes the round**, at every
 complex momentum. (6) **At a real momentum the round's adjoint is the round reversed.** (7) **At every real momentum
 and mass angle the Dirac round is unitary.** (8) **A mass coupling forces the second hand to be the first
 reversed:** a round on each hand times cos, the hands coupled by i sin, is unitary with sin and cos not nought
 only if the second round is the first's adjoint. (9) **The Clifford relations:** the three alphas and beta each
 done twice are nothing done, and any two anticommute. (10) The Dirac Hamiltonian is the momentum on the alphas
 plus the mass on beta. (11) **Its square is the squared momentum plus the squared mass.** (12) **The round's
 matrix acts on a way's parts as the walk's symbol over the eighth turn.**
note: What it means. The two hands of pass 756 are the round and the round reversed. Coupling them at a place by a
 mass angle keeps every weight (7), and the coupling forces the partner (8): with any mass, the second hand must be
 the first run backwards. The generator is a Dirac Hamiltonian in chiral form: three alphas and a beta obeying the
 Clifford relations (9, 10), with energies plus and minus the root of momentum squared plus mass squared (11). By
 (12) the first hand's round is the walk of passes 757 and 758. WHAT IT DOES NOT SHOW. The mass's value (the angle
 per round is free); that the coupling's form (a common cos and an i sin at the place) is the only local one;
 links; makings; units; any weight read as a probability. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_TheWalksMapsAsMatricesTheRoundAndItsReverseTheDiracRoundCouplingTheTwoHandsByAMassAngleTheDiracHamiltonianAndItsEvolution
import Theorems.Thm_APFOne_as_the_grid_shrinks_rounds_of_the_walk_tend_to_the_Weyl_evolution_which_solves_the_Weyl_equation_and_in_the_Hadamard_frame_its_Hamiltonian_is_sigma_dot_k
set_option autoImplicit false

open APFOne.WeylStep
open Matrix

namespace APFOne.DiracWalk

/-- 1. Each of the walk's maps done twice is nothing done. -/
theorem the_first_map_done_twice_is_nothing_done : gX * gX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gX, Matrix.mul_apply, Fin.sum_univ_two]
/-- 1. -/
theorem the_second_map_done_twice_is_nothing_done : gY * gY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gY, Matrix.mul_apply, Fin.sum_univ_two]
/-- 1. -/
theorem the_third_map_done_twice_is_nothing_done : gZ * gZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gZ, Matrix.mul_apply, Fin.sum_univ_two]
/-- 2. Each map is its own adjoint. -/
theorem the_first_map_is_its_own_adjoint : gXᴴ = gX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gX]
/-- 2. -/
theorem the_second_map_is_its_own_adjoint : gYᴴ = gY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gY]
/-- 2. -/
theorem the_third_map_is_its_own_adjoint : gZᴴ = gZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gZ]
/-- 3. Any two of the maps anticommute. -/
theorem the_first_and_second_maps_anticommute : gX * gY = -(gY * gX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gX, gY, Matrix.mul_apply, Fin.sum_univ_two]
/-- 3. -/
theorem the_first_and_third_maps_anticommute : gX * gZ = -(gZ * gX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gX, gZ, Matrix.mul_apply, Fin.sum_univ_two]
/-- 3. -/
theorem the_second_and_third_maps_anticommute : gY * gZ = -(gZ * gY) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gY, gZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- 4. A step at minus t undoes the step at t, for every complex t. -/
theorem a_step_at_minus_t_undoes_the_step_at_t (t : ℂ) (g : M2) (hg : g * g = 1) : stepM (-t) g * stepM t g = 1 := by
  simp only [stepM, Complex.cos_neg, Complex.sin_neg, mul_neg, neg_smul, sub_neg_eq_add, add_mul, mul_sub,
    smul_mul_smul_comm, one_mul, mul_one, hg]
  have h := Complex.cos_sq_add_sin_sq t
  have e : Complex.cos t * Complex.cos t - Complex.I * Complex.sin t * (Complex.I * Complex.sin t) = 1 := by
    rw [← h]; ring_nf; rw [Complex.I_sq]; ring
  have hc : Complex.I * Complex.sin t * Complex.cos t = Complex.cos t * (Complex.I * Complex.sin t) := by ring
  rw [hc]
  calc _ = (Complex.cos t * Complex.cos t - Complex.I * Complex.sin t * (Complex.I * Complex.sin t)) • (1 : M2) := by
        module
    _ = 1 := by rw [e, one_smul]


/-- 5. **The round reversed undoes the round**, at every complex momentum. -/
theorem the_round_reversed_undoes_the_round (κ : ℂ × ℂ × ℂ) : roundBackM κ * roundM κ = 1 := by
  simp only [roundBackM, roundM, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (stepM (-κ.1) gX) (stepM κ.1 gX), a_step_at_minus_t_undoes_the_step_at_t _ _ the_first_map_done_twice_is_nothing_done, Matrix.one_mul,
    ← Matrix.mul_assoc (stepM (-κ.2.2) gZ) (stepM κ.2.2 gZ), a_step_at_minus_t_undoes_the_step_at_t _ _ the_third_map_done_twice_is_nothing_done, Matrix.one_mul,
    a_step_at_minus_t_undoes_the_step_at_t _ _ the_second_map_done_twice_is_nothing_done]

/-- 5. -/
theorem the_round_undoes_the_round_reversed (κ : ℂ × ℂ × ℂ) : roundM κ * roundBackM κ = 1 :=
  mul_eq_one_comm.mp (the_round_reversed_undoes_the_round κ)

/-- 6. At a real t, a step's adjoint is the step at minus t. -/
theorem at_a_real_t_a_steps_adjoint_is_the_step_at_minus_t (t : ℝ) (g : M2) (hg : gᴴ = g) : (stepM (t : ℂ) g)ᴴ = stepM (-(t : ℂ)) g := by
  simp only [stepM, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hg, Complex.cos_neg, Complex.sin_neg,
    star_mul', Complex.star_def, Complex.conj_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal,
    mul_neg, neg_mul, neg_smul, sub_neg_eq_add]

/-- 6. **At a real momentum the round's adjoint is the round reversed.** -/
theorem at_a_real_momentum_the_rounds_adjoint_is_the_round_reversed (r : ℝ) (k : ℝ × ℝ × ℝ) : (roundM (kC r k))ᴴ = roundBackM (kC r k) := by
  simp only [roundM, roundBackM, kC, conjTranspose_mul]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, at_a_real_t_a_steps_adjoint_is_the_step_at_minus_t _ _ the_first_map_is_its_own_adjoint,
    at_a_real_t_a_steps_adjoint_is_the_step_at_minus_t _ _ the_second_map_is_its_own_adjoint, at_a_real_t_a_steps_adjoint_is_the_step_at_minus_t _ _ the_third_map_is_its_own_adjoint, Matrix.mul_assoc]


/-- 7. **At every real momentum and mass angle the Dirac round is unitary.** -/
theorem at_every_real_momentum_and_mass_angle_the_Dirac_round_is_unitary (μ : ℝ) (k : ℝ × ℝ × ℝ) (r : ℝ) : diracRound μ k (r : ℂ) ∈ unitary M4 := by
  rw [← Matrix.unitaryGroup, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hR := at_a_real_momentum_the_rounds_adjoint_is_the_round_reversed r k
  have hRR : (roundBackM (kC r k))ᴴ = roundM (kC r k) := by rw [← hR, conjTranspose_conjTranspose]
  have hcs : Complex.cos ((r : ℂ) * μ) = ((Real.cos (r * μ) : ℝ) : ℂ) := by push_cast; ring_nf
  have hsn : Complex.sin ((r : ℂ) * μ) = ((Real.sin (r * μ) : ℝ) : ℂ) := by push_cast; ring_nf
  have hp : ((Real.cos (r * μ) : ℝ) : ℂ) * (Real.cos (r * μ) : ℝ) + ((Real.sin (r * μ) : ℝ) : ℂ) * (Real.sin (r * μ) : ℝ)
      = 1 := by
    have := Real.cos_sq_add_sin_sq (r * μ)
    exact_mod_cast (by nlinarith [this] : Real.cos (r * μ) * Real.cos (r * μ) + Real.sin (r * μ) * Real.sin (r * μ) = 1)
  simp only [diracRound, hcs, hsn, fromBlocks_conjTranspose, conjTranspose_smul, conjTranspose_one, hR, hRR,
    star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, fromBlocks_multiply, smul_mul_smul_comm,
    the_round_undoes_the_round_reversed, the_round_reversed_undoes_the_round, Matrix.one_mul, Matrix.mul_one]
  rw [← fromBlocks_one]
  congr 1
  · rw [← add_smul]
    convert one_smul ℂ (1 : M2) using 2
    linear_combination hp - ((Real.sin (r * μ) : ℂ) * (Real.sin (r * μ) : ℂ)) * Complex.I_sq
  · rw [← add_smul]
    convert zero_smul ℂ (roundM (kC (r : ℂ) k)) using 2
    ring
  · rw [← add_smul]
    convert zero_smul ℂ (roundBackM (kC (r : ℂ) k)) using 2
    ring
  · rw [← add_smul]
    convert one_smul ℂ (1 : M2) using 2
    linear_combination hp - ((Real.sin (r * μ) : ℂ) * (Real.sin (r * μ) : ℂ)) * Complex.I_sq


/-- 8. **A mass coupling forces the second hand to be the first reversed:** if a round on the first hand times cos, a round on the second times cos, and the hands coupled by i sin, is unitary with sin and cos not nought, the second round is the first's adjoint. -/
theorem a_mass_coupling_forces_the_second_hand_to_be_the_first_reversed (c s : ℝ) (hc : c ≠ 0) (hs : s ≠ 0) (A B : M2)
    (h : Matrix.fromBlocks ((c : ℂ) • A) ((Complex.I * s) • (1 : M2)) ((Complex.I * s) • (1 : M2)) ((c : ℂ) • B) *
      (Matrix.fromBlocks ((c : ℂ) • A) ((Complex.I * s) • (1 : M2)) ((Complex.I * s) • (1 : M2)) ((c : ℂ) • B))ᴴ = 1) :
    B = Aᴴ := by
  simp only [fromBlocks_conjTranspose, conjTranspose_smul, conjTranspose_one, star_mul', Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, fromBlocks_multiply, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one] at h
  rw [← fromBlocks_one] at h
  obtain ⟨-, hB, -, -⟩ := Matrix.fromBlocks_inj.mp h
  have hne : Complex.I * (s : ℂ) * (c : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, hs, hc]
  have h2 : (Complex.I * (s : ℂ) * (c : ℂ)) • (Bᴴ - A) = 0 := by
    rw [← hB, smul_sub]; module
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hne
  · rw [← conjTranspose_conjTranspose B, sub_eq_zero.mp h3]

/-- 9. **The Clifford relations:** each alpha done twice is nothing done, -/
theorem a_maps_alpha_done_twice_is_nothing_done (g : M2) (hg : g * g = 1) : alphaM g * alphaM g = 1 := by
  simp [alphaM, fromBlocks_multiply, hg, fromBlocks_one]

/-- 9. two anticommuting maps give anticommuting alphas, -/
theorem two_anticommuting_maps_give_anticommuting_alphas (g h : M2) (hgh : g * h = -(h * g)) : alphaM g * alphaM h = -(alphaM h * alphaM g) := by
  simp [alphaM, fromBlocks_multiply, hgh, fromBlocks_neg]

/-- 9. each alpha anticommutes with beta, -/
theorem each_alpha_anticommutes_with_beta (g : M2) : alphaM g * betaM = -(betaM * alphaM g) := by
  simp [alphaM, betaM, fromBlocks_multiply, fromBlocks_neg]

/-- 9. and beta done twice is nothing done. -/
theorem beta_done_twice_is_nothing_done : betaM * betaM = 1 := by
  simp [betaM, fromBlocks_multiply, fromBlocks_one]

/-- 10. The Dirac Hamiltonian is the momentum on the three alphas plus the mass on beta. -/
theorem the_Dirac_Hamiltonian_is_the_momentum_on_the_alphas_plus_the_mass_on_beta (μ : ℝ) (k : ℝ × ℝ × ℝ) :
    diracH μ k = (k.1 : ℂ) • alphaM gX + (k.2.1 : ℂ) • alphaM gY + (k.2.2 : ℂ) • alphaM gZ + (μ : ℂ) • betaM := by
  simp only [diracH, alphaM, betaM, kDotG, fromBlocks_smul, fromBlocks_add, smul_zero, add_zero, zero_add, smul_neg,
    neg_add, smul_one_eq_diagonal]
  congr 1 <;> simp

/-- 11. The momentum on the three maps, squared, is its squared length. -/
theorem the_momentum_on_the_three_maps_squared_is_its_squared_length (k : ℝ × ℝ × ℝ) :
    kDotG k * kDotG k = (((k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 : ℝ) : ℂ)) • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kDotG, gX, gY, gZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]

/-- 11. **The Dirac Hamiltonian squared is the squared momentum plus the squared mass:** its energies are plus and minus the root. -/
theorem the_Dirac_Hamiltonian_squared_is_the_squared_momentum_plus_the_squared_mass (μ : ℝ) (k : ℝ × ℝ × ℝ) :
    diracH μ k * diracH μ k = (((k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 + μ ^ 2 : ℝ) : ℂ)) • (1 : M4) := by
  simp only [diracH, fromBlocks_multiply, the_momentum_on_the_three_maps_squared_is_its_squared_length, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, neg_mul,
    mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul]
  rw [← fromBlocks_one, fromBlocks_smul]
  congr 1
  · rw [← add_smul]; congr 1; push_cast; ring
  · simp
  · simp
  · rw [← add_smul]; congr 1; push_cast; ring

/-- 12. A step's matrix acts as half the one-axis step of pass 757. -/
theorem a_step_matrix_acts_as_half_the_one_axis_step (t : ℂ) (G : C2 → C2) (g : M2) (hG : ∀ w, toVec (G w) = g *ᵥ toVec w) (w : C2) :
    stepM t g *ᵥ toVec w = toVec ((2 : ℂ)⁻¹ * (cStep t G w).1, (2 : ℂ)⁻¹ * (cStep t G w).2) := by
  rw [a_one_axis_step_is_twice_cos_less_i_sin_times_its_map]
  have h := hG w
  simp only [stepM, sub_mulVec, smul_mulVec, one_mulVec, ← h]
  ext i; fin_cases i <;> simp [toVec] <;> ring

/-- 12. Each map's matrix acts as the map. -/
theorem the_first_maps_matrix_acts_as_the_first_map (w : C2) : toVec (cGx w) = gX *ᵥ toVec w := by
  ext i; fin_cases i <;> simp [toVec, gX, cGx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- 12. -/
theorem the_second_maps_matrix_acts_as_the_second_map (w : C2) : toVec (cGy w) = gY *ᵥ toVec w := by
  ext i; fin_cases i <;> simp [toVec, gY, cGy, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- 12. -/
theorem the_third_maps_matrix_acts_as_the_third_map (w : C2) : toVec (cGz w) = gZ *ᵥ toVec w := by
  ext i; fin_cases i <;> simp [toVec, gZ, cGz, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- 12. A one-axis step commutes with a common multiple. -/
theorem a_one_axis_step_commutes_with_a_common_multiple (t c : ℂ) (G : C2 → C2)
    (hG : ∀ a b : ℂ, G (c * a, c * b) = (c * (G (a, b)).1, c * (G (a, b)).2)) (a b : ℂ) :
    cStep t G (c * a, c * b) = (c * (cStep t G (a, b)).1, c * (cStep t G (a, b)).2) := by
  simp only [cStep, hG, Prod.mk.injEq]
  constructor <;> ring

/-- 12. **The round's matrix acts on a way's parts as the walk's symbol over the eighth turn.** -/
theorem the_rounds_matrix_acts_as_the_symbol_over_the_eighth_turn (κ : ℂ × ℂ × ℂ) (v : C2) :
    roundM κ *ᵥ toVec v = toVec ((2 + 2 * Complex.I)⁻¹ * (symb κ v).1, (2 + 2 * Complex.I)⁻¹ * (symb κ v).2) := by
  have h5 := the_symbol_eight_times_is_the_eighth_turn_after_three_one_axis_steps κ v
  rw [APFOne.WeylLimit.the_relay_three_times_is_the_eighth_turn_on_complex_parts, Prod.mk.injEq] at h5
  have hne : (2 + 2 * Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have lx : ∀ a b : ℂ, cGx ((2 : ℂ)⁻¹ * a, 2⁻¹ * b) = (2⁻¹ * (cGx (a, b)).1, 2⁻¹ * (cGx (a, b)).2) := by
    intro a b; simp [cGx]
  have lz : ∀ a b : ℂ, cGz ((2 : ℂ)⁻¹ * a, 2⁻¹ * b) = (2⁻¹ * (cGz (a, b)).1, 2⁻¹ * (cGz (a, b)).2) := by
    intro a b; simp [cGz]
  rw [roundM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, a_step_matrix_acts_as_half_the_one_axis_step _ cGy gY the_second_maps_matrix_acts_as_the_second_map,
    a_step_matrix_acts_as_half_the_one_axis_step _ cGz gZ the_third_maps_matrix_acts_as_the_third_map, a_one_axis_step_commutes_with_a_common_multiple _ _ cGz lz, Prod.mk.eta, a_step_matrix_acts_as_half_the_one_axis_step _ cGx gX the_first_maps_matrix_acts_as_the_first_map,
    a_one_axis_step_commutes_with_a_common_multiple _ _ cGx lx, a_one_axis_step_commutes_with_a_common_multiple _ _ cGx lx, Prod.mk.eta]
  congr 1
  simp only [Prod.mk.injEq]
  constructor
  · rw [eq_inv_mul_iff_mul_eq₀ hne]
    linear_combination (1 / 8 : ℂ) * h5.1.symm
  · rw [eq_inv_mul_iff_mul_eq₀ hne]
    linear_combination (1 / 8 : ℂ) * h5.2.symm

end APFOne.DiracWalk
