/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_the_walks_second_node_is_the_mirror_hand_and_a_sign_by_the_count_times_the_third_map_couples_the_hands_with_an_exact_gap_at_rest
title: The walk's second node is the mirror hand, and a sign by the count times the third map couples the hands,
 with an exact gap at rest
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 21:21 Pacific: "guage couples the two hands"; 21:29: "yes", to "Shall I
 type this in Lean as a research packet and send it to the builder?"
status: PROVED (standard axioms).
statement: in words. Row 1655's round `roundM` at momentum κ; a quarter turn is π/2; K is a quarter turn in every
 axis.
 1. A step a quarter turn on is minus i times its map, before it: stepM (t + π/2) g = (−i g) (stepM t g), g g = 1.
 2. The mirror, exactly: roundM (a + π/2, b + π/2, c + π/2) = roundM (a, b, −c).
 3. The round is one at no momentum and at K: the walk has a second node. It is minus one at 2K and at 3K.
 4. Along each axis from each node the round is one step of that axis's map, except that from the second node the
    third map's step is reversed. The second node is the mirror hand.
 5. The coupling map: a 2-by-2 matrix that anticommutes with gX and gY and commutes with gZ is a number times gZ,
    and every number times gZ does so.
 6. The mass step at each place, cos μ + i sin μ b gZ with b = 1 or b = −1, is unitary.
 7. The sign by the count: ((1 − i) iⁿ + (1 + i) i⁻ⁿ) / 2 is 1 when n mod 4 is 0 or 1, and −1 when it is 2 or 3.
    It is the Hermitian part of the turn iⁿ.
 8. Times a plane wave e^{iφ}, that sign is (1 − i)/2 times the wave moved on by (π/2) n, plus (1 + i)/2 times the
    wave moved back by (π/2) n.
 9. On the four plane waves k, k + K, k + 2K, k + 3K at rest, where the round is 1, 1, −1, −1, the round times the
    mass step, in one sign of the third map, is the stated 4-by-4 matrix Q (j = i, c = cos μ, s = sin μ).
 10. U⁴ − 2(1 − s²) U² + 1 = 0 (through U², computed exactly).
 10′. So every level λ of Q has λ⁴ − 2(1 − s²) λ² + 1 = 0, and when s is not nought, λ² is not one: no level sits
    at nought or at a half turn.
 11. A level e^{iE}, with s = sin μ real, has sin² E = sin² μ / 2. That is the gap at rest: sin m = |sin μ| / √2.
note: What it shows. The walk's own second node is the mirror hand. A mass step built from the sign by the count,
 the Hermitian part of the turn that carries one node to the other, and the third map is unitary, and at rest it
 opens an exact gap. Why the third map: the slopes are (gX, gY, gZ) at the first node and (gX, gY, −gZ) at the
 second (statement 4); a Dirac mass block C needs C h + h′ C = 0 for each pair, which is statement 5. The other
 sign of the third map is statement 10 with −s. What it does not show. (a) The reading of the place-wise step on
 plane waves as statement 9's matrix is by hand from statement 8. (b) The Dirac relation away from rest is
 numerics only (Sib, 15 December, 21:27: v² from 0.989 to 0.998 over 20 directions at μ = 0.01; the zone's lowest
 level equals the gap at rest at μ = 0.1 and 0.3). (c) That the step is a word of the world. (d) The mass's value.
 (e) The continuum. The turn is used as a step, not as a gauge field on the links: a gauge field on the links
 couples nothing, and no quarter-turn staggering added into the round keeps it unitary (numerics, best residual
 1.87). This is not the Yang–Mills mass gap: the field is free and a fermion, the mass is chosen, and the gauge is
 abelian and used as a step. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here
 says a trace, a weight or a share is a probability.
-/
import Theorems.Thm_APFOne_the_Dirac_round_is_unitary_a_mass_coupling_forces_the_second_hand_to_be_the_first_reversed_and_the_Dirac_Hamiltonian_squared_is_momentum_squared_plus_mass_squared

set_option autoImplicit false

namespace APFSib.MirrorNode

open APFOne.WeylStep APFOne.DiracWalk Matrix Complex

/-- **1.** A step a quarter turn on is minus i times its map, before the step. -/
theorem a_step_a_quarter_turn_on_is_minus_i_times_its_map_before_it (t : ℂ) (g : M2) (hg : g * g = 1) :
    stepM (t + (Real.pi : ℂ) / 2) g = (-I • g) * stepM t g := by
  have e : (-I • g) * stepM t g = (-Complex.sin t) • (1 : M2) - (I * Complex.cos t) • g := by
    rw [stepM, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hg, smul_smul,
      smul_smul]
    have h1 : I * Complex.sin t * -I = Complex.sin t := by
      ring_nf
      rw [Complex.I_sq]
      ring
    have h2 : Complex.cos t * -I = -(I * Complex.cos t) := by ring
    rw [h1, h2, neg_smul, neg_smul]
    abel
  rw [e, stepM, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two]

/-- **2.** The mirror: the round a quarter turn on in every axis is the round with the third momentum reversed. -/
theorem the_round_a_quarter_turn_on_in_every_axis_is_the_round_with_the_third_momentum_reversed (a b c : ℂ) :
    roundM (a + (Real.pi : ℂ) / 2, b + (Real.pi : ℂ) / 2, c + (Real.pi : ℂ) / 2) = roundM (a, b, -c) := by
  simp only [roundM, stepM, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two, Complex.cos_neg,
    Complex.sin_neg]
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, gX, gY, gZ] <;> ring_nf <;>
    simp only [Complex.I_sq, hI3, Complex.I_pow_four] <;> ring

/-- A step at no momentum does nothing. -/
theorem a_step_at_no_momentum_is_one (g : M2) : stepM 0 g = 1 := by
  simp [stepM]

/-- **3.** The round is one at no momentum and at a quarter turn in every axis. -/
theorem the_round_is_one_at_no_momentum_and_at_a_quarter_turn_in_every_axis :
    roundM (0, 0, 0) = 1 ∧
      roundM ((Real.pi : ℂ) / 2, (Real.pi : ℂ) / 2, (Real.pi : ℂ) / 2) = 1 := by
  have h0 : roundM (0, 0, 0) = 1 := by simp [roundM, a_step_at_no_momentum_is_one]
  refine ⟨h0, ?_⟩
  have := the_round_a_quarter_turn_on_in_every_axis_is_the_round_with_the_third_momentum_reversed 0 0 0
  simp only [zero_add, neg_zero] at this
  rw [this, h0]

/-- **4.** Along each axis from each node the round is one step; from the second node the third is reversed. -/
theorem along_each_axis_from_each_node_the_round_is_one_step_and_the_second_node_reverses_the_third (t : ℂ) :
    roundM (t, 0, 0) = stepM t gX ∧ roundM (0, t, 0) = stepM t gY ∧ roundM (0, 0, t) = stepM t gZ ∧
      roundM (t + (Real.pi : ℂ) / 2, (Real.pi : ℂ) / 2, (Real.pi : ℂ) / 2) = stepM t gX ∧
      roundM ((Real.pi : ℂ) / 2, t + (Real.pi : ℂ) / 2, (Real.pi : ℂ) / 2) = stepM t gY ∧
      roundM ((Real.pi : ℂ) / 2, (Real.pi : ℂ) / 2, t + (Real.pi : ℂ) / 2) = stepM (-t) gZ := by
  have m := the_round_a_quarter_turn_on_in_every_axis_is_the_round_with_the_third_momentum_reversed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [roundM, a_step_at_no_momentum_is_one]
  · simp [roundM, a_step_at_no_momentum_is_one]
  · simp [roundM, a_step_at_no_momentum_is_one]
  · have := m t 0 0
    simp only [zero_add, neg_zero] at this
    rw [this]
    simp [roundM, a_step_at_no_momentum_is_one]
  · have := m 0 t 0
    simp only [zero_add, neg_zero] at this
    rw [this]
    simp [roundM, a_step_at_no_momentum_is_one]
  · have := m 0 0 t
    simp only [zero_add] at this
    rw [this]
    simp [roundM, a_step_at_no_momentum_is_one]

/-- **5.** The coupling map: anticommuting with the first and second maps and commuting with the third is being a
number times the third map. -/
theorem the_coupling_map_is_a_number_times_the_third_map (C : M2) :
    (C * gX = -(gX * C) ∧ C * gY = -(gY * C) ∧ C * gZ = gZ * C) ↔ ∃ a : ℂ, C = a • gZ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨C 0 1, ?_⟩
    have e00 := congrFun (congrFun h1 0) 0
    have e11 := congrFun (congrFun h1 1) 1
    have f00 := congrFun (congrFun h3 0) 0
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two] at e00 e11 f00
    simp [gX, gZ] at e00 e11 f00
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gZ]
    · linear_combination e00 / 2
    · linear_combination -f00
    · linear_combination -e11 / 2
  · rintro ⟨a, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, gX, gY, gZ] <;> ring

/-- The mass step, for any self-conjugate numbers c, s, b with c² + s² = 1 and b² = 1, is unitary. -/
theorem a_mass_step_with_self_conjugate_parts_is_unitary (c s b : ℂ) (hc' : star c = c) (hs' : star s = s)
    (hb' : star b = b) (hc : c ^ 2 + s ^ 2 = 1) (hb : b ^ 2 = 1) :
    (c • (1 : M2) + (I * s * b) • gZ) ∈ unitary M2 := by
  have hI : I ^ 2 = -1 := Complex.I_sq
  have hc'' : (starRingEnd ℂ) c = c := hc'
  have hs'' : (starRingEnd ℂ) s = s := hs'
  have hb'' : (starRingEnd ℂ) b = b := hb'
  rw [Unitary.mem_iff]
  constructor <;> rw [Matrix.star_eq_conjTranspose] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, gZ, hc'', hs'', hb''] <;>
    first | ring1 | linear_combination hc + s ^ 2 * hb - s ^ 2 * b ^ 2 * hI

/-- **6.** The mass step at each place is unitary. -/
theorem the_mass_step_at_each_place_is_unitary (μ b : ℝ) (hb : b ^ 2 = 1) :
    ((Real.cos μ : ℂ) • (1 : M2) + (I * (Real.sin μ : ℂ) * (b : ℂ)) • gZ) ∈ unitary M2 :=
  a_mass_step_with_self_conjugate_parts_is_unitary _ _ _ (Complex.conj_ofReal _) (Complex.conj_ofReal _)
    (Complex.conj_ofReal _) (by exact_mod_cast Real.cos_sq_add_sin_sq μ) (by exact_mod_cast hb)

/-- **7.** The sign by the count is the Hermitian part of the quarter turn iⁿ. -/
theorem the_sign_by_the_count_is_the_hermitian_part_of_the_quarter_turn (n : ℤ) :
    ((1 - I) * I ^ n + (1 + I) * I ^ (-n)) / 2 = if n % 4 < 2 then (1 : ℂ) else -1 := by
  have hI4 : I ^ (4 : ℤ) = 1 := by rw [zpow_ofNat]; exact Complex.I_pow_four
  have key : ∀ m : ℤ, I ^ m = I ^ (m % 4) := by
    intro m
    conv_lhs => rw [← Int.emod_add_mul_ediv m 4]
    rw [zpow_add₀ Complex.I_ne_zero, zpow_mul, hI4, one_zpow, mul_one]
  have hneg : (-n) % 4 = (4 - n % 4) % 4 := by omega
  have h0 : 0 ≤ n % 4 := Int.emod_nonneg n (by norm_num)
  have h4 : n % 4 < 4 := Int.emod_lt_of_pos n (by norm_num)
  rw [key n, key (-n), hneg]
  generalize n % 4 = r at h0 h4 ⊢
  interval_cases r
  · norm_num
  · norm_num
    ring_nf
    simp only [Complex.I_sq]
    ring
  · norm_num
    ring_nf
  · norm_num
    ring_nf
    simp only [Complex.I_sq]

/-- **8.** The sign by the count, times a plane wave, is half of (1 − i) times the wave moved a quarter turn on per
count, plus half of (1 + i) times the wave moved a quarter turn back. -/
theorem the_sign_by_the_count_moves_a_plane_wave_a_quarter_turn_each_way (n : ℤ) (φ : ℂ) :
    (if n % 4 < 2 then (1 : ℂ) else -1) * Complex.exp (φ * I) =
      (1 - I) / 2 * Complex.exp ((φ + (Real.pi : ℂ) / 2 * n) * I) +
        (1 + I) / 2 * Complex.exp ((φ - (Real.pi : ℂ) / 2 * n) * I) := by
  have e1 : Complex.exp ((φ + (Real.pi : ℂ) / 2 * n) * I) = Complex.exp (φ * I) * I ^ n := by
    rw [add_mul, Complex.exp_add,
      show (Real.pi : ℂ) / 2 * n * I = (n : ℂ) * ((Real.pi : ℂ) / 2 * I) by ring, Complex.exp_int_mul,
      Complex.exp_pi_div_two_mul_I]
  have e2 : Complex.exp ((φ - (Real.pi : ℂ) / 2 * n) * I) = Complex.exp (φ * I) * I ^ (-n) := by
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add,
      show -((Real.pi : ℂ) / 2 * n * I) = ((-n : ℤ) : ℂ) * ((Real.pi : ℂ) / 2 * I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]
  rw [e1, e2, ← the_sign_by_the_count_is_the_hermitian_part_of_the_quarter_turn n]
  ring

/-- The round at a half turn and at three quarter turns in every axis is minus one. -/
theorem the_round_is_minus_one_at_a_half_turn_and_at_three_quarter_turns_in_every_axis :
    roundM ((Real.pi : ℂ), (Real.pi : ℂ), (Real.pi : ℂ)) = -1 ∧
      roundM ((Real.pi : ℂ) + (Real.pi : ℂ) / 2, (Real.pi : ℂ) + (Real.pi : ℂ) / 2,
        (Real.pi : ℂ) + (Real.pi : ℂ) / 2) = -1 := by
  have hp : ∀ g : M2, stepM (Real.pi : ℂ) g = -1 := by
    intro g; simp [stepM, Complex.cos_pi, Complex.sin_pi]
  have hm : ∀ g : M2, stepM (-(Real.pi : ℂ)) g = -1 := by
    intro g; simp [stepM, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi, Complex.sin_pi]
  refine ⟨?_, ?_⟩
  · simp [roundM, hp]
  · rw [the_round_a_quarter_turn_on_in_every_axis_is_the_round_with_the_third_momentum_reversed]
    simp [roundM, hp, hm]

/-- The shift of the four plane waves, cubed, is the shift back. -/
theorem the_shift_of_the_four_waves_cubed_is_the_shift_back :
    (!![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℂ) ^ 3 =
      !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four]

/-- **9.** The round at rest on the four plane waves k, k + K, k + 2K, k + 3K (K a quarter turn in every axis; the
rest round one, one, minus one, minus one there), times the mass step whose sign by the count moves each wave a
quarter turn on (the shift) and a quarter turn back (the shift cubed), in one sign of the third map. With j = i,
c = cos μ and s = sin μ, it is this matrix. -/
theorem the_four_mode_round_at_rest_is_the_rest_round_times_the_mass_step (j c s : ℂ) :
    (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] : Matrix (Fin 4) (Fin 4) ℂ) *
        (c • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
          (j * s) • (((1 - j) / 2) • (!![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℂ) +
            ((1 + j) / 2) • (!![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℂ))) =
      !![c, j * s * ((1 + j) / 2), 0, j * s * ((1 - j) / 2);
        j * s * ((1 - j) / 2), c, j * s * ((1 + j) / 2), 0;
        0, -(j * s * ((1 - j) / 2)), -c, -(j * s * ((1 + j) / 2));
        -(j * s * ((1 + j) / 2)), 0, -(j * s * ((1 - j) / 2)), -c] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

/-- **10a.** That round, squared, is this matrix, for any j with j² = −1 and c² + s² = 1. -/
theorem the_four_mode_round_at_rest_squared (j c s : ℂ) (hj : j ^ 2 = -1) (hcs : c ^ 2 + s ^ 2 = 1) :
    (!![c, j * s * ((1 + j) / 2), 0, j * s * ((1 - j) / 2);
        j * s * ((1 - j) / 2), c, j * s * ((1 + j) / 2), 0;
        0, -(j * s * ((1 - j) / 2)), -c, -(j * s * ((1 + j) / 2));
        -(j * s * ((1 + j) / 2)), 0, -(j * s * ((1 - j) / 2)), -c] : Matrix (Fin 4) (Fin 4) ℂ) *
      (!![c, j * s * ((1 + j) / 2), 0, j * s * ((1 - j) / 2);
        j * s * ((1 - j) / 2), c, j * s * ((1 + j) / 2), 0;
        0, -(j * s * ((1 - j) / 2)), -c, -(j * s * ((1 + j) / 2));
        -(j * s * ((1 + j) / 2)), 0, -(j * s * ((1 - j) / 2)), -c] : Matrix (Fin 4) (Fin 4) ℂ) =
      !![1 - s ^ 2, c * s * (j - 1), -(j * s ^ 2), 0;
        c * s * (j + 1), 1 - s ^ 2, 0, j * s ^ 2;
        -(j * s ^ 2), 0, 1 - s ^ 2, c * s * (j - 1);
        0, j * s ^ 2, c * s * (j + 1), 1 - s ^ 2] := by
  ext a b
  fin_cases a <;> fin_cases b
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (1) * hcs
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (c*s) * hj
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (j*s^2) * hj
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    ring1
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (-c*s) * hj
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (1) * hcs
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    ring1
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (-j*s^2) * hj
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (j*s^2) * hj
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    ring1
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (1) * hcs
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (c*s) * hj
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    ring1
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (-j*s^2) * hj
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (-c*s) * hj
  · simp [Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (1) * hcs

/-- **10.** That round satisfies U⁴ − 2(1 − s²) U² + 1 = 0, for any j with j² = −1 and c² + s² = 1. -/
theorem the_four_mode_round_at_rest_satisfies_its_gap_polynomial (j c s : ℂ) (hj : j ^ 2 = -1)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    (!![c, j * s * ((1 + j) / 2), 0, j * s * ((1 - j) / 2);
        j * s * ((1 - j) / 2), c, j * s * ((1 + j) / 2), 0;
        0, -(j * s * ((1 - j) / 2)), -c, -(j * s * ((1 + j) / 2));
        -(j * s * ((1 + j) / 2)), 0, -(j * s * ((1 - j) / 2)), -c] : Matrix (Fin 4) (Fin 4) ℂ) ^ 4 - (2 * (1 - s ^ 2)) •
      (!![c, j * s * ((1 + j) / 2), 0, j * s * ((1 - j) / 2);
        j * s * ((1 - j) / 2), c, j * s * ((1 + j) / 2), 0;
        0, -(j * s * ((1 - j) / 2)), -c, -(j * s * ((1 + j) / 2));
        -(j * s * ((1 + j) / 2)), 0, -(j * s * ((1 - j) / 2)), -c] : Matrix (Fin 4) (Fin 4) ℂ) ^ 2 + 1 = 0 := by
  have e2 := the_four_mode_round_at_rest_squared j c s hj hcs
  have p4 : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, M ^ 4 = (M * M) * (M * M) := fun M => by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have p2 : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, M ^ 2 = M * M := fun M => pow_two M
  rw [p4, p2, e2]
  ext a b
  fin_cases a <;> fin_cases b
  · simp
    linear_combination (s^2*(j - 1)*(j + 1)) * hcs + (s^2) * hj
  · simp
    ring1
  · simp
    ring1
  · simp
    ring1
  · simp
    ring1
  · simp
    linear_combination (s^2*(j - 1)*(j + 1)) * hcs + (s^2) * hj
  · simp
    ring1
  · simp
    ring1
  · simp
    ring1
  · simp
    ring1
  · simp
    linear_combination (s^2*(j - 1)*(j + 1)) * hcs + (s^2) * hj
  · simp
    ring1
  · simp
    ring1
  · simp
    ring1
  · simp
    ring1
  · simp
    linear_combination (s^2*(j - 1)*(j + 1)) * hcs + (s^2) * hj

/-- **10′.** So every level λ of that round satisfies λ⁴ − 2(1 − s²) λ² + 1 = 0, and when s is not nought no level is
one or minus one squared: no level sits at nought or at a half turn. -/
theorem every_level_of_the_four_mode_round_at_rest_is_off_nought (j c s : ℂ) (hj : j ^ 2 = -1)
    (hcs : c ^ 2 + s ^ 2 = 1) (lam : ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0)
    (hU : (!![c, j * s * ((1 + j) / 2), 0, j * s * ((1 - j) / 2);
        j * s * ((1 - j) / 2), c, j * s * ((1 + j) / 2), 0;
        0, -(j * s * ((1 - j) / 2)), -c, -(j * s * ((1 + j) / 2));
        -(j * s * ((1 + j) / 2)), 0, -(j * s * ((1 - j) / 2)), -c] : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ v = lam • v) :
    lam ^ 4 - 2 * (1 - s ^ 2) * lam ^ 2 + 1 = 0 ∧ (s ≠ 0 → lam ^ 2 ≠ 1) := by
  set Q : Matrix (Fin 4) (Fin 4) ℂ := !![c, j * s * ((1 + j) / 2), 0, j * s * ((1 - j) / 2);
        j * s * ((1 - j) / 2), c, j * s * ((1 + j) / 2), 0;
        0, -(j * s * ((1 - j) / 2)), -c, -(j * s * ((1 + j) / 2));
        -(j * s * ((1 + j) / 2)), 0, -(j * s * ((1 - j) / 2)), -c] with hUdef
  have hP : Q ^ 4 - (2 * (1 - s ^ 2)) • Q ^ 2 + 1 = 0 :=
    the_four_mode_round_at_rest_satisfies_its_gap_polynomial j c s hj hcs
  have h2 : (Q ^ 2) *ᵥ v = lam ^ 2 • v := by
    rw [pow_two, ← Matrix.mulVec_mulVec, hU, Matrix.mulVec_smul, hU, smul_smul, pow_two]
  have h4 : (Q ^ 4) *ᵥ v = lam ^ 4 • v := by
    rw [show Q ^ 4 = Q ^ 2 * Q ^ 2 by rw [← pow_add], ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h2,
      smul_smul, ← pow_add]
  have hq : (lam ^ 4 - 2 * (1 - s ^ 2) * lam ^ 2 + 1) • v = 0 := by
    have e : (Q ^ 4 - (2 * (1 - s ^ 2)) • Q ^ 2 + 1) *ᵥ v =
        (lam ^ 4 - 2 * (1 - s ^ 2) * lam ^ 2 + 1) • v := by
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, h2, h4, Matrix.one_mulVec, add_smul, sub_smul,
        one_smul]
      simp only [mul_smul]
    rw [← e, hP, Matrix.zero_mulVec]
  have hq' : lam ^ 4 - 2 * (1 - s ^ 2) * lam ^ 2 + 1 = 0 := by
    rcases smul_eq_zero.mp hq with h | h
    · exact h
    · exact absurd h hv
  refine ⟨hq', fun hs h1 => hs ?_⟩
  have : lam ^ 4 = 1 := by rw [show lam ^ 4 = (lam ^ 2) ^ 2 by ring, h1, one_pow]
  rw [this, h1] at hq'
  have : s ^ 2 = 0 := by linear_combination hq' / 2
  exact pow_eq_zero_iff (by norm_num) |>.mp this

/-- **11.** A level e^(iE) at rest, with s = sin μ real, has sin² E = sin² μ / 2: the gap. -/
theorem a_level_at_rest_has_sine_squared_half_the_mass_sine_squared (E σ : ℝ)
    (h : Complex.exp (E * I) ^ 4 - 2 * (1 - (σ : ℂ) ^ 2) * Complex.exp (E * I) ^ 2 + 1 = 0) :
    Real.sin E ^ 2 = σ ^ 2 / 2 := by
  have hz : Complex.exp (E * I) ≠ 0 := Complex.exp_ne_zero _
  have hz2 : Complex.exp (E * I) ^ 2 = Complex.exp ((2 * E : ℝ) * I) := by
    rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  have hzm : (Complex.exp (E * I) ^ 2)⁻¹ = Complex.exp (-((2 * E : ℝ) * I)) := by
    rw [hz2, Complex.exp_neg]
  have hsum : Complex.exp (E * I) ^ 2 + (Complex.exp (E * I) ^ 2)⁻¹ = 2 * (1 - (σ : ℂ) ^ 2) := by
    have hz2' : Complex.exp (E * I) ^ 2 ≠ 0 := pow_ne_zero 2 hz
    field_simp
    linear_combination h
  have hcosC : Complex.cos ((2 * E : ℝ) : ℂ) = 1 - (σ : ℂ) ^ 2 := by
    rw [Complex.cos, ← hz2, show -((2 * E : ℝ) : ℂ) * I = -((2 * E : ℝ) * I) by ring, ← hzm]
    linear_combination hsum / 2
  have hcos : Real.cos (2 * E) = 1 - σ ^ 2 := by
    have := hcosC
    rw [← Complex.ofReal_cos] at this
    exact_mod_cast this
  rw [Real.cos_two_mul] at hcos
  nlinarith [Real.sin_sq_add_cos_sq E]

end APFSib.MirrorNode
