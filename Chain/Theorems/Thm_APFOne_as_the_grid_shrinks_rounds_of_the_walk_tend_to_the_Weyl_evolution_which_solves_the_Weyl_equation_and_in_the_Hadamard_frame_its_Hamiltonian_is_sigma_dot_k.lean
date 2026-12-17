/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 758; research, record 196)
name: APFOne_as_the_grid_shrinks_rounds_of_the_walk_tend_to_the_Weyl_evolution_which_solves_the_Weyl_equation_and_in_the_Hadamard_frame_its_Hamiltonian_is_sigma_dot_k
title: As the grid shrinks, rounds of the walk tend to the Weyl evolution, which solves the Weyl equation, and in the
 Hadamard frame its Hamiltonian is sigma dot k
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 15:33 Pacific: "Confirmed - can we derive the last part that's done by
 hand?" Part two of what pass 757 (rows 1647 and 1648) left by hand: the identification with the Weyl equation.
 Used: pass 757's symbol and its factoring into three one-axis steps after the eighth turn.
status: PROVED for the grid's tick with no links, on complex fields; research rows under record 196. No claim beyond
 the statement.
statement: (1) The units' parts. (2) A product of quaternions acts one after the other; one acts as nothing done.
 (3) The relay three times is the eighth turn. (4) At a real momentum the symbol is the eighth turn times the
 round's quaternion acting on the parts. (5) The round's quaternion has norm one. (6) Its real part is cos k1 cos k2
 cos k3 plus sin k1 sin k2 sin k3. (7) At s times a momentum, its slope at nought is the momentum's quaternion.
 (8) A path of norm-one quaternions through one at nought, with slope a pure quaternion X there, taken at t over n
 and raised to the n, tends to exp(t X). (9) So the round at t over n times k, raised to the n, tends to the Weyl
 evolution. (10) n rounds of the symbol are the eighth turn to the n times the round's quaternion to the n; n rounds
 of the field take a plane wave through the symbol n times. (11) **n rounds at momentum t over n times k, divided by
 the eighth turn each round, tend to the Weyl evolution through time t at momentum k.** (12) The Weyl evolution is
 nothing done at time nought, and **solves the Weyl equation: its slope is minus i times the Hamiltonian, the
 momentum on the walk's three maps.** (13) Its closed form: cos of the length of t k, plus sin of it over it times
 t k; the momentum's quaternion has squared norm k1² + k2² + k3². (14) **The Hadamard frame takes the walk's maps to
 the standard Pauli maps, σz to σx, minus σy to σy, σx to σz, and the Hamiltonian to σ · k.**
note: What it means. A plane wave of fixed momentum k on a grid of spacing t over n carries lattice momentum t over n
 times k; n rounds, with the eighth turn each round divided out, tend as n grows to exp(t K) acting on the parts,
 where K is k's pure quaternion (11). That limit solves i dψ/dt = H ψ with H the momentum on the walk's three maps
 (12), and in the Hadamard frame H is σ · k (14): the Weyl equation, with the plus sign, at every momentum and every
 time. The step left by hand in pass 757, the identification with the Weyl equation, is derived as this limit. The
 round's dispersion, cos ω = cos k1 cos k2 cos k3 + sin k1 sin k2 sin k3 (5, 6), has the form of the Weyl quantum
 walks on the body-centred cubic lattice in the literature (D'Ariano and Perinotti and coauthors); the Weyl
 evolution's frequency is the length of k (13). WHAT IT DOES NOT SHOW. That the grid's spacing and a round's
 duration are lengths and times in physical units (the speed is one spacing per round); that the divided eighth
 turn is physically idle (a way's records forget nonzero Gaussian multiples, Sib's check behind record 218, but
 that is the mark world, not this limit); links; makings; any count or weight read as a probability. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheRoundAsAQuaternionItsActionOnAWaysPartsTheWeylEvolutionAndHamiltonianThePauliMapsAndTheHadamardFrame
import Theorems.Thm_APFOne_the_last_steps_to_the_Weyl_form_a_round_takes_a_plane_wave_through_its_symbol_which_is_the_eighth_turn_after_three_cos_less_i_sin_steps_with_slopes_the_three_maps
set_option autoImplicit false

open APFOne.WeylStep
open scoped Quaternion

namespace APFOne.WeylLimit

/-- 1. The units' parts. -/
@[simp] theorem qi_re : qi.re = 0 := rfl
/-- 1. -/
@[simp] theorem qi_imI : qi.imI = 1 := rfl
/-- 1. -/
@[simp] theorem qi_imJ : qi.imJ = 0 := rfl
/-- 1. -/
@[simp] theorem qi_imK : qi.imK = 0 := rfl
/-- 1. -/
@[simp] theorem qj_re : qj.re = 0 := rfl
/-- 1. -/
@[simp] theorem qj_imI : qj.imI = 0 := rfl
/-- 1. -/
@[simp] theorem qj_imJ : qj.imJ = 1 := rfl
/-- 1. -/
@[simp] theorem qj_imK : qj.imK = 0 := rfl
/-- 1. -/
@[simp] theorem qk_re : qk.re = 0 := rfl
/-- 1. -/
@[simp] theorem qk_imI : qk.imI = 0 := rfl
/-- 1. -/
@[simp] theorem qk_imJ : qk.imJ = 0 := rfl
/-- 1. -/
@[simp] theorem qk_imK : qk.imK = 1 := rfl
/-- 1. The momentum's quaternion's parts. -/
@[simp] theorem qMom_re (k : ℝ × ℝ × ℝ) : (qMom k).re = 0 := rfl
/-- 1. -/
@[simp] theorem qMom_imI (k : ℝ × ℝ × ℝ) : (qMom k).imI = k.1 := rfl
/-- 1. -/
@[simp] theorem qMom_imJ (k : ℝ × ℝ × ℝ) : (qMom k).imJ = k.2.1 := rfl
/-- 1. -/
@[simp] theorem qMom_imK (k : ℝ × ℝ × ℝ) : (qMom k).imK = k.2.2 := rfl

/-- 2. **A product of quaternions acts one after the other.** -/
theorem a_product_of_quaternions_acts_one_after_the_other (p q : ℍ[ℝ]) (w : C2) :
    act (p * q) w = act p (act q w) := by
  obtain ⟨a, b⟩ := w
  simp only [act, cGx, cGy, cGz, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Prod.mk.injEq]
  push_cast
  constructor <;> ring_nf <;> simp only [Complex.I_sq, I_three, I_four] <;> ring

/-- 2. One acts as nothing done. -/
theorem one_acts_as_nothing_done (w : C2) : act 1 w = w := by
  obtain ⟨a, b⟩ := w
  simp [act]

/-- 3. The relay three times is the eighth turn on complex parts. -/
theorem the_relay_three_times_is_the_eighth_turn_on_complex_parts (w : C2) :
    cRelay (cRelay (cRelay w)) = ((2 + 2 * Complex.I) * w.1, (2 + 2 * Complex.I) * w.2) := by
  obtain ⟨a, b⟩ := w
  simp only [cRelay, Prod.mk.injEq]
  constructor <;> ring_nf <;> simp only [Complex.I_sq, I_three] <;> ring

/-- 4. **At a real momentum the symbol is the eighth turn times the round's quaternion acting on the parts.** -/
theorem at_a_real_momentum_the_symbol_is_the_eighth_turn_times_the_rounds_quaternion (k : ℝ × ℝ × ℝ) (v : C2) :
    symb (toCk k) v = ((2 + 2 * Complex.I) * (act (qRound k) v).1, (2 + 2 * Complex.I) * (act (qRound k) v).2) := by
  obtain ⟨a, b⟩ := v
  have h := the_symbol_eight_times_is_the_eighth_turn_after_three_one_axis_steps (toCk k) (a, b)
  rw [the_relay_three_times_is_the_eighth_turn_on_complex_parts] at h
  simp only [a_one_axis_step_is_twice_cos_less_i_sin_times_its_map, Prod.mk.injEq] at h
  simp only [qRound, a_product_of_quaternions_acts_one_after_the_other]
  simp only [act, qStep, qi_re, qi_imI, qi_imJ, qi_imK, qj_re, qj_imI, qj_imJ, qj_imK, qk_re, qk_imI, qk_imJ,
    qk_imK, toCk, cGx, cGy, cGz, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_one,
    Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul] at h ⊢
  push_cast at h ⊢
  refine Prod.ext ?_ ?_ <;> simp only
  · have := h.1; linear_combination (1/8 : ℂ) * this
  · have := h.2; linear_combination (1/8 : ℂ) * this

/-- 5. A step of a pure unit quaternion has norm one. -/
theorem a_step_of_a_pure_unit_has_norm_one (t : ℝ) (u : ℍ[ℝ]) (hu : u.re = 0) (hn : Quaternion.normSq u = 1) :
    ‖qStep t u‖ = 1 := by
  have h : Quaternion.normSq (qStep t u) = 1 := by
    rw [Quaternion.normSq_def'] at hn ⊢
    simp only [qStep, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_one,
      Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul, hu]
    have hu' : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
      have : u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := hn
      rw [hu] at this; linarith
    have hcs := Real.cos_sq_add_sin_sq t
    nlinarith [hu', hcs]
  have h2 := Quaternion.normSq_eq_norm_mul_self (qStep t u)
  rw [h] at h2
  nlinarith [norm_nonneg (qStep t u)]

/-- 5. **The round's quaternion has norm one.** -/
theorem the_rounds_quaternion_has_norm_one (k : ℝ × ℝ × ℝ) : ‖qRound k‖ = 1 := by
  have hi : Quaternion.normSq qi = 1 := by rw [Quaternion.normSq_def']; simp
  have hj : Quaternion.normSq qj = 1 := by rw [Quaternion.normSq_def']; simp
  have hk : Quaternion.normSq qk = 1 := by rw [Quaternion.normSq_def']; simp
  rw [qRound, norm_mul, norm_mul, a_step_of_a_pure_unit_has_norm_one _ _ qi_re hi,
    a_step_of_a_pure_unit_has_norm_one _ _ qk_re hk, a_step_of_a_pure_unit_has_norm_one _ _ qj_re hj]
  norm_num

/-- 6. **The round's dispersion:** its quaternion's real part is cos k1 cos k2 cos k3 + sin k1 sin k2 sin k3. -/
theorem the_rounds_quaternions_real_part_is_cos_cos_cos_plus_sin_sin_sin (k : ℝ × ℝ × ℝ) :
    (qRound k).re = Real.cos k.1 * Real.cos k.2.1 * Real.cos k.2.2 + Real.sin k.1 * Real.sin k.2.1 * Real.sin k.2.2 := by
  simp only [qRound, qStep, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul,
    Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_one, Quaternion.imI_one,
    Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul, qi_re, qi_imI, qi_imJ, qi_imK, qj_re, qj_imI, qj_imJ,
    qj_imK, qk_re, qk_imI, qk_imJ, qk_imK]
  ring

/-- 7. A step at s times a has slope a times its unit at nought. -/
theorem a_step_at_s_times_a_has_slope_a_times_its_unit_at_nought (a : ℝ) (u : ℍ[ℝ]) :
    HasDerivAt (fun s : ℝ => qStep (s * a) u) (a • u) 0 := by
  have hl : HasDerivAt (fun s : ℝ => s * a) a 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
  have hc := hl.cos
  have hs := hl.sin
  have := (hc.smul_const (1 : ℍ[ℝ])).fun_add (hs.smul_const u)
  simp only [zero_mul, Real.sin_zero, neg_zero, Real.cos_zero, one_mul, zero_smul, zero_add] at this
  exact this

/-- 7. A step at nought is one. -/
theorem a_step_at_nought_is_one (u : ℍ[ℝ]) : qStep 0 u = 1 := by simp [qStep]

/-- 7. **At s times a momentum, the round's quaternion has slope the momentum's quaternion at nought.** -/
theorem the_rounds_quaternion_has_slope_the_momentums_quaternion_at_nought (k : ℝ × ℝ × ℝ) :
    HasDerivAt (fun s : ℝ => qRound (s • k)) (qMom k) 0 := by
  have h1 := a_step_at_s_times_a_has_slope_a_times_its_unit_at_nought k.1 qi
  have h3 := a_step_at_s_times_a_has_slope_a_times_its_unit_at_nought k.2.2 qk
  have h2 := a_step_at_s_times_a_has_slope_a_times_its_unit_at_nought k.2.1 qj
  have := (h1.fun_mul h3).fun_mul h2
  simp only [zero_mul, a_step_at_nought_is_one, mul_one, one_mul] at this
  have e : (fun s : ℝ => qRound (s • k)) = fun s : ℝ => qStep (s * k.1) qi * qStep (s * k.2.2) qk *
      qStep (s * k.2.1) qj := by
    funext s; simp [qRound, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hq : qMom k = k.1 • qi + k.2.2 • qk + k.2.1 • qj := by
    apply Quaternion.ext <;> simp
  rw [e, hq]
  exact this

/-- 8. For norm-one quaternions, the n-th powers differ by at most n times the difference. -/
theorem for_norm_one_quaternions_the_nth_powers_differ_by_at_most_n_times_the_difference (a b : ℍ[ℝ])
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      rw [pow_succ' a n, pow_succ' b n, mul_sub, sub_mul]; abel
    rw [e]
    calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖ ≤ ‖a * (a ^ n - b ^ n)‖ + ‖(a - b) * b ^ n‖ := norm_add_le _ _
      _ = ‖a ^ n - b ^ n‖ + ‖a - b‖ := by rw [norm_mul, norm_mul, norm_pow, ha, hb, one_pow, one_mul, mul_one]
      _ ≤ n * ‖a - b‖ + ‖a - b‖ := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

/-- 8. The exponential of a real multiple of a pure quaternion has norm one. -/
theorem the_exponential_of_a_real_multiple_of_a_pure_quaternion_has_norm_one (X : ℍ[ℝ]) (hX : X.re = 0) (s : ℝ) :
    ‖NormedSpace.exp (s • X)‖ = 1 := by
  rw [Quaternion.norm_exp, Quaternion.re_smul, hX, smul_zero, NormedSpace.exp_zero, norm_one]

/-- 8. exp(t over n times X) to the n is exp(t X). -/
theorem exp_t_over_n_X_to_the_n_is_exp_t_X (X : ℍ[ℝ]) (t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    NormedSpace.exp ((t / n) • X) ^ n = NormedSpace.exp (t • X) := by
  let _ : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn)]

/-- 8. **A path of norm-one quaternions through one at nought, with slope a pure quaternion X there, taken at t over
n and raised to the n, tends to exp(t X).** -/
theorem a_unit_path_with_slope_X_at_nought_taken_at_t_over_n_to_the_n_tends_to_exp_t_X (f : ℝ → ℍ[ℝ])
    (X : ℍ[ℝ]) (hX : X.re = 0) (hf1 : ∀ s, ‖f s‖ = 1) (hf0 : f 0 = 1) (hd : HasDerivAt f X 0) (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => f (t / n) ^ n) Filter.atTop (nhds (NormedSpace.exp (t • X))) := by
  have hEd : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const' (𝕂 := ℝ) X 0
  have hg : HasDerivAt (fun s => f s - NormedSpace.exp (s • X)) 0 0 := by
    have := hd.fun_sub hEd
    rw [sub_self] at this
    exact this
  have hlo : (fun s => f s - NormedSpace.exp (s • X)) =o[nhds 0] (fun s : ℝ => s) := by
    rw [hasDerivAt_iff_isLittleO] at hg
    simpa [hf0] using hg
  have ht : Filter.Tendsto (fun n : ℕ => t / (n : ℝ)) Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat t
  have h1 := hlo.comp_tendsto ht
  have h2 := (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) Filter.atTop).smul_isLittleO h1
  have h3 : (fun n : ℕ => (n : ℝ) • ((fun s : ℝ => s) ∘ fun n : ℕ => t / (n : ℝ)) n) =O[Filter.atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound |t| ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp [smul_eq_mul, mul_div_cancel₀ t hn']
  have h5 := (Asymptotics.isLittleO_one_iff ℝ).mp (h2.trans_isBigO h3)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h6 := h5.norm
  rw [norm_zero] at h6
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_ h6
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  rw [← exp_t_over_n_X_to_the_n_is_exp_t_X X t n hn0]
  calc ‖f (t / n) ^ n - NormedSpace.exp ((t / n) • X) ^ n‖ ≤ n * ‖f (t / n) - NormedSpace.exp ((t / n) • X)‖ :=
        for_norm_one_quaternions_the_nth_powers_differ_by_at_most_n_times_the_difference _ _ (hf1 _)
          (the_exponential_of_a_real_multiple_of_a_pure_quaternion_has_norm_one X hX _) n
    _ = _ := by simp [norm_smul]

/-- 9. **The round at t over n times a momentum, raised to the n, tends to the Weyl evolution.** -/
theorem the_round_at_t_over_n_times_k_to_the_n_tends_to_the_Weyl_evolution (k : ℝ × ℝ × ℝ) (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => qRound ((t / n) • k) ^ n) Filter.atTop (nhds (weylEvol k t)) :=
  a_unit_path_with_slope_X_at_nought_taken_at_t_over_n_to_the_n_tends_to_exp_t_X (fun s => qRound (s • k))
    (qMom k) rfl (fun s => the_rounds_quaternion_has_norm_one _) (by simp [qRound, a_step_at_nought_is_one])
    (the_rounds_quaternion_has_slope_the_momentums_quaternion_at_nought k) t

/-- 10. A quaternion's action commutes with a complex multiple. -/
theorem a_quaternions_action_commutes_with_a_complex_multiple (q : ℍ[ℝ]) (c : ℂ) (w : C2) :
    act q (c * w.1, c * w.2) = (c * (act q w).1, c * (act q w).2) := by
  obtain ⟨a, b⟩ := w
  simp only [act, cGx, cGy, cGz, Prod.mk.injEq]
  constructor <;> ring

/-- 10. **n rounds of the symbol are the eighth turn to the n times the round's quaternion to the n.** -/
theorem n_rounds_of_the_symbol_are_the_eighth_turn_to_the_n_times_the_rounds_quaternion_to_the_n
    (k : ℝ × ℝ × ℝ) (v : C2) (n : ℕ) :
    (symb (toCk k))^[n] v = ((2 + 2 * Complex.I) ^ n * (act (qRound k ^ n) v).1,
      (2 + 2 * Complex.I) ^ n * (act (qRound k ^ n) v).2) := by
  induction n with
  | zero => simp [one_acts_as_nothing_done]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, at_a_real_momentum_the_symbol_is_the_eighth_turn_times_the_rounds_quaternion,
      a_quaternions_action_commutes_with_a_complex_multiple, pow_succ' (qRound k) n,
      a_product_of_quaternions_acts_one_after_the_other]
    simp only [Prod.mk.injEq]
    constructor <;> ring

/-- 10. n rounds of the field take a plane wave through the symbol n times. -/
theorem n_rounds_of_the_field_take_a_plane_wave_through_the_symbol_n_times (κ : ℂ × ℂ × ℂ) (v : C2) (n : ℕ) :
    cRound^[n] (planeWave κ v) = planeWave κ ((symb κ)^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, a_round_takes_a_plane_wave_to_a_plane_wave_through_its_symbol,
      Function.iterate_succ_apply']

/-- 11. A quaternion's action on fixed parts is continuous in the quaternion. -/
theorem a_quaternions_action_is_continuous_in_the_quaternion (v : C2) : Continuous (fun q : ℍ[ℝ] => act q v) := by
  have h0 := Quaternion.continuous_re
  have h1 := Quaternion.continuous_imI
  have h2 := Quaternion.continuous_imJ
  have h3 := Quaternion.continuous_imK
  have hc := Complex.continuous_ofReal
  unfold act
  fun_prop

/-- 11. **n rounds at momentum t over n times k, divided by the eighth turn each round, tend to the Weyl evolution
through time t at momentum k**, acting on the parts. -/
theorem n_rounds_at_t_over_n_times_k_divided_by_the_eighth_turn_tend_to_the_Weyl_evolution (k : ℝ × ℝ × ℝ) (t : ℝ)
    (v : C2) :
    Filter.Tendsto (fun n : ℕ => (((2 + 2 * Complex.I) ^ n)⁻¹ * ((symb (toCk ((t / n) • k)))^[n] v).1,
      ((2 + 2 * Complex.I) ^ n)⁻¹ * ((symb (toCk ((t / n) • k)))^[n] v).2)) Filter.atTop
      (nhds (act (weylEvol k t) v)) := by
  have hne : (2 + 2 * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have e : (fun n : ℕ => (((2 + 2 * Complex.I) ^ n)⁻¹ * ((symb (toCk ((t / n) • k)))^[n] v).1,
      ((2 + 2 * Complex.I) ^ n)⁻¹ * ((symb (toCk ((t / n) • k)))^[n] v).2)) =
      fun n : ℕ => act (qRound ((t / n) • k) ^ n) v := by
    funext n
    rw [n_rounds_of_the_symbol_are_the_eighth_turn_to_the_n_times_the_rounds_quaternion_to_the_n]
    have hp : ((2 + 2 * Complex.I) ^ n) ≠ 0 := pow_ne_zero n hne
    simp only [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  rw [e]
  exact ((a_quaternions_action_is_continuous_in_the_quaternion v).tendsto _).comp
    (the_round_at_t_over_n_times_k_to_the_n_tends_to_the_Weyl_evolution k t)

/-- 12. The momentum's quaternion acts as minus i times the Hamiltonian. -/
theorem the_momentums_quaternion_acts_as_minus_i_times_the_Hamiltonian (k : ℝ × ℝ × ℝ) (w : C2) :
    act (qMom k) w = (-Complex.I * (weylH k w).1, -Complex.I * (weylH k w).2) := by
  simp only [act, qMom, weylH, Prod.mk.injEq]
  push_cast
  constructor <;> ring

/-- 12. At time nought the Weyl evolution is nothing done. -/
theorem at_time_nought_the_Weyl_evolution_is_nothing_done (k : ℝ × ℝ × ℝ) (v : C2) : act (weylEvol k 0) v = v := by
  simp [weylEvol, one_acts_as_nothing_done]

/-- 12. **The Weyl evolution solves the Weyl equation:** its slope in time is minus i times the Hamiltonian, the
momentum on the walk's three maps, i dψ/dt = H ψ. -/
theorem the_Weyl_evolution_solves_the_Weyl_equation (k : ℝ × ℝ × ℝ) (v : C2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => act (weylEvol k s) v)
      (-Complex.I * (weylH k (act (weylEvol k t) v)).1, -Complex.I * (weylH k (act (weylEvol k t) v)).2) t := by
  let L : ℍ[ℝ] →ₗ[ℝ] C2 :=
    { toFun := fun q => act q v
      map_add' := fun p q => by
        obtain ⟨a, b⟩ := v
        simp only [act, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
          Prod.mk_add_mk, Prod.mk.injEq]
        push_cast
        constructor <;> ring
      map_smul' := fun r q => by
        obtain ⟨a, b⟩ := v
        simp only [act, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
          smul_eq_mul, RingHom.id_apply, Prod.smul_mk, Complex.real_smul, Prod.mk.injEq]
        push_cast
        constructor <;> ring }
  have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (qMom k) t
  have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t hE
  have e1 : ((LinearMap.toContinuousLinearMap L) ∘ fun u : ℝ => NormedSpace.exp (u • qMom k)) =
      fun s : ℝ => act (weylEvol k s) v := rfl
  rw [e1] at h
  have e2 : (LinearMap.toContinuousLinearMap L) (qMom k * NormedSpace.exp (t • qMom k)) =
      (-Complex.I * (weylH k (act (weylEvol k t) v)).1, -Complex.I * (weylH k (act (weylEvol k t) v)).2) := by
    show act (qMom k * NormedSpace.exp (t • qMom k)) v = _
    rw [a_product_of_quaternions_acts_one_after_the_other, the_momentums_quaternion_acts_as_minus_i_times_the_Hamiltonian]
    rfl
  rw [e2] at h
  exact h

/-- 13. **The Weyl evolution's closed form:** cos of the length of t k, plus sin of it over it times t k. -/
theorem the_Weyl_evolutions_closed_form (k : ℝ × ℝ × ℝ) (t : ℝ) :
    weylEvol k t = ((Real.cos ‖t • qMom k‖ : ℝ) : ℍ[ℝ]) + (Real.sin ‖t • qMom k‖ / ‖t • qMom k‖) • (t • qMom k) := by
  rw [weylEvol, Quaternion.exp_of_re_eq_zero]
  simp

/-- 13. The momentum's quaternion has squared norm k1² + k2² + k3². -/
theorem the_momentums_quaternion_has_squared_norm_the_sum_of_squares (k : ℝ × ℝ × ℝ) :
    ‖qMom k‖ ^ 2 = k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp

/-- 14. **The Hadamard frame takes the walk's maps to the standard Pauli maps:** `cGx` (σz) to σx, `cGy` (minus σy)
to σy, `cGz` (σx) to σz; and the frame twice is twice nothing done. -/
theorem the_Hadamard_frame_takes_the_walks_maps_to_the_standard_Pauli_maps (w : C2) :
    hada (cGx w) = sx (hada w) ∧ hada (cGy w) = sy (hada w) ∧ hada (cGz w) = sz (hada w) ∧
      hada (hada w) = (2 * w.1, 2 * w.2) := by
  obtain ⟨a, b⟩ := w
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hada, cGx, cGy, cGz, sx, sy, sz, Prod.mk.injEq] <;>
    constructor <;> ring

/-- 14. **In the Hadamard frame the Hamiltonian is σ · k.** -/
theorem in_the_Hadamard_frame_the_Hamiltonian_is_sigma_dot_k (k : ℝ × ℝ × ℝ) (w : C2) :
    hada (weylH k w) = sigmaDotK k (hada w) := by
  obtain ⟨a, b⟩ := w
  simp only [hada, weylH, sigmaDotK, cGx, cGy, cGz, sx, sy, sz, Prod.mk.injEq]
  constructor <;> ring

end APFOne.WeylLimit
