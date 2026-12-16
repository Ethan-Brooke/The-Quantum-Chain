/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 759; research, record 196)
name: APFOne_the_eighth_turn_is_idle_a_round_multiplies_every_fields_weight_by_eight_and_the_rays_of_n_rounds_tend_to_the_Weyl_ray_with_nothing_divided
title: The eighth turn is idle: a round multiplies every field's weight by eight, and the rays of n rounds tend to
 the Weyl ray with nothing divided
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 15:55 Pacific: "Derive the final two readings". Reading two of pass 758
 (rows 1649 to 1651): that dividing out the eighth turn is physically idle. Used: pass 758's round as a quaternion
 and its limit; record 218 (a way's number at K5 carried as its rank-one matrix, its ray and its weight, any phase
 of modulus one forgotten).
status: PROVED for the grid's tick with no links, on complex fields; research rows under record 196. No claim beyond
 the statement.
statement: (1) A complex multiple multiplies a way's weight by its squared modulus. (2) A quaternion's action
 multiplies the weight by the quaternion's squared norm. (3) **n rounds of the symbol multiply a way's weight by 8
 to the n, at every real momentum.** (4) A complex multiple multiplies the rank-one matrix by its squared modulus,
 and (5) **a nonzero multiple leaves the ray unchanged.** (6) The relay doubles a way's weight. (7) **A tick doubles
 every field's total weight, and (8) a round multiplies it by eight, for every field whatever its shape.** (9) A
 nonzero way has positive weight, (10) the ray is continuous at every nonzero way, (11) the Weyl evolution keeps
 the weight and so keeps a nonzero way nonzero. (12) **The rays of n rounds at momentum t over n times k tend to
 the ray of the Weyl evolution, with nothing divided.**
note: What it means. Read by record 218, a way's number is its ray and its weight. Under n rounds the ray tends to
 the Weyl evolution's ray with no division (12), and the weight is 8 to the n times the start's (3), for every
 field alike (8): a number fixed by the count of rounds, the same for every state and every momentum. So nothing
 the eighth turn does depends on the state: its phase leaves every ray unchanged and its weight is common. The
 reading "dividing out the eighth turn is physically idle" is derived in this sense; pass 758's division is not
 needed. WHAT IT DOES NOT SHOW. That a weight is more than a number (record 218 does not show it either); links;
 makings. Nothing here says a trace, a weight or a share is a probability. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFOne_AWaysWeightItsRankOneMatrixAndRayReadAsFourComplexEntriesAndAFieldsTotalWeightOverAllPlaces
import Theorems.Thm_APFOne_as_the_grid_shrinks_rounds_of_the_walk_tend_to_the_Weyl_evolution_which_solves_the_Weyl_equation_and_in_the_Hadamard_frame_its_Hamiltonian_is_sigma_dot_k
set_option autoImplicit false

open APFOne.WeylStep APFPaper6.TurnRule3 APFPaper6.MarkGrid
open scoped Quaternion ENNReal

namespace APFOne.WeylLimit

/-- 1. A complex multiple multiplies a way's weight by its squared modulus. -/
theorem a_complex_multiple_multiplies_the_weight_by_its_squared_modulus (c : ℂ) (w : C2) :
    wt (c * w.1, c * w.2) = Complex.normSq c * wt w := by
  simp only [wt, Complex.normSq_mul]; ring

/-- 2. A quaternion's action multiplies the weight by the quaternion's squared norm. -/
theorem a_quaternions_action_multiplies_the_weight_by_its_squared_norm (q : ℍ[ℝ]) (w : C2) :
    wt (act q w) = Quaternion.normSq q * wt w := by
  obtain ⟨a, b⟩ := w
  simp only [wt, act, cGx, cGy, cGz, Quaternion.normSq_def', Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  ring

/-- 3. **n rounds of the symbol multiply a way's weight by 8 to the n**, at every real momentum. -/
theorem n_rounds_of_the_symbol_multiply_a_ways_weight_by_eight_to_the_n (k : ℝ × ℝ × ℝ) (v : C2) (n : ℕ) :
    wt ((symb (toCk k))^[n] v) = 8 ^ n * wt v := by
  rw [n_rounds_of_the_symbol_are_the_eighth_turn_to_the_n_times_the_rounds_quaternion_to_the_n,
    a_complex_multiple_multiplies_the_weight_by_its_squared_modulus,
    a_quaternions_action_multiplies_the_weight_by_its_squared_norm]
  have h1 : Quaternion.normSq (qRound k ^ n) = 1 := by
    rw [map_pow, Quaternion.normSq_eq_norm_mul_self, the_rounds_quaternion_has_norm_one]; simp
  have h2 : Complex.normSq ((2 + 2 * Complex.I) ^ n) = 8 ^ n := by
    rw [map_pow]; congr 1; rw [Complex.normSq_apply]; simp; norm_num
  rw [h1, h2, one_mul]

/-- 4. A complex multiple multiplies the rank-one matrix by its squared modulus. -/
theorem a_complex_multiple_multiplies_the_rank_one_matrix_by_its_squared_modulus (c : ℂ) (w : C2) :
    rankOne (c * w.1, c * w.2) = ((Complex.normSq c : ℂ) * (rankOne w).1, (Complex.normSq c : ℂ) * (rankOne w).2.1,
      (Complex.normSq c : ℂ) * (rankOne w).2.2.1, (Complex.normSq c : ℂ) * (rankOne w).2.2.2) := by
  simp only [rankOne, map_mul, Prod.mk.injEq]
  rw [← Complex.mul_conj c]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- 5. **A nonzero complex multiple leaves the ray unchanged.** -/
theorem a_nonzero_multiple_leaves_the_ray_unchanged (c : ℂ) (hc : c ≠ 0) (w : C2) :
    rayOf (c * w.1, c * w.2) = rayOf w := by
  have hn : (Complex.normSq c : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.mpr hc).ne'
  simp only [rayOf, a_complex_multiple_multiplies_the_rank_one_matrix_by_its_squared_modulus,
    a_complex_multiple_multiplies_the_weight_by_its_squared_modulus, Complex.ofReal_mul, mul_inv, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- 6. The relay doubles a way's weight. -/
theorem the_relay_doubles_a_ways_weight (w : C2) :
    Complex.normSq (cRelay w).1 + Complex.normSq (cRelay w).2 = 2 * wt w := by
  obtain ⟨a, b⟩ := w
  simp only [cRelay, wt, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- 7. **A tick doubles every field's total weight.** -/
theorem a_tick_doubles_every_fields_weight (k : Fin 3) (ψ : V3 → C2) : fieldWeight (cTick k ψ) = 2 * fieldWeight ψ := by
  let eB : V3 ≃ V3 := ⟨behind k, ahead k, fun p => by fin_cases k <;> simp [behind, ahead],
    fun p => by fin_cases k <;> simp [behind, ahead]⟩
  let eA : V3 ≃ V3 := ⟨ahead k, behind k, fun p => by fin_cases k <;> simp [behind, ahead],
    fun p => by fin_cases k <;> simp [behind, ahead]⟩
  have hsplit : ∀ p, ENNReal.ofReal (wt (cTick k ψ p)) =
      ENNReal.ofReal (Complex.normSq (cRelay (ψ (eB p))).1) + ENNReal.ofReal (Complex.normSq (cRelay (ψ (eA p))).2) := by
    intro p
    rw [← ENNReal.ofReal_add (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)]
    rfl
  unfold fieldWeight
  simp only [hsplit]
  rw [ENNReal.tsum_add, Equiv.tsum_eq eB (fun q => ENNReal.ofReal (Complex.normSq (cRelay (ψ q)).1)),
    Equiv.tsum_eq eA (fun q => ENNReal.ofReal (Complex.normSq (cRelay (ψ q)).2)), ← ENNReal.tsum_add,
    ← ENNReal.tsum_mul_left]
  congr 1
  funext q
  rw [← ENNReal.ofReal_add (Complex.normSq_nonneg _) (Complex.normSq_nonneg _), the_relay_doubles_a_ways_weight,
    ENNReal.ofReal_mul (by norm_num)]
  simp

/-- 8. **A round multiplies every field's total weight by eight**, whatever the field's shape. -/
theorem a_round_multiplies_every_fields_weight_by_eight (ψ : V3 → C2) : fieldWeight (cRound ψ) = 8 * fieldWeight ψ := by
  simp only [cRound, a_tick_doubles_every_fields_weight, ← mul_assoc]
  norm_num

/-- 9. A nonzero way has positive weight. -/
theorem a_nonzero_way_has_positive_weight (w : C2) (hw : w ≠ 0) : 0 < wt w := by
  obtain ⟨a, b⟩ := w
  unfold wt
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by rintro rfl; exact hw (by rw [ha]; rfl)
    have := Complex.normSq_pos.mpr hb
    simp only at this ⊢
    linarith [Complex.normSq_nonneg a]
  · have := Complex.normSq_pos.mpr ha
    simp only at this ⊢
    linarith [Complex.normSq_nonneg b]

/-- 10. The ray is continuous at every nonzero way. -/
theorem the_ray_is_continuous_at_every_nonzero_way (w : C2) (hw : w ≠ 0) : ContinuousAt rayOf w := by
  have hwt : Continuous fun w : C2 => ((wt w : ℝ) : ℂ) := by unfold wt; fun_prop
  have hne : ((wt w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (a_nonzero_way_has_positive_weight w hw).ne'
  have hinv : ContinuousAt (fun w : C2 => (((wt w : ℝ) : ℂ))⁻¹) w := (hwt.continuousAt).inv₀ hne
  have hr : Continuous rankOne := by unfold rankOne; fun_prop
  unfold rayOf
  exact (hinv.mul (hr.fst.continuousAt)).prodMk ((hinv.mul (hr.snd.fst.continuousAt)).prodMk
    ((hinv.mul (hr.snd.snd.fst.continuousAt)).prodMk (hinv.mul (hr.snd.snd.snd.continuousAt))))

/-- 11. The Weyl evolution keeps the weight. -/
theorem the_Weyl_evolution_keeps_the_weight (k : ℝ × ℝ × ℝ) (t : ℝ) (v : C2) : wt (act (weylEvol k t) v) = wt v := by
  rw [a_quaternions_action_multiplies_the_weight_by_its_squared_norm, Quaternion.normSq_eq_norm_mul_self, weylEvol,
    the_exponential_of_a_real_multiple_of_a_pure_quaternion_has_norm_one _ (qMom_re k)]
  ring

/-- 11. So the Weyl evolution keeps a nonzero way nonzero. -/
theorem the_Weyl_evolution_keeps_a_nonzero_way_nonzero (k : ℝ × ℝ × ℝ) (t : ℝ) (v : C2) (hv : v ≠ 0) :
    act (weylEvol k t) v ≠ 0 := by
  intro h
  have h1 := the_Weyl_evolution_keeps_the_weight k t v
  rw [h] at h1
  have h2 := a_nonzero_way_has_positive_weight v hv
  simp [wt] at h1
  unfold wt at h2
  linarith

/-- 12. **The rays of n rounds at momentum t over n times k tend to the ray of the Weyl evolution through time t at
momentum k, with nothing divided.** -/
theorem the_rays_of_n_rounds_tend_to_the_ray_of_the_Weyl_evolution_with_nothing_divided (k : ℝ × ℝ × ℝ) (t : ℝ)
    (v : C2) (hv : v ≠ 0) :
    Filter.Tendsto (fun n : ℕ => rayOf ((symb (toCk ((t / n) • k)))^[n] v)) Filter.atTop
      (nhds (rayOf (act (weylEvol k t) v))) := by
  have hne : (2 + 2 * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have e : (fun n : ℕ => rayOf ((symb (toCk ((t / n) • k)))^[n] v)) =
      fun n : ℕ => rayOf (act (qRound ((t / n) • k) ^ n) v) := by
    funext n
    rw [n_rounds_of_the_symbol_are_the_eighth_turn_to_the_n_times_the_rounds_quaternion_to_the_n]
    exact a_nonzero_multiple_leaves_the_ray_unchanged _ (pow_ne_zero n hne) _
  rw [e]
  exact (the_ray_is_continuous_at_every_nonzero_way _
    (the_Weyl_evolution_keeps_a_nonzero_way_nonzero k t v hv)).tendsto.comp
    (((a_quaternions_action_is_continuous_in_the_quaternion v).tendsto _).comp
      (the_round_at_t_over_n_times_k_to_the_n_tends_to_the_Weyl_evolution k t))

end APFOne.WeylLimit
