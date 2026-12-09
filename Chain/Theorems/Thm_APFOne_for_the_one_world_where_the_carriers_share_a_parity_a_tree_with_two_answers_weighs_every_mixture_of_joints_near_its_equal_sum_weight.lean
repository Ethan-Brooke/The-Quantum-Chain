/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 334, 2026-12-01; not gated, not reviewed)
name: APFOne_for_the_one_world_where_the_carriers_share_a_parity_a_tree_with_two_answers_weighs_every_mixture_of_joints_near_its_equal_sum_weight
title: For the one world, where the carriers share a parity, a tree with two answers weighs every mixture of joints
 near its equal-sum weight, and the other answer near one minus it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 16:22 Pacific: "yes, lets import it and build off of it as
 appropriate - do so and inform sib", of Seeker's phase-loaded preparation, which the author pointed to at 16:17.
 Seeker's equal-sum weight of a mixture of joints on the first two corners (NativePreparation.equalSum, MSG_363,
 16:00) and the writer's raw score (RawWriteScore.after_actual_writer). Sib's row 265 (APFSib.MeasureClauseThm:
 trees near every measurement on rank four on all four numbers). This seat's row 262 (pass 333:
 measurement_clause_of_trees_near_on_all_four_numbers). Sib's joint_weight_trace (APFSib.JointFragThm) and her
 normSq_jvec, jweight_pos and jstates_density (APFSib.JointBridge).
status: PROVED, from the files named.
statement: in words. Pq is the map on the four corners with one half at the four places of the first two corners
 and nought elsewhere.
 1. (corners_zero_zero, corners_zero_one) The first two corners are 0 and 1 in row.
 2. (trace_mul_Pq) The real part of the trace of a matrix times Pq is half the real part of the sum of its four
    entries at the first two corners: the equal-sum weight.
 3. (Pq_pos, one_sub_Pq_pos, Pq_measurement, Pq_sum) Pq and one minus Pq are positive contractions that add up to
    one: a measurement on rank four with two members.
 4. (sum_norm_rhoJ_le) The sizes of the sixteen entries of a mixture's matrix add up to at most four.
 5. (re_trace_le, near_norm, tr_sub, weight_near) A map near another, entry by entry to ε in real and in imaginary
    part, gives every mixture a trace weight at most 8ε from the other's.
 6. (two_answers_near_the_equal_sum_weight_given_trees_near) Given row 262's hypothesis on all four numbers, for
    every ε above nought the joint fragment has a measurement with exactly two answers whose first answer weighs
    every mixture of joints at most ε from its equal-sum weight, and whose second weighs it at most ε from one
    minus that.
 7. (for_the_one_world_where_the_carriers_share_a_parity_a_tree_with_two_answers_weighs_every_mixture_near_its_equal_sum_weight)
    For every sem whose four instruments are the one world's, at every s0 whose carriers share a parity: item 6
    with no hypothesis, by row 265.
note: The weight is the world's weight of the joint fragment (jointWeight). The equal-sum weight is the expression
 Seeker's NativePreparation.equalSum names; on Seeker's preparation from the two modulators it is the writer's
 raw score after the actual write (Seeker's RawWriteScore.after_actual_writer). That link imports Seeker's files
 and is kept beside them, outside this tree, as research. Nothing here says a weight is a probability, that the
 preparation from the modulators is forced, or that the equal-sum measurement is selected by the task. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_for_the_one_world_where_the_carriers_share_a_parity_trees_come_near_every_measurement_on_rank_four_so_the_joint_meets_the_far_end_as_ruled_with_meetings_read_and_held
import Theorems.Thm_APFSib_the_joint_fragment_of_the_world_of_two_carriers_and_two_helpers_has_a_sound_representation_of_rank_four_with_item_vi_and_the_state_clause
import Theorems.Thm_APFSib_two_ways_at_a_place_through_any_links_with_the_bridge_for_each_make_a_composite_whose_product_effects_and_states_are_kronecker_products_so_item_v_and_KTensor_hold

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.JointBridge APFSib.JointFrag APFSib.CZResource APFSib.ResWorld

namespace APFOne.EqualSumReadThm

local notation "Pq" => (!![1/2, 1/2, 0, 0; 1/2, 1/2, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℂ)

theorem corners_zero_zero : corners ((0, 0) : Fin 2 × Fin 2) = 0 := rfl

theorem corners_zero_one : corners ((0, 1) : Fin 2 × Fin 2) = 1 := rfl

theorem trace_mul_Pq (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    (APFTarget.tr (ρ * Pq)).re = ((ρ 0 0 + ρ 0 1 + ρ 1 0 + ρ 1 1).re) / 2 := by
  unfold APFTarget.tr
  simp [Matrix.mul_apply, Fin.sum_univ_four]
  ring

theorem Pq_pos : APFTarget.Pos Pq := by
  refine ⟨fun i j => ?_, fun v => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · simp [Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
    nlinarith [sq_nonneg ((v 0).re + (v 1).re), sq_nonneg ((v 0).im + (v 1).im)]

theorem one_sub_Pq_pos : APFTarget.Pos (1 - Pq) := by
  refine ⟨fun i j => ?_, fun v => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · simp [Fin.sum_univ_four, Complex.mul_re, Complex.mul_im, Matrix.one_apply]
    nlinarith [sq_nonneg ((v 0).re - (v 1).re), sq_nonneg ((v 0).im - (v 1).im), sq_nonneg (v 2).re,
      sq_nonneg (v 2).im, sq_nonneg (v 3).re, sq_nonneg (v 3).im]

/-- The sizes of the entries of a mixture's matrix add up to at most four. -/
theorem sum_norm_rhoJ_le (σ : JMix) : ∑ k, ∑ l, ‖rhoJ σ k l‖ ≤ 4 := by
  have hc : ∀ i, 0 ≤ ((σ.2.1 i).1 : ℝ) / (jweight (σ.2.1 i).2 : ℝ) := fun i =>
    div_nonneg (by exact_mod_cast (σ.2.2.1 i).1) (jweight_pos _ (σ.2.2.1 i).2).le
  have h1 : ∀ k l, ‖rhoJ σ k l‖ ≤ ∑ i, ((σ.2.1 i).1 : ℝ) / (jweight (σ.2.1 i).2 : ℝ) *
      (‖jvec (σ.2.1 i).2 k‖ * ‖jvec (σ.2.1 i).2 l‖) := by
    intro k l
    unfold rhoJ
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, ketN, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hc i)]
  have h2 : ∀ i, (∑ k, ‖jvec (σ.2.1 i).2 k‖) * (∑ l, ‖jvec (σ.2.1 i).2 l‖) ≤ 4 * (jweight (σ.2.1 i).2 : ℝ) := by
    intro i
    rw [← normSq_jvec]
    simp only [Fin.sum_univ_four, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖jvec (σ.2.1 i).2 0‖ - ‖jvec (σ.2.1 i).2 1‖),
      sq_nonneg (‖jvec (σ.2.1 i).2 0‖ - ‖jvec (σ.2.1 i).2 2‖),
      sq_nonneg (‖jvec (σ.2.1 i).2 0‖ - ‖jvec (σ.2.1 i).2 3‖),
      sq_nonneg (‖jvec (σ.2.1 i).2 1‖ - ‖jvec (σ.2.1 i).2 2‖),
      sq_nonneg (‖jvec (σ.2.1 i).2 1‖ - ‖jvec (σ.2.1 i).2 3‖),
      sq_nonneg (‖jvec (σ.2.1 i).2 2‖ - ‖jvec (σ.2.1 i).2 3‖)]
  calc ∑ k, ∑ l, ‖rhoJ σ k l‖
      ≤ ∑ k, ∑ l, ∑ i, ((σ.2.1 i).1 : ℝ) / (jweight (σ.2.1 i).2 : ℝ) *
          (‖jvec (σ.2.1 i).2 k‖ * ‖jvec (σ.2.1 i).2 l‖) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h1 k l
    _ = ∑ i, ((σ.2.1 i).1 : ℝ) / (jweight (σ.2.1 i).2 : ℝ) *
          ((∑ k, ‖jvec (σ.2.1 i).2 k‖) * (∑ l, ‖jvec (σ.2.1 i).2 l‖)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ∑ i, ((σ.2.1 i).1 : ℝ) / (jweight (σ.2.1 i).2 : ℝ) * (4 * (jweight (σ.2.1 i).2 : ℝ)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (hc i)
    _ = 4 * ∑ i, ((σ.2.1 i).1 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hw := (jweight_pos _ (σ.2.2.1 i).2).ne'
        field_simp
    _ = 4 := by
        have h := σ.2.2.2
        have h' : ∑ i, ((σ.2.1 i).1 : ℝ) = 1 := by exact_mod_cast h
        rw [h', mul_one]

/-- A trace against a matrix whose entries are each at most `d` in size is at most `d` times the added sizes. -/
theorem re_trace_le (ρ D : Matrix (Fin 4) (Fin 4) ℂ) (d : ℝ) (hD : ∀ k l, ‖D k l‖ ≤ d) :
    |(APFTarget.tr (ρ * D)).re| ≤ (∑ k, ∑ l, ‖ρ k l‖) * d := by
  unfold APFTarget.tr
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hD l k) (norm_nonneg _)

/-- Entries near in real and imaginary part are near in size. -/
theorem near_norm (ε : ℝ) (A B : Matrix (Fin 4) (Fin 4) ℂ) (h : APFTarget.Near ε A B) (k l : Fin 4) :
    ‖(A - B) k l‖ ≤ 2 * ε := by
  obtain ⟨hr, hi⟩ := h k l
  rw [Matrix.sub_apply]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  linarith

theorem tr_sub (A B : Matrix (Fin 4) (Fin 4) ℂ) : APFTarget.tr (A - B) = APFTarget.tr A - APFTarget.tr B := by
  unfold APFTarget.tr
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib]

/-- The weight of a matrix near `E` on a mixture is near the weight of `E`. -/
theorem weight_near (σ : JMix) (A E : Matrix (Fin 4) (Fin 4) ℂ) (ε : ℝ) (h : APFTarget.Near ε A E) :
    |(APFTarget.tr (rhoJ σ * A)).re - (APFTarget.tr (rhoJ σ * E)).re| ≤ 8 * ε := by
  have hε : 0 ≤ ε := by
    have := (h 0 0).1
    linarith [abs_nonneg ((A 0 0 - E 0 0).re)]
  rw [← Complex.sub_re, ← tr_sub, ← Matrix.mul_sub]
  refine (re_trace_le _ _ (2 * ε) (near_norm ε A E h)).trans ?_
  have := sum_norm_rhoJ_le σ
  nlinarith

/-- The equal-sum map and one minus it are a measurement on rank four. -/
theorem Pq_measurement (i : Fin 2) : APFTarget.PosContraction (![Pq, 1 - Pq] i) := by
  fin_cases i
  · exact ⟨Pq_pos, one_sub_Pq_pos⟩
  · refine ⟨one_sub_Pq_pos, ?_⟩
    change APFTarget.Pos (1 - (1 - Pq))
    rw [sub_sub_cancel]
    exact Pq_pos

theorem Pq_sum : ∑ i, ![Pq, 1 - Pq] i = 1 := by
  rw [Fin.sum_univ_two]
  simp

section Given

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

/-- **Given labelled trees near every measurement on all four numbers, a tree with two answers reads the equal-sum
weight to any ε.** Its first answer weighs every mixture of joints at most ε from the equal-sum weight on the first
two corners, and its second at most ε from one minus it. -/
theorem two_answers_near_the_equal_sum_weight_given_trees_near (s0 : Fin 4 → S)
    (hT : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ T : APFSib.LabelTree.LTreeM (JAct4 A meets) (jsem4 sem meets) k s0, ∀ o (p q : W4),
        ‖(APFSib.LabelTree.fullEff T o -
          APFTarget.kron (Matrix.of fun c c' => Es o (corners c) (corners c'))
            (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) p q‖ ≤ ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : (jointFragment sem meets s0).Ms) (o0 o1 : (jointFragment sem meets s0).Out m),
      o0 ≠ o1 ∧ (∀ o, o = o0 ∨ o = o1) ∧ ∀ σ : JMix,
        |(jointFragment sem meets s0).weight σ ((jointFragment sem meets s0).effectOf m o0) -
            ((rhoJ σ 0 0 + rhoJ σ 0 1 + rhoJ σ 1 0 + rhoJ σ 1 1).re) / 2| ≤ ε ∧
        |(jointFragment sem meets s0).weight σ ((jointFragment sem meets s0).effectOf m o1) -
            (1 - ((rhoJ σ 0 0 + rhoJ σ 0 1 + rhoJ σ 1 0 + rhoJ σ 1 1).re) / 2)| ≤ ε := by
  obtain ⟨m, e, hm⟩ := APFOne.AssemblyEightThm.measurement_clause_of_trees_near_on_all_four_numbers s0 hT 2
    ![Pq, 1 - Pq] Pq_measurement Pq_sum (ε / 8) (by positivity)
  have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  refine ⟨m, e.symm 0, e.symm 1, e.symm.injective.ne (by decide), fun o => ?_, fun σ => ⟨?_, ?_⟩⟩
  · rcases h2 (e o) with h | h
    · left; rw [← h, Equiv.symm_apply_apply]
    · right; rw [← h, Equiv.symm_apply_apply]
  · have hn := hm (e.symm 0)
    rw [Equiv.apply_symm_apply] at hn
    have hw := weight_near σ _ _ (ε / 8) hn
    change |APFSib.JointFrag.jointWeight σ _ - _| ≤ ε
    rw [APFSib.JointFragThm.joint_weight_trace, ← trace_mul_Pq]
    have e8 : 8 * (ε / 8) = ε := by ring
    simpa [e8] using hw
  · have hn := hm (e.symm 1)
    rw [Equiv.apply_symm_apply] at hn
    have hw := weight_near σ _ _ (ε / 8) hn
    change |APFSib.JointFrag.jointWeight σ _ - _| ≤ ε
    rw [APFSib.JointFragThm.joint_weight_trace, ← trace_mul_Pq]
    have e8 : 8 * (ε / 8) = ε := by ring
    have ht : (APFTarget.tr (rhoJ σ * (1 - Pq))).re = 1 - (APFTarget.tr (rhoJ σ * Pq)).re := by
      rw [Matrix.mul_sub, Matrix.mul_one, tr_sub, Complex.sub_re, (jstates_density σ).2, Complex.one_re]
    rw [← ht]
    simpa [e8] using hw

end Given

section TheOneWorld

open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry

/-- **For the one world, where the carriers share a parity, a tree with two answers weighs every mixture near its
equal-sum weight.** For every sem whose four instruments are the one world's and every s0 whose carriers share a
parity: for every ε above nought, the joint fragment has a measurement with exactly two answers; its first answer
weighs every mixture of joints at most ε from the equal-sum weight on the first two corners, and its second at most
ε from one minus it. -/
theorem for_the_one_world_where_the_carriers_share_a_parity_a_tree_with_two_answers_weighs_every_mixture_near_its_equal_sum_weight
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : (jointFragment sem oneWorldMeets s0).Ms) (o0 o1 : (jointFragment sem oneWorldMeets s0).Out m),
      o0 ≠ o1 ∧ (∀ o, o = o0 ∨ o = o1) ∧ ∀ σ : JMix,
        |(jointFragment sem oneWorldMeets s0).weight σ ((jointFragment sem oneWorldMeets s0).effectOf m o0) -
            ((rhoJ σ 0 0 + rhoJ σ 0 1 + rhoJ σ 1 0 + rhoJ σ 1 1).re) / 2| ≤ ε ∧
        |(jointFragment sem oneWorldMeets s0).weight σ ((jointFragment sem oneWorldMeets s0).effectOf m o1) -
            (1 - ((rhoJ σ 0 0 + rhoJ σ 0 1 + rhoJ σ 1 0 + rhoJ σ 1 1).re) / 2)| ≤ ε :=
  two_answers_near_the_equal_sum_weight_given_trees_near s0
    (APFSib.MeasureClauseThm.for_the_one_world_trees_come_near_every_measurement_on_rank_four_on_all_four_numbers
      sem h0 h1 h2 h3 s0 hs0) ε hε

end TheOneWorld

end APFOne.EqualSumReadThm
