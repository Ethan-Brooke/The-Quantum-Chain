/-
name: APFSib_every_density_every_finite_measurement_and_every_channel_is_approached_by_the_fragments_states_questions_and_changes_so_the_far_end_as_ruled_holds
title: Every density, every finite measurement and every channel is approached by the fragment's states, questions and changes, so the far end as ruled holds
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For a member of any number n of held rings, as near as asked.
 1. every_density_is_approached, by families kept apart. 2. every_measurement_is_approached, by questions asked together.
 3. every_channel_is_approached, by changes, on every state at once.
 4. the_far_end_as_ruled: the target of 28 November, StrongTargetAsRuled, holds of the fragment.
note: Approached is not reached. No bound is given on the runs a nearness takes. Sib: on 28 November the author ruled out a random choice of measurement for the older
 bridge; here an event may keep branches apart, so one can be built, and if that is ruled out here too, these nearness results must be checked again. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFSib_the_share_of_whole_bills_that_an_event_returns_on_families_kept_apart_is_a_trace_and_the_bills_say_which_events_are_questions_and_which_are_changes
import Theorems.Thm_APFSib_every_change_of_the_fragment_is_a_channel_acting_on_the_states_matrices
import Theorems.Thm_APFSib_every_finite_family_of_matrices_whose_squares_sum_to_the_unit_is_approached_by_the_branches_of_one_event_that_returns_just_what_was_there
import Definitions.Def_APFSib_StatesAsFamiliesKeptApartTheShareOfWholeBillsAndQuestionsQuestionsAskedTogetherAndChangesSaidInBills
import Definitions.Def_APFSib_TheFragmentInTheTargetsWordsItsSoundRepresentationByMatricesAndItsChangesAsProcesses
import Definitions.Def_APFSib_WhatAFamilyLeavesOverHowLargeAMatrixIsAndByHowMuchADiagonalRules
import Definitions.Def_APFTarget_KProcessReadAsTheUnitaryClosureAndTheFarEndAsRuled

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n r : ℕ}

theorem entry_le_bulk (A : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) : ‖A a b‖ ≤ bulk A :=
  (Finset.single_le_sum (f := fun b => ‖A a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖A a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))

theorem near_of {ε : ℝ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : ∀ a b, ‖A a b - B a b‖ < ε) : APFTarget.Near ε A B := fun a b =>
  ⟨(Complex.abs_re_le_norm _).trans_lt (h a b), (Complex.abs_im_le_norm _).trans_lt (h a b)⟩

/-- A positive matrix is a square. -/
theorem a_positive_matrix_is_a_square {A : Matrix (Fin n) (Fin n) ℂ} (h : A.PosSemidef) : ∃ C : Matrix (Fin n) (Fin n) ℂ, A = Cᴴ * C := by
  obtain ⟨v, hv⟩ := a_positive_matrix_is_a_sum_of_outer_products h
  refine ⟨of fun α j => star (v α j), ?_⟩
  rw [hv]; ext i j
  simp [Matrix.sum_apply, mul_apply, vecMulVec_apply, conjTranspose_apply]

/-- No entry of a positive matrix is larger than its trace. -/
theorem entries_under_the_trace {A : Matrix (Fin n) (Fin n) ℂ} (h : A.PosSemidef) (a b : Fin n) : ‖A a b‖ ≤ A.trace.re := by
  obtain ⟨v, hv⟩ := a_positive_matrix_is_a_sum_of_outer_products h
  have tr : A.trace.re = ∑ α, ∑ c, ‖v α c‖ ^ 2 := by
    rw [hv, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [trace_vecMulVec, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [tr]
  have e : A a b = ∑ α, v α a * star (v α b) := by rw [hv]; simp [Matrix.sum_apply, vecMulVec_apply]
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [norm_mul, norm_star]
  have one : ∀ c, ‖v α c‖ ^ 2 ≤ ∑ c, ‖v α c‖ ^ 2 := fun c => Finset.single_le_sum (f := fun c => ‖v α c‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  nlinarith [one a, one b, sq_nonneg (‖v α a‖ - ‖v α b‖)]

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include heps hT in
/-- **6. Every finite quantum measurement is approached by questions asked together.** -/
theorem every_measurement_is_approached (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ) (hp : ∀ o, (Es o).PosSemidef) (h1 : ∑ o, Es o = 1)
    (ε : ℝ) (hε : 0 < ε) : ∃ (N L : ℕ) (E : Fin k → Event n), ∃ (hN : 1 ≤ N) (hL : 1 ≤ L), ∃ all : ∀ F : Kept n, ∑ o, share eps T N L (E o) F.1 = 1,
      ∀ o a b, ‖backOf (⟨k, N, L, E, hN, hL, all⟩ : Asked eps T).N L (E o) a b - Es o a b‖ < ε := by
  choose C hC using fun o => a_positive_matrix_is_a_square (hp o)
  let err : (Fin k → Matrix (Fin n) (Fin n) ℂ) → ℝ := fun B => ∑ o, bulk ((B o)ᴴ * B o - Es o)
  have cont : Continuous err := continuous_finsetSum _ fun o _ => bulk_continuous.comp
    ((((continuous_apply o).matrix_conjTranspose).matrix_mul (continuous_apply o)).sub continuous_const)
  obtain ⟨L, S, X, hL, hsum, he, hX⟩ := every_family_is_approached C (by rw [← h1]; exact Finset.sum_congr rfl fun o _ => (hC o).symm) err cont
    (by simp only [err, ← hC, sub_self]; simp [bulk]) (ε / 2) (by positivity)
  let E : Fin k → Event n := fun o => [S o] ++ if (o : ℕ) = 0 then X else []
  have bE : ∀ o, backOf 1 L (E o) = ((L : ℂ)⁻¹ • runNum (S o))ᴴ * ((L : ℂ)⁻¹ • runNum (S o)) + if (o : ℕ) = 0 then backOf 1 L X else 0 := fun o => by
    rw [show E o = [S o] ++ if (o : ℕ) = 0 then X else [] from rfl, backOf_append]
    congr 1
    · rw [backOf_squares, conjTranspose_smul, smul_mul_smul_comm, star_inv₀, Complex.star_def, Complex.conj_natCast, ← mul_inv, ← sq]
      simp [squares]
    · split_ifs
      · rfl
      · simp [backOf]
  have sum1 : 0 < k → ∑ o, backOf 1 L (E o) = 1 := fun hk => by
    rw [← hsum, backOf_append]
    simp only [bE, Finset.sum_add_distrib]
    congr 1
    · rw [backOf_squares, squares_ofFn, Finset.smul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [conjTranspose_smul, smul_mul_smul_comm, star_inv₀, Complex.star_def, Complex.conj_natCast, ← mul_inv, ← sq]
    · rw [Finset.sum_eq_single ⟨0, hk⟩ (fun o _ h => if_neg fun c => h (Fin.ext c)) (by simp)]; simp
  have all : ∀ F : Kept n, ∑ o, share eps T 1 L (E o) F.1 = 1 := fun F => by
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exfalso
        have a := rho_trace F
        rw [← mul_one (rho F.1), ← h1] at a
        simp at a
      · exact hk
    simp only [fun o => (the_share_is_a_trace eps heps T hT 1 L le_rfl hL (E o) F).1]
    rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, sum1 hk, mul_one, rho_trace F, Complex.one_re]
  refine ⟨1, L, E, le_rfl, hL, all, fun o a b => ?_⟩
  show ‖backOf 1 L (E o) a b - Es o a b‖ < ε
  have p1 : ‖(((L : ℂ)⁻¹ • runNum (S o))ᴴ * ((L : ℂ)⁻¹ • runNum (S o)) - Es o) a b‖ < ε / 2 :=
    ((entry_le_bulk _ a b).trans (Finset.single_le_sum (f := fun o => bulk (((L : ℂ)⁻¹ • runNum (S o))ᴴ * ((L : ℂ)⁻¹ • runNum (S o)) - Es o))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ o))).trans_lt he
  have p2 : ‖(if (o : ℕ) = 0 then backOf 1 L X else 0) a b‖ < ε / 2 := by
    split_ifs
    · exact (entry_le_bulk _ a b).trans_lt hX
    · simpa using hε
  rw [bE, show ∀ A B D : Matrix (Fin n) (Fin n) ℂ, (A + B) a b - D a b = (A - D) a b + B a b from fun A B D => by
    simp only [Matrix.add_apply, Matrix.sub_apply]; ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **7. Every density matrix is approached by families of preparations kept apart.** -/
theorem every_density_is_approached (ρ : Matrix (Fin n) (Fin n) ℂ) (hp : ρ.PosSemidef) (h1 : ρ.trace = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Kept n, ∀ a b, ‖rho F.1 a b - ρ a b‖ < ε := by
  obtain ⟨v, hv⟩ := a_positive_matrix_is_a_sum_of_outer_products hp
  let g : ℕ → Fin n → Fin n → GaussianInt := fun m α k => ⟨round ((m : ℝ) * (v α k).re), round ((m : ℝ) * (v α k).im)⟩
  let w : ℕ → Fin n → Fin n → ℂ := fun m α => (m : ℂ)⁻¹ • (GaussianInt.toComplex ∘ g m α)
  have lim : Filter.Tendsto w Filter.atTop (nhds v) := tendsto_pi_nhds.2 fun α => tendsto_rounded (v α)
  let W : (Fin n → Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun u => ∑ α, vecMulVec (u α) (star (u α))
  have ent : ∀ u a b, W u a b = ∑ α, u α a * star (u α b) := fun u a b => by simp [W, Matrix.sum_apply, vecMulVec_apply]
  have cW : ∀ a b, Continuous fun u => W u a b := fun a b => by
    simp only [ent]
    exact continuous_finsetSum _ fun α _ => (continuous_apply_apply α a).mul (continuous_apply_apply α b).star
  have ctr : Continuous fun u => ((W u).trace.re : ℝ) := by
    simp only [trace, diag_apply]
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => cW a a)
  have Wv : W v = ρ := hv.symm
  have t1 : (W v).trace.re = 1 := by rw [Wv, h1, Complex.one_re]
  let err : (Fin n → Fin n → ℂ) → ℝ := fun u => ∑ a, ∑ b, ‖(((W u).trace.re : ℝ) : ℂ)⁻¹ * W u a b - ρ a b‖
  have cerr : ContinuousAt err v := by
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
    refine (Filter.Tendsto.sub (Filter.Tendsto.mul (Filter.Tendsto.inv₀ ?_ ?_) ((cW a b).tendsto v)) tendsto_const_nhds).norm
    · exact (Complex.continuous_ofReal.comp ctr).tendsto v
    · rw [t1]; simp
  have err0 : err v = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [t1, Wv]; simp
  have ev := (((cerr.tendsto.comp lim).eventually (gt_mem_nhds (by rw [err0]; exact hε))).and
    (((ctr.tendsto v).comp lim).eventually (lt_mem_nhds (by rw [t1]; exact one_pos)))).and (Filter.eventually_gt_atTop 0)
  obtain ⟨m, ⟨h2, h3⟩, hm⟩ := ev.exists
  simp only [Function.comp] at h2 h3
  have m0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have mr : (0 : ℝ) < m := by exact_mod_cast hm
  choose P hP using fun α => every_doubled_number_is_a_familys (g m α)
  have num : ∀ α, famNum (P α) = ((2 * m : ℝ) : ℂ) • w m α := fun α => by
    rw [hP]; funext k; simp only [w, Pi.smul_apply, Function.comp_apply, smul_eq_mul]; push_cast; field_simp
  have out : outerOf (List.ofFn P) = (((2 * m) ^ 2 : ℝ) : ℂ) • W (w m) := by
    rw [outerOf, List.map_ofFn, List.sum_ofFn, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Function.comp, num]
    ext a b; simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have c0 : (0 : ℝ) < (2 * m) ^ 2 := by positivity
  have c1 : (((2 * m) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 c0.ne'
  have tr : (outerOf (List.ofFn P)).trace.re = (2 * m) ^ 2 * (W (w m)).trace.re := by rw [out, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  refine ⟨⟨List.ofFn P, some_is_kept fun z => ?_⟩, fun a b => ?_⟩
  · rw [z] at tr; simp only [trace_zero, Complex.zero_re] at tr; exact (mul_pos c0 h3).ne tr
  · have e : rho (List.ofFn P) a b = (((W (w m)).trace.re : ℝ) : ℂ)⁻¹ * W (w m) a b := by
      rw [rho, tr, out, smul_smul, Complex.ofReal_mul, mul_inv, mul_comm _ (((W (w m)).trace.re : ℝ) : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ c1, mul_one]
      rfl
    show ‖rho (List.ofFn P) a b - ρ a b‖ < ε
    rw [e]
    exact ((Finset.single_le_sum (f := fun b => ‖(((W (w m)).trace.re : ℝ) : ℂ)⁻¹ * W (w m) a b - ρ a b‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, ‖(((W (w m)).trace.re : ℝ) : ℂ)⁻¹ * W (w m) a b - ρ a b‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))).trans_lt h2

include heps hT in
/-- **8. Every channel is approached by changes, on every state at once.** -/
theorem every_channel_is_approached (K : Fin r → Matrix (Fin n) (Fin n) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Change eps T, ∀ F : Kept n, ∀ a b, ‖rho (endsKept p.E F.1) a b - (∑ i, K i * rho F.1 * (K i)ᴴ) a b‖ < ε := by
  let err : (Fin r → Matrix (Fin n) (Fin n) ℂ) → ℝ := fun B => ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ‖B i a c * star (B i b d) - K i a c * star (K i b d)‖
  have en : ∀ i (a c : Fin n), Continuous fun B : Fin r → Matrix (Fin n) (Fin n) ℂ => B i a c := fun i a c =>
    (continuous_apply c).comp ((continuous_apply a).comp (continuous_apply i))
  have cont : Continuous err := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => (((en i a c).mul (en i b d).star).sub continuous_const).norm
  obtain ⟨L, S, X, hL, hsum, he, hX⟩ := every_family_is_approached K hK err cont (by simp [err]) (ε / 2) (by positivity)
  let E : Event n := List.ofFn S ++ X
  have all := (the_bills_say eps heps T hT 1 L le_rfl hL E).2.2 hsum
  refine ⟨⟨1, L, E, le_rfl, hL, all⟩, fun F a b => ?_⟩
  show ‖rho (endsKept E F.1) a b - _‖ < ε
  rw [(a_change_carries_states_on 1 L le_rfl hL E hsum F).2]
  set ρ := rho F.1
  have small : ∀ c d, ‖ρ c d‖ ≤ 1 := fun c d => (entries_under_the_trace (rho_pos F.1) c d).trans (by rw [rho_trace F, Complex.one_re])
  let B : Fin r → Matrix (Fin n) (Fin n) ℂ := fun i => (L : ℂ)⁻¹ • runNum (S i)
  have split : actOf 1 L E ρ = (∑ i, B i * ρ * (B i)ᴴ) + actOf 1 L X ρ := by
    rw [actOf_apply, actOf_apply, List.map_append, List.sum_append, smul_add, List.map_ofFn, List.sum_ofFn, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B, Function.comp]
    rw [conjTranspose_smul, smul_mul_assoc, smul_mul_smul_comm, star_inv₀, Complex.star_def, Complex.conj_natCast, ← mul_inv, ← sq]
    congr 1; push_cast; rw [one_mul, one_div]
  have rest : ‖actOf 1 L X ρ a b‖ < ε / 2 := by
    have pX : (actOf 1 L X ρ).PosSemidef := by
      have l : ∀ X : Event n, ((X.map fun S => runNum S * ρ * (runNum S)ᴴ).sum).PosSemidef := fun X => by
        induction X with
        | nil => simpa using PosSemidef.zero
        | cons S X ih => rw [List.map_cons, List.sum_cons]; exact ((rho_pos F.1).mul_mul_conjTranspose_same (runNum S)).add ih
      rw [actOf_apply, Complex.coe_smul]; exact (l X).smul (by positivity)
    refine (entries_under_the_trace pX a b).trans_lt (lt_of_le_of_lt ?_ hX)
    rw [the_trace_of_what_it_makes, trace, Complex.re_sum]
    simp only [diag_apply, mul_apply]
    rw [bulk, Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (small c d)
  have main : ‖(∑ i, B i * ρ * (B i)ᴴ) a b - (∑ i, K i * ρ * (K i)ᴴ) a b‖ < ε / 2 := by
    refine lt_of_le_of_lt ?_ he
    have form : ∀ (A : Fin r → Matrix (Fin n) (Fin n) ℂ), (∑ i, A i * ρ * (A i)ᴴ) a b = ∑ i, ∑ c, ∑ d, A i a c * star (A i b d) * ρ c d := fun A => by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_apply]
      simp only [mul_apply, conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [form, form, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have one : ‖(∑ c, ∑ d, B i a c * star (B i b d) * ρ c d) - ∑ c, ∑ d, K i a c * star (K i b d) * ρ c d‖ ≤
        ∑ c, ∑ d, ‖B i a c * star (B i b d) - K i a c * star (K i b d)‖ := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      rw [← sub_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (small c d)
    refine one.trans ?_
    have nn : ∀ a b, 0 ≤ ∑ c, ∑ d, ‖B i a c * star (B i b d) - K i a c * star (K i b d)‖ := fun a b =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact (Finset.single_le_sum (f := fun b => ∑ c, ∑ d, ‖B i a c * star (B i b d) - K i a c * star (K i b d)‖) (fun b _ => nn a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ∑ c, ∑ d, ‖B i a c * star (B i b d) - K i a c * star (K i b d)‖)
        (fun a _ => Finset.sum_nonneg fun b _ => nn a b) (Finset.mem_univ a))
  rw [split, Matrix.add_apply, add_sub_right_comm]
  exact (norm_add_le _ _).trans_lt (by linarith)

include heps hT in
/-- **9. The far end as ruled, on every number of rings.** The fragment has a representation meeting items (i) to (iv) and
(vi), in which every positive contraction, density matrix and finite measurement is approached, and every unitary turn is
approached by a change. -/
theorem the_far_end_as_ruled : APFTarget.StrongTargetAsRuled (fragment eps heps T hT) (changes eps heps T hT) := by
  have meas : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, APFTarget.PosContraction (Es i)) → (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (M : Asked eps T) (σ : Fin M.k ≃ Fin k), ∀ o, APFTarget.Near ε (backOf M.N M.L (M.E o)) (Es (σ o)) := by
    intro k Es hp h1 ε hε
    obtain ⟨N, L, E, hN, hL, all, h⟩ := every_measurement_is_approached eps heps T hT k Es (fun o => (pos_iff _).1 (hp o).1) h1 ε hε
    exact ⟨⟨k, N, L, E, hN, hL, all⟩, Equiv.refl _, fun o => near_of (h o)⟩
  refine ⟨sound eps heps T hT, every_change_is_a_channel eps heps T hT, ⟨?_, ?_, meas⟩, ?_⟩
  · intro A hA ε hε
    change Matrix (Fin n) (Fin n) ℂ at A
    obtain ⟨M, σ, h⟩ := meas 2 ![A, 1 - A] (fun i => by
      fin_cases i
      · exact hA
      · refine ⟨hA.2, ?_⟩
        show APFTarget.Pos (1 - (1 - A))
        rw [sub_sub_cancel]; exact hA.1) (by simp [Fin.sum_univ_two]) ε hε
    refine ⟨(fragment eps heps T hT).effectOf M (σ.symm 0), ?_⟩
    have := h (σ.symm 0)
    rwa [Equiv.apply_symm_apply] at this
  · intro ρ hρ ε hε
    obtain ⟨F, h⟩ := every_density_is_approached ρ ((pos_iff _).1 hρ.1) hρ.2 ε hε
    exact ⟨F, near_of h⟩
  · intro Q hQ ε hε
    obtain ⟨p, h⟩ := every_channel_is_approached eps heps T hT (r := 1) (fun _ => Q)
      (by rw [Fin.sum_univ_one]; exact hQ) ε hε
    refine ⟨p, fun F => near_of fun a b => ?_⟩
    have := h F a b
    rw [Fin.sum_univ_one] at this
    exact this

end APFSib.ClosingOnTheOccupant
