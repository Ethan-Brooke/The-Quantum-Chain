/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 310, 2026-11-30; not gated, not reviewed)
name: APFOne_a_runs_frame_is_a_scalar_times_a_unitary_so_its_two_entries_have_one_size_and_the_one_worlds_branch_maps_are_rational_sized_scalars_times_gaussian_matrices
title: A run's frame is a scalar times a unitary, so its two entries have one size; and the one world's branch maps
 are rational-sized scalars times Gaussian matrices (hG)
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 11:24 Pacific: "proceed". Sib's MSG_292 (11:09): frame_fix needs the
 frame's two entries of one size, and hG for the one world's own instruments is the builder's. This seat's pass 309
 (APFOne.Reach, APFOne.ReachThm, row 186), pass 297's Gaussian table (qwGtab, map_ct_toC), and pass 305's world
 (gadgetRaw_gform, xreadRaw_gform, quarterRaw_gform, scale_gTotal_rat, scale_wTotal_rat,
 the_one_world_meets_the_far_end_as_ruled).
status: PROVED, from the files named; no hypothesis.
statement: in words.
 1. (gtab_unit) Each of the quarter word's 384 maps at the twelve class places, Gaussian entries, has Gᴴ G equal to
    one or twice one, checked by decision.
 2. (gProd_unit, qMap_unit) So the Gaussian product along any run has Gᴴ G a positive whole multiple of one, and the
    map a run applies is a scalar times a unitary: Mᴴ M = r · 1 with r > 0.
 3. (mono_unit_sizes) A monomial matrix with Mᴴ M = r · 1 has its two nonzero entries of one size.
 4. (a_run_to_every_place_of_its_parity_at_every_context_with_a_frame_of_one_size) Row 186's run, to every place of
    the start's parity at every context, has a monomial map that is a scalar times a unitary, its two entries of one
    size: what frame_fix (row 187) asks of a walked helper's frame.
 5. (world_hG) For every sem whose four instruments are the one world's raw ones (pass 305's equalities), every branch
    map is a rational-sized scalar times a Gaussian matrix: the hypothesis hG of rows 181 and 188.
 6. (the_one_worlds_branch_maps_are_rational_sized_scalars_times_gaussian_matrices) Pass 305's sem has them.
note: The clean gadget's coin has whole parts; what never comes back is its turn, not its entries, and the scale's
 square is rational (scale_gTotal_rat). No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_from_every_situation_a_run_of_quarter_words_reaches_every_place_of_its_parity_at_every_context_with_a_monomial_map
import Theorems.Thm_APFOne_a_process_tree_acts_on_a_mixture_through_the_operators_along_its_leaves_and_at_every_situation_the_one_world_meets_the_far_end_as_ruled

set_option autoImplicit false

open APFPaper6.TurnRule3 APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFOne.Reach APFOne.ReachThm
open scoped Matrix

namespace APFOne.FrameThm

theorem gtab_unit (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (j : Fin 32) :
    (qwGtab c x y j)ᴴ * qwGtab c x y j = 1 ∨ (qwGtab c x y j)ᴴ * qwGtab c x y j = (2 : GaussianInt) • 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases c <;> fin_cases j <;> decide

theorem gProd_unit (js : List (Fin 32)) : ∀ (c : Fin 3) (x y : ℤ), (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) →
    ∃ n : ℕ, 0 < n ∧ (gProd c x y js)ᴴ * gProd c x y js = ((n : GaussianInt)) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
  induction js with
  | nil => intro c x y _ _; exact ⟨1, one_pos, by simp [gProd]⟩
  | cons j js ih =>
    intro c x y hx hy
    have hx' : (cNext c x y j).2.1 = 0 ∨ (cNext c x y j).2.1 = 1 := by
      unfold cNext; split_ifs
      · exact Int.emod_two_eq_zero_or_one _
      · exact hx
    have hy' : (cNext c x y j).2.2 = 0 ∨ (cNext c x y j).2.2 = 1 := by
      unfold cNext; split_ifs
      · exact Int.emod_two_eq_zero_or_one _
      · exact hy
    obtain ⟨n, hn, e⟩ := ih (cNext c x y j).1 (cNext c x y j).2.1 (cNext c x y j).2.2 hx' hy'
    simp only [gProd]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (gProd _ _ _ js)ᴴ, e, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
    rcases gtab_unit c x y hx hy j with h | h
    · exact ⟨n, hn, by rw [h]⟩
    · refine ⟨n * 2, by omega, ?_⟩
      rw [h, smul_smul]
      push_cast
      rfl

theorem qMap_unit (s : Sit) (js : List (Fin 32)) :
    ∃ r : ℝ, 0 < r ∧ (qMap s js)ᴴ * qMap s js = (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨l, hl, e⟩ := qMap_eq s js
  obtain ⟨n, hn, h⟩ := gProd_unit js s.2.1 (s.2.2.x % 2) (s.2.2.y % 2)
    (Int.emod_two_eq_zero_or_one _) (Int.emod_two_eq_zero_or_one _)
  refine ⟨Complex.normSq l * n, mul_pos (Complex.normSq_pos.mpr hl) (by exact_mod_cast hn), ?_⟩
  rw [e, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_ct_toC, ← Matrix.map_mul,
    h]
  ext a b
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · simp [Complex.normSq_eq_conj_mul_self, mul_comm]
  · simp

theorem mono_unit_sizes (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Monomial M) (r : ℂ)
    (h : Mᴴ * M = r • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    (M 0 1 = 0 ∧ M 1 0 = 0 ∧ Complex.normSq (M 0 0) = Complex.normSq (M 1 1)) ∨
      (M 0 0 = 0 ∧ M 1 1 = 0 ∧ Complex.normSq (M 0 1) = Complex.normSq (M 1 0)) := by
  have e0 := congrFun (congrFun h 0) 0
  have e1 := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at e0 e1
  rcases hM with ⟨a1, a2, _, _⟩ | ⟨a1, a2, _, _⟩
  · left
    refine ⟨a1, a2, ?_⟩
    rw [a2, star_zero, zero_mul, add_zero] at e0
    rw [a1, star_zero, zero_mul, zero_add] at e1
    have : ((Complex.normSq (M 0 0) : ℝ) : ℂ) = ((Complex.normSq (M 1 1) : ℝ) : ℂ) := by
      rw [Complex.star_def] at e0 e1
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, e0, e1]
    exact_mod_cast this
  · right
    refine ⟨a1, a2, ?_⟩
    rw [a1, star_zero, zero_mul, zero_add] at e0
    rw [a2, star_zero, zero_mul, add_zero] at e1
    have : ((Complex.normSq (M 0 1) : ℝ) : ℂ) = ((Complex.normSq (M 1 0) : ℝ) : ℂ) := by
      rw [Complex.star_def] at e0 e1
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, e1, e0]
    exact_mod_cast this

theorem a_run_to_every_place_of_its_parity_at_every_context_with_a_frame_of_one_size
    (s : Sit) (p : V3) (hp : APFOne.Parity.par p = APFOne.Parity.par s.2.2) (c : Fin 3) :
    ∃ js, (qRun s js).2.2 = p ∧ (qRun s js).2.1 = c ∧ Monomial (qMap s js) ∧
      (∃ r : ℝ, 0 < r ∧ (qMap s js)ᴴ * qMap s js = (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ((qMap s js 0 1 = 0 ∧ qMap s js 1 0 = 0 ∧ Complex.normSq (qMap s js 0 0) = Complex.normSq (qMap s js 1 1)) ∨
        (qMap s js 0 0 = 0 ∧ qMap s js 1 1 = 0 ∧ Complex.normSq (qMap s js 0 1) = Complex.normSq (qMap s js 1 0))) := by
  obtain ⟨js, h1, h2, h3⟩ := reach s p hp c
  obtain ⟨r, hr, hu⟩ := qMap_unit s js
  exact ⟨js, h1, h2, h3, ⟨r, hr, hu⟩, mono_unit_sizes _ h3 _ hu⟩

theorem world_hG (sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) :
    ∀ s (a : Fin 4) j, ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2) (Fin 2) ℂ), Complex.normSq lam = r ∧
      (∀ i k, ∃ z : GaussianInt, G i k = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G := by
  intro s a
  fin_cases a
  · have key : ∀ j : Fin (worldGadget s).n, ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2) (Fin 2) ℂ),
        Complex.normSq lam = r ∧ (∀ i k, ∃ z : GaussianInt, G i k = GaussianInt.toComplex z) ∧
        (worldGadget s).K j = lam • G := by
      rw [worldGadget_eq]
      exact APFOne.TreeMixThm.gadgetRaw_gform _ _ _ _ _ s (APFOne.TreeMixThm.scale_gTotal_rat s)
    rw [← h0 s] at key
    exact key
  · have key : ∀ j : Fin (worldXread s).n, ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2) (Fin 2) ℂ),
        Complex.normSq lam = r ∧ (∀ i k, ∃ z : GaussianInt, G i k = GaussianInt.toComplex z) ∧
        (worldXread s).K j = lam • G := by
      rw [worldXread_eq]
      exact APFOne.TreeMixThm.xreadRaw_gform _ _ _ _ _ _ _ _
        ⟨1 / 8, by rw [normSq_scale' 8 (by norm_num)]; push_cast; ring⟩
    rw [← h1 s] at key
    exact key
  · have key : ∀ j : Fin (quarterRaw s).n, ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2) (Fin 2) ℂ),
        Complex.normSq lam = r ∧ (∀ i k, ∃ z : GaussianInt, G i k = GaussianInt.toComplex z) ∧
        (quarterRaw s).K j = lam • G := APFOne.TreeMixThm.quarterRaw_gform s
    rw [← h2 s] at key
    exact key
  · have key : ∀ j : Fin (APFSib.WeakGadget.worldWeak s).n, ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2) (Fin 2) ℂ),
        Complex.normSq lam = r ∧ (∀ i k, ∃ z : GaussianInt, G i k = GaussianInt.toComplex z) ∧
        (APFSib.WeakGadget.worldWeak s).K j = lam • G := by
      rw [APFSib.WeakGadget.worldWeak_eq]
      exact APFOne.TreeMixThm.gadgetRaw_gform _ _ _ _ _ s (APFOne.TreeMixThm.scale_wTotal_rat s)
    rw [← h3 s] at key
    exact key

theorem the_one_worlds_branch_maps_are_rational_sized_scalars_times_gaussian_matrices :
    ∃ sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) ∧
      ∀ s (a : Fin 4) j, ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2) (Fin 2) ℂ), Complex.normSq lam = r ∧
        (∀ i k, ∃ z : GaussianInt, G i k = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G := by
  obtain ⟨sem, h0, h1, h2, h3, -⟩ := APFOne.TreeMixThm.the_one_world_meets_the_far_end_as_ruled
  exact ⟨sem, h0, h1, h2, h3, world_hG sem h0 h1 h2 h3⟩

end APFOne.FrameThm
