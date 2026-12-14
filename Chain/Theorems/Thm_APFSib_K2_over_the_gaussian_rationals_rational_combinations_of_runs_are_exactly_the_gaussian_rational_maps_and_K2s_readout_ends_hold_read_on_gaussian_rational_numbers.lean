/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K2_over_the_gaussian_rationals_rational_combinations_of_runs_are_exactly_the_gaussian_rational_maps_and_K2s_readout_ends_hold_read_on_gaussian_rational_numbers
title: K2 over the Gaussian rationals: rational combinations of the occupant's runs are exactly the Gaussian rational
 maps, and K2's readout ends hold read on Gaussian rational numbers
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 08:17: "2", to Sib's offer in MSG sib 401 (filed 08:16): test whether K2's readout ends hold
 with numbers in the Gaussian rationals in place of the complex numbers. Used, from the master: the runs of ring
 knocks and ring exchanges and their matrices (RMove, rmat, ract, D, P); the K2 readout on n rings, with clauses 7, 9
 and 11 (two runs told apart up to a common phase; the certain effect; states determine the order; the score null
 space is nought).
status: PROVED (standard axioms). Nothing is derived from the inputs beyond what is stated.
statement: in words. Numbers are on the occupant's n rings; a run is a word of ring knocks and ring exchanges, and
 its matrix the master's ract.
 1. Gaussian rationals are closed under sums, products and rational multiples.
 2. Every run's matrix is a Gaussian rational map.
 3. So every rational combination of runs is a Gaussian rational map.
 4. Each map with one entry one is half a difference of two runs: an exchange, and the exchange with its ring
    knocked twice.
 5. Each such map times i is a rational combination of runs.
 6. So every Gaussian rational map is a rational combination of runs: rational combinations of runs are exactly the
    Gaussian rational maps.
 7. The Gaussian rational numbers on the n rings are dense among all numbers, and a state's reading of a map, and a
    two-ended score, change continuously with the numbers.
 8. States at Gaussian rational numbers determine the order: a map is positive exactly when it is self-adjoint and
    every such state reads it at least nought.
 9. The unit is the only self-adjoint effect every state at a Gaussian rational number reads as the unit.
 10. Two runs are told apart by a completed context at Gaussian rational numbers exactly when they differ by more
    than a common phase.
 11. A map every two-ended score at Gaussian rational numbers reads as nought is nought.
 12. (K2 over the Gaussian rationals.) Statements 6, 8, 9, 10 and 11 together.
note: What it shows. The test passes. The occupant's runs, combined with rational weights, give exactly the Gaussian
 rational maps: the readout algebra over the rationals has the Gaussian rationals as its scalars, no more and no
 less. K2's readout ends that read through states or scores hold when the states and scores are read only at
 Gaussian rational numbers, because those are dense and the readings are continuous. So the readout needs no number
 that is not a ratio of tallies' numbers (Closet c70deb3), with the complex numbers as their closure. Rational
 weights are what a finite family's counts give. It does not show: that record 165 leaves the count (K2's ends of
 record are still stated on the raw form over the complex numbers, and these statements read them there); that the
 effects need only be Gaussian rational maps (statements 8 to 11 still range over every map). No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2OverTheGaussianRationalsAGaussianRationalNumberVectorAndMapAndTheGaussianRationalNumbersOnNRings
import Theorems.Thm_APFSib_K2_readout_on_n_rings_the_adjoint_of_a_runs_matrix_is_its_walk_back_the_two_ended_scores_are_phase_blind_context_and_adjoint_saturated_and_separate_so_the_null_space_is_nought
import Theorems.Thm_APFSib_K2_clause_7_on_n_rings_two_runs_are_told_apart_by_a_completed_context_exactly_when_they_differ_by_more_than_a_common_phase_and_states_alone_do_not_separate
import Theorems.Thm_APFSib_K2_clause_9_on_n_rings_the_unit_is_the_certain_effect_every_state_at_a_number_of_size_one_reads_it_as_one_and_it_is_the_only_self_adjoint_effect_read_as_every_states_size
import Theorems.Thm_APFSib_K2_clause_11_on_n_rings_states_determine_the_order_an_effect_every_state_reads_between_nought_and_its_size_lies_between_nought_and_the_unit_and_measurements_are_sound
import Mathlib.Topology.Instances.Rat
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false

namespace APFSib.K2OverGaussRat

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K2Readout Matrix Complex
open scoped ComplexOrder

variable {n : ℕ}

/-! ### 1. Closure -/

theorem isGaussRat_zero : IsGaussRat 0 := ⟨0, 0, by simp⟩

theorem isGaussRat_one : IsGaussRat 1 := ⟨1, 0, by simp⟩

theorem isGaussRat_I : IsGaussRat I := ⟨0, 1, by simp⟩

theorem IsGaussRat.add {z w : ℂ} (hz : IsGaussRat z) (hw : IsGaussRat w) : IsGaussRat (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem IsGaussRat.mul {z w : ℂ} (hz : IsGaussRat z) (hw : IsGaussRat w) : IsGaussRat (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  refine ⟨a * c - b * d, a * d + b * c, ?_⟩
  push_cast
  linear_combination ((b : ℂ) * d) * I_sq

theorem IsGaussRat.qmul (q : ℚ) {z : ℂ} (hz : IsGaussRat z) : IsGaussRat ((q : ℂ) * z) :=
  IsGaussRat.mul (⟨q, 0, by simp⟩ : IsGaussRat (q : ℂ)) hz

theorem isGaussRat_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, IsGaussRat (f i)) :
    IsGaussRat (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsGaussRat (fun _ _ => IsGaussRat.add) isGaussRat_zero h

/-! ### 2, 3. Runs and their rational combinations -/

/-- 2. A move's matrix is a Gaussian rational map. -/
theorem rmat_isGaussRatMat (m : RMove n) : IsGaussRatMat (rmat m) := by
  intro a b
  cases m with
  | knock k =>
    simp only [rmat, D, diagonal_apply]
    split_ifs with h
    · by_cases hk : a = k
      · subst hk; simp only [Function.update_self]; exact isGaussRat_I
      · simp only [Function.update_of_ne hk, Pi.one_apply]; exact isGaussRat_one
    · exact isGaussRat_zero
  | exch σ =>
    simp only [rmat, P, of_apply]
    split_ifs
    · exact isGaussRat_one
    · exact isGaussRat_zero

/-- 2. Every run's matrix is a Gaussian rational map. -/
theorem ract_isGaussRatMat (w : List (RMove n)) : IsGaussRatMat (ract w) := by
  induction w with
  | nil =>
    intro a b
    simp only [ract, one_apply]
    split_ifs
    · exact isGaussRat_one
    · exact isGaussRat_zero
  | cons m w ih =>
    intro a b
    rw [ract, mul_apply]
    exact isGaussRat_sum _ _ fun c _ => (rmat_isGaussRatMat m a c).mul (ih c b)

/-- 3. Every rational combination of runs is a Gaussian rational map. -/
theorem every_rational_combination_of_runs_is_a_gaussian_rational_map (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M ∈ Submodule.span ℚ (Set.range (ract (n := n)))) : IsGaussRatMat M := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact ract_isGaussRatMat w
  | zero => intro a b; simpa using isGaussRat_zero
  | add x y _ _ hx hy => intro a b; simpa using (hx a b).add (hy a b)
  | smul q x _ hx => intro a b; rw [Matrix.smul_apply, Rat.smul_def]; exact (hx a b).qmul q

/-! ### 4, 5, 6. Every Gaussian rational map -/

/-- An exchange's matrix times a map reads the map at the exchanged ring. -/
theorem P_mul_apply (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    (P σ * M) x y = M (σ x) y := by
  rw [mul_apply]
  simp [P, of_apply, ite_mul, Finset.sum_ite_eq']

/-- The knock of ring `b` twice: minus one on ring `b`, one elsewhere. -/
theorem D_mul_D_apply (b c y : Fin n) :
    (D b * D b) c y = if c = y then (if c = b then -1 else 1) else 0 := by
  rw [D, diagonal_mul_diagonal, diagonal_apply]
  by_cases h1 : c = y
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : c = b
    · rw [if_pos h2, h2]; simp
    · rw [if_neg h2]; simp [Function.update_of_ne h2]
  · rw [if_neg h1, if_neg h1]

/-- 4. Each map with one entry one is half a difference of two runs. -/
theorem single_eq_runs (a b : Fin n) :
    Matrix.single a b (1 : ℂ) = (1 / 2 : ℚ) • (ract [RMove.exch (Equiv.swap a b)] -
      ract [RMove.exch (Equiv.swap a b), RMove.knock b, RMove.knock b]) := by
  ext x y
  rw [Matrix.smul_apply, Rat.smul_def, Matrix.sub_apply]
  simp only [ract, rmat, mul_one]
  rw [P_mul_apply, D_mul_D_apply]
  simp only [P, of_apply, Matrix.single_apply]
  by_cases hx : x = a
  · subst hx
    simp only [Equiv.swap_apply_left]
    by_cases hy : y = b
    · subst hy; norm_num
    · simp [hy, Ne.symm hy]
  · have hsx : Equiv.swap a b x ≠ b := by
      intro h; apply hx; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h; exact h
    by_cases hy : y = Equiv.swap a b x
    · subst hy; simp [Ne.symm hx, hsx]
    · simp [Ne.symm hx, hy, Ne.symm hy]

/-- 5. Each map with one entry one, times `i`, is a rational combination of runs. -/
theorem I_single_eq_runs (a b : Fin n) :
    I • Matrix.single a b (1 : ℂ) = ract [RMove.exch (Equiv.swap a b), RMove.knock b] -
      ract [RMove.exch (Equiv.swap a b)] + Matrix.single a b (1 : ℂ) := by
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply, ract, rmat, mul_one]
  rw [P_mul_apply]
  simp only [P, of_apply, Matrix.single_apply, D, diagonal_apply]
  by_cases hx : x = a
  · subst hx
    simp only [Equiv.swap_apply_left]
    by_cases hy : y = b
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  · have hsx : Equiv.swap a b x ≠ b := by
      intro h; apply hx; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h; exact h
    by_cases hy : y = Equiv.swap a b x
    · subst hy; simp [Ne.symm hx, hsx]
    · simp [Ne.symm hx, hy, Ne.symm hy]

theorem single_mem (a b : Fin n) : Matrix.single a b (1 : ℂ) ∈ Submodule.span ℚ (Set.range (ract (n := n))) := by
  rw [single_eq_runs]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    (Submodule.subset_span ⟨_, rfl⟩))

theorem I_single_mem (a b : Fin n) :
    I • Matrix.single a b (1 : ℂ) ∈ Submodule.span ℚ (Set.range (ract (n := n))) := by
  rw [I_single_eq_runs]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    (Submodule.subset_span ⟨_, rfl⟩)) (single_mem a b)

/-- 6. Every Gaussian rational map is a rational combination of runs. -/
theorem every_gaussian_rational_map_is_a_rational_combination_of_runs (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsGaussRatMat M) : M ∈ Submodule.span ℚ (Set.range (ract (n := n))) := by
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  obtain ⟨p, q, hpq⟩ := hM a b
  have e : Matrix.single a b (M a b) = p • Matrix.single a b (1 : ℂ) + q • (I • Matrix.single a b (1 : ℂ)) := by
    ext x y
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def, Rat.smul_def,
      Matrix.single_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> simp [hpq]
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (single_mem a b)) (Submodule.smul_mem _ _ (I_single_mem a b))

/-- 6. Rational combinations of runs are exactly the Gaussian rational maps. -/
theorem rational_combinations_of_runs_are_exactly_the_gaussian_rational_maps (M : Matrix (Fin n) (Fin n) ℂ) :
    M ∈ Submodule.span ℚ (Set.range (ract (n := n))) ↔ IsGaussRatMat M :=
  ⟨every_rational_combination_of_runs_is_a_gaussian_rational_map M,
    every_gaussian_rational_map_is_a_rational_combination_of_runs M⟩

/-! ### 7. Density and continuity -/

theorem gq_denseRange : DenseRange gq := by
  have h := (Rat.denseRange_cast.prodMap Rat.denseRange_cast : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)))
  have h2 := (Complex.equivRealProdCLM.symm.surjective.denseRange).comp h
    Complex.equivRealProdCLM.symm.continuous
  convert h2 using 1
  funext q
  simp [gq, Complex.equivRealProdCLM_symm_apply]

/-- 7. The Gaussian rational numbers on the n rings are dense. -/
theorem the_gaussian_rational_numbers_are_dense : DenseRange (gvec (n := n)) :=
  DenseRange.piMap (fun _ => gq_denseRange)

/-- 7. A two-ended score changes continuously with both numbers. -/
theorem continuous_twoEnded (X : Matrix (Fin n) (Fin n) ℂ) :
    Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) => twoEnded p.1 p.2 X := by
  have e : (fun p : (Fin n → ℂ) × (Fin n → ℂ) => twoEnded p.1 p.2 X) =
      fun p => (∑ i, star (p.2 i) * ∑ j, X i j * p.1 j).re := by
    funext p; simp [twoEnded, dotProduct, mulVec]
  rw [e]
  fun_prop

/-- 7. A state's reading of a map changes continuously with the number. -/
theorem continuous_state (A : Matrix (Fin n) (Fin n) ℂ) : Continuous fun y : Fin n → ℂ => state y A :=
  (continuous_twoEnded A).comp (continuous_id.prodMk continuous_id)

/-! ### 8 to 11. K2's readout ends read at Gaussian rational numbers -/

/-- 8. States at Gaussian rational numbers determine the order. -/
theorem states_at_gaussian_rational_numbers_determine_the_order (A : Matrix (Fin n) (Fin n) ℂ) :
    A.PosSemidef ↔ Aᴴ = A ∧ ∀ q, 0 ≤ state (gvec q) A := by
  rw [states_determine_the_order]
  refine ⟨fun h => ⟨h.1, fun q => h.2 _⟩, fun h => ⟨h.1, fun y => ?_⟩⟩
  exact the_gaussian_rational_numbers_are_dense.induction_on (p := fun y => 0 ≤ state y A) y
    (isClosed_le continuous_const (continuous_state A)) h.2

/-- 9. The unit is the only self-adjoint effect every state at a Gaussian rational number reads as the unit. -/
theorem the_certain_effect_read_at_gaussian_rational_numbers (E : Matrix (Fin n) (Fin n) ℂ) (hE : Eᴴ = E)
    (h : ∀ q, state (gvec q) E = state (gvec q) 1) : E = 1 :=
  the_certain_effect_is_the_unit E hE fun y =>
    the_gaussian_rational_numbers_are_dense.induction_on (p := fun y => state y E = state y 1) y
      (isClosed_eq (continuous_state E) (continuous_state 1)) h

/-- 10. Two runs are told apart by a completed context at Gaussian rational numbers exactly when they differ by
more than a common phase. -/
theorem two_runs_told_apart_at_gaussian_rational_numbers (hn : 0 < n) (w w' : List (RMove n)) :
    (∀ q E, state (ract w *ᵥ gvec q) E = state (ract w' *ᵥ gvec q) E) ↔
      ∃ c : ℂ, star c * c = 1 ∧ ract w = c • ract w' := by
  rw [← two_runs_are_told_apart_by_a_completed_context_iff_they_differ_by_more_than_a_common_phase hn]
  refine ⟨fun h x E => ?_, fun h q E => h _ E⟩
  exact the_gaussian_rational_numbers_are_dense.induction_on
    (p := fun x => state (ract w *ᵥ x) E = state (ract w' *ᵥ x) E) x
    (isClosed_eq ((continuous_state E).comp (Continuous.matrix_mulVec continuous_const continuous_id))
      ((continuous_state E).comp (Continuous.matrix_mulVec continuous_const continuous_id))) (fun q => h q E)

/-- 11. A map every two-ended score at Gaussian rational numbers reads as nought is nought. -/
theorem the_score_null_space_at_gaussian_rational_numbers_is_nought (X : Matrix (Fin n) (Fin n) ℂ) :
    (∀ q q', twoEnded (gvec q) (gvec q') X = 0) ↔ X = 0 := by
  rw [← the_score_null_space_is_nought]
  refine ⟨fun h σ hσ => ?_, fun h q q' => h _ ⟨(gvec q, gvec q'), rfl⟩⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := hσ
  have hd : DenseRange (fun p : (Fin n → ℚ × ℚ) × (Fin n → ℚ × ℚ) => (gvec p.1, gvec p.2)) :=
    the_gaussian_rational_numbers_are_dense.prodMap the_gaussian_rational_numbers_are_dense
  exact hd.induction_on (p := fun p => twoEnded p.1 p.2 X = 0) (x, y)
    (isClosed_eq (continuous_twoEnded X) continuous_const) (fun p => h p.1 p.2)

/-- 12. **K2 over the Gaussian rationals.** -/
theorem the_K2_readout_over_the_gaussian_rationals (hn : 0 < n) :
    (∀ M : Matrix (Fin n) (Fin n) ℂ, M ∈ Submodule.span ℚ (Set.range (ract (n := n))) ↔ IsGaussRatMat M) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef ↔ Aᴴ = A ∧ ∀ q, 0 ≤ state (gvec q) A) ∧
    (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ q, state (gvec q) E = state (gvec q) 1) → E = 1) ∧
    (∀ w w' : List (RMove n), (∀ q E, state (ract w *ᵥ gvec q) E = state (ract w' *ᵥ gvec q) E) ↔
      ∃ c : ℂ, star c * c = 1 ∧ ract w = c • ract w') ∧
    (∀ X : Matrix (Fin n) (Fin n) ℂ, (∀ q q', twoEnded (gvec q) (gvec q') X = 0) ↔ X = 0) :=
  ⟨rational_combinations_of_runs_are_exactly_the_gaussian_rational_maps,
    states_at_gaussian_rational_numbers_determine_the_order,
    the_certain_effect_read_at_gaussian_rational_numbers,
    two_runs_told_apart_at_gaussian_rational_numbers hn,
    the_score_null_space_at_gaussian_rational_numbers_is_nought⟩

end APFSib.K2OverGaussRat
