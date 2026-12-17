/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_far_end_on_tallies_the_tallies_fragment_with_its_runs_meets_items_i_to_iv_and_vi_from_the_K2_end_on_tallies_without_the_n_ring_readout_layer
title: The far end on tallies: the tallies' fragment with its runs meets items (i) to (iv) and (vi), from the K2
 end on tallies, without the n-ring readout layer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 19:55 Pacific: "yes proceed", to this seat's question of 19:55: "Should I try
 the tally route, to see whether the far end can stand without record 165?" Builder 487 §3. The far end on file:
 the trace-duality step for any fragment (Sib, 2 December). The K2 end on tallies (row 918's statements, inside row
 2283's end of record): effect soundness on tallies, and a run's map is unitary.
status: PROVED (standard axioms). On the tallies' fragment on n rings as the definitions file types it. No statement
 or proof here names the master's twoEnded, state or scores.
statement: (1) The far end's form of a matrix at a vector is the vector's dot-product form. (2) A positive
 semidefinite matrix is positive for the far end. (3) The complex map of a sum of maps of Gaussian integers is the
 sum of their complex maps. (4) Every effect of the tallies' fragment is a positive contraction (effect soundness on
 tallies). (5) A nonzero number's size is above nought. (6) A number's complex form of the unit is its size.
 (7) The tallies' fragment has the far end's sound form, items (i) to (iv), by trace duality. (8) A run keeps a
 number's size and reads a matrix at the run's number as the conjugated matrix at the number. (9) The matrix of a
 functional read through a conjugation is the conjugated matrix. (10) The tallies' fragment with its runs as its
 processes has a representation meeting items (i) to (iv) and (vi): each state's density is its functional's
 matrix, and each run acts through the one Kraus operator of its complex map. (11) Effect saturation fails: for
 one ring or more, the matrix of one half is a positive contraction that is no effect of the tallies' fragment.
note: Not shown: state saturation (a state's density is a rational density, and a mixture is no state); that a
 run is the physical process the far end means; item (v); that a weight is a probability. Whether record 165 leaves
 the count is the builder's walk's to say. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTalliesFragmentOnNRingsItsStatesNonzeroGaussianNumbersItsEffectsGaussianMapsReadBetweenNoughtAndTheSizeItsWeightTheRatioReadingAndItsRuns
import Theorems.Thm_APFSib_for_any_fragment_a_matrix_representation_of_its_effects_with_a_positive_unital_functional_for_each_state_gives_the_far_ends_sound_form_by_trace_duality

set_option autoImplicit false

namespace APFSib.TheFarEndOnTallies

open APFTarget APFSib.K2OnTallies APFSib.TraceDuality APFSib.TraceDualityThm APFOccupant.RingWordsSpread Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- **1.** The far end's form of a matrix at a vector is the vector's dot-product form. -/
theorem the_far_ends_form_is_the_dot_product_form (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (∑ i, ∑ j, star (v i) * M i j * v j) = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

/-- **2.** A positive semidefinite matrix is positive for the far end. -/
theorem a_positive_semidefinite_matrix_is_positive_for_the_far_end {M : Matrix (Fin n) (Fin n) ℂ}
    (h : M.PosSemidef) : Pos M := by
  obtain ⟨hM, hv⟩ := posSemidef_iff_dotProduct_mulVec.mp h
  refine ⟨fun i j => ?_, fun v => ?_⟩
  · have := congrFun (congrFun hM j) i
    rw [conjTranspose_apply] at this
    exact this.symm
  · rw [the_far_ends_form_is_the_dot_product_form]
    exact (Complex.nonneg_iff.mp (hv v)).1

/-- **3.** The complex map of a sum of maps of Gaussian integers is the sum of their complex maps. -/
theorem the_complex_map_of_a_sum_is_the_sum {k : ℕ} (E : Fin k → Matrix (Fin n) (Fin n) GaussianInt) :
    (∑ i, E i).map GaussianInt.toComplex = ∑ i, (E i).map GaussianInt.toComplex :=
  map_sum (RingHom.mapMatrix GaussianInt.toComplex) E Finset.univ

/-- **4.** Every effect of the tallies' fragment is a positive contraction: effect soundness on tallies. -/
theorem a_tally_effect_is_a_positive_contraction (x : TalEf n) :
    PosContraction (x.1.map GaussianInt.toComplex) := by
  obtain ⟨h0, h1⟩ := effect_soundness_on_tallies x.1 x.2.1 x.2.2
  have hsub : (1 - x.1).map GaussianInt.toComplex = 1 - x.1.map GaussianInt.toComplex := by
    have := map_sub (RingHom.mapMatrix GaussianInt.toComplex) 1 x.1
    rw [map_one] at this
    exact this
  rw [hsub] at h1
  exact ⟨a_positive_semidefinite_matrix_is_positive_for_the_far_end h0,
    a_positive_semidefinite_matrix_is_positive_for_the_far_end h1⟩

/-- **5.** A nonzero number's size is above nought. -/
theorem the_size_of_a_nonzero_number_is_above_nought (x : Fin n → GaussianInt) (hx : x ≠ 0) : 0 < sizeZ x := by
  have h0 : 0 ≤ sizeZ x := by
    rw [sizeZ_eq]
    exact Finset.sum_nonneg fun k _ => GaussianInt.norm_nonneg _
  rcases lt_or_eq_of_le h0 with h | h
  · exact h
  · exact absurd ((sizeZ_eq_zero x).mp h.symm) hx

/-- **6.** A number's complex form of the unit is its size. -/
theorem a_numbers_complex_form_of_the_unit_is_its_size (x : Fin n → GaussianInt) :
    star (toC x) ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ toC x) = (sizeZ x : ℂ) := by
  apply Complex.ext
  · have h := readZ_cast x 1
    have h1 : (1 : Matrix (Fin n) (Fin n) GaussianInt).map GaussianInt.toComplex = 1 :=
      map_one (RingHom.mapMatrix GaussianInt.toComplex)
    rw [h1] at h
    rw [Complex.intCast_re]
    exact h.symm
  · rw [APFSib.K2Readout.the_form_of_a_self_adjoint_matrix_is_real 1 conjTranspose_one (toC x),
      Complex.intCast_im]

theorem tallyForm_apply (x : Fin n → GaussianInt) (A : Matrix (Fin n) (Fin n) ℂ) :
    tallyForm x A = (star (toC x) ⬝ᵥ (A *ᵥ toC x)) / (sizeZ x : ℂ) := rfl

theorem the_real_part_over_the_size (z : ℂ) (x : Fin n → GaussianInt) :
    (z / (sizeZ x : ℂ)).re = z.re / (sizeZ x : ℝ) := by
  rw [← Complex.ofReal_intCast, Complex.div_ofReal_re]

theorem a_nonzero_numbers_form_of_a_positive_matrix_is_at_least_nought (x : Fin n → GaussianInt) (hx : x ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : Pos A) : 0 ≤ (tallyForm x A).re := by
  rw [tallyForm_apply, the_real_part_over_the_size]
  apply div_nonneg
  · have := hA.2 (toC x)
    rw [the_far_ends_form_is_the_dot_product_form] at this
    exact this
  · exact_mod_cast (the_size_of_a_nonzero_number_is_above_nought x hx).le

theorem a_runs_complex_map_is_unitary (w : List (RMove n)) :
    ((ractZ w).map GaussianInt.toComplex)ᴴ * (ractZ w).map GaussianInt.toComplex = 1 := by
  rw [← conjTranspose_map _ toComplex_semiconj]
  have := map_mul (RingHom.mapMatrix GaussianInt.toComplex) (ractZ w)ᴴ (ractZ w)
  rw [ractZ_unitary, map_one] at this
  exact this.symm

/-- **7. The tallies' fragment has the far end's sound form,** items (i) to (iv), by trace duality. -/
theorem the_tallies_fragment_has_the_far_ends_sound_form : SoundTarget (tallyFragment n) := by
  refine for_any_fragment_effects_and_positive_unital_functionals_give_the_far_ends_sound_form
    (tallyFragment n) n (fun x => x.1.map GaussianInt.toComplex) (fun s => tallyForm s.1)
    a_tally_effect_is_a_positive_contraction (fun m => ?_) (fun s A => ?_) (fun s A hA => ?_)
    (fun s => ?_) (fun s x => ?_)
  · show ∑ o, (m.2.1 o).1.map GaussianInt.toComplex = 1
    rw [← the_complex_map_of_a_sum_is_the_sum, m.2.2]
    exact map_one (RingHom.mapMatrix GaussianInt.toComplex)
  · have hct : ct A = Aᴴ := by
      ext i j
      rfl
    rw [tallyForm_apply, tallyForm_apply, hct, star_div₀]
    congr 1
    · conv_rhs => rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, star_star]
    · simp
  · exact a_nonzero_numbers_form_of_a_positive_matrix_is_at_least_nought s.1 s.2 A hA
  · rw [tallyForm_apply, a_numbers_complex_form_of_the_unit_is_its_size]
    apply div_self
    exact_mod_cast (the_size_of_a_nonzero_number_is_above_nought s.1 s.2).ne'
  · show ((readQ s.1 x.1 : ℚ) : ℝ) = (tallyForm s.1 (x.1.map GaussianInt.toComplex)).re
    rw [tallyForm_apply, the_real_part_over_the_size, readQ, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_intCast, readZ_cast]
    rfl

/-- **8.** A run keeps a number's size, and reads a matrix at the run's number as the conjugated matrix at the
number. -/
theorem a_run_reads_a_matrix_as_its_conjugate (w : List (RMove n)) (x : Fin n → GaussianInt)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    tallyForm (ractZ w *ᵥ x) A =
      tallyForm x (((ractZ w).map GaussianInt.toComplex)ᴴ * A * (ractZ w).map GaussianInt.toComplex) := by
  set K := (ractZ w).map GaussianInt.toComplex with hK
  have hv : toC (ractZ w *ᵥ x) = K *ᵥ toC x := by
    funext i
    exact RingHom.map_mulVec GaussianInt.toComplex (ractZ w) x i
  have hu : Kᴴ * K = 1 := a_runs_complex_map_is_unitary w
  have hform : ∀ B : Matrix (Fin n) (Fin n) ℂ,
      star (K *ᵥ toC x) ⬝ᵥ (B *ᵥ (K *ᵥ toC x)) = star (toC x) ⬝ᵥ ((Kᴴ * B * K) *ᵥ toC x) := by
    intro B
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hsize : (sizeZ (ractZ w *ᵥ x) : ℂ) = (sizeZ x : ℂ) := by
    rw [← a_numbers_complex_form_of_the_unit_is_its_size, ← a_numbers_complex_form_of_the_unit_is_its_size,
      hv, hform, Matrix.mul_one, hu]
  rw [tallyForm_apply, tallyForm_apply, hsize, hv, hform]

/-- **9.** The matrix of a functional read through a conjugation is the conjugated matrix. -/
theorem the_matrix_of_a_functional_read_through_a_conjugation
    (φ ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (K : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ A, ψ A = φ (Kᴴ * A * K)) : dualOf ψ = K * dualOf φ * Kᴴ := by
  ext i j
  show ψ (Matrix.single j i 1) = (K * dualOf φ * Kᴴ) i j
  rw [h, a_functional_on_matrices_is_the_trace_against_its_matrix φ]
  have e : ∀ M : Matrix (Fin n) (Fin n) ℂ, tr M = Matrix.trace M := fun _ => rfl
  rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
    Matrix.trace_mul_single]
  simp

/-- **10. Items (i) to (iv) and (vi) on the tallies' fragment with its runs.** Each state's density is its
functional's matrix, and each run acts through the one Kraus operator of its complex map. -/
theorem the_tallies_fragment_with_its_runs_meets_items_i_to_iv_and_vi :
    ∃ R : SoundRep (tallyFragment n), ProcessRep R (tallyProcesses n) := by
  refine ⟨{ n := n, ρ := fun s => dualOf (tallyForm s.1), e := fun x => x.1.map GaussianInt.toComplex,
            effects_pos := a_tally_effect_is_a_positive_contraction,
            states_density := fun s => ⟨⟨fun i j => ?_, fun v => ?_⟩, ?_⟩,
            meas_sum := fun m => ?_, weight_trace := fun s x => ?_ }, fun w => ?_⟩
  · have hadj : ∀ A, tallyForm s.1 (ct A) = star (tallyForm s.1 A) := by
      intro A
      have hct : ct A = Aᴴ := by
        ext a b
        rfl
      rw [tallyForm_apply, tallyForm_apply, hct, star_div₀]
      congr 1
      · conv_rhs => rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, star_star]
      · simp
    show tallyForm s.1 (Matrix.single i j 1) = star (tallyForm s.1 (Matrix.single j i 1))
    rw [← hadj, the_conjugate_transpose_of_a_matrix_unit]
  · have hT := a_functional_on_matrices_is_the_trace_against_its_matrix (tallyForm s.1)
      (fun a b => v a * star (v b) : Matrix (Fin n) (Fin n) ℂ)
    have hq : (∑ i, ∑ j, star (v i) * dualOf (tallyForm s.1) i j * v j) =
        tallyForm s.1 (fun a b => v a * star (v b) : Matrix (Fin n) (Fin n) ℂ) := by
      refine ((hT.trans (the_trace_of_a_product_as_a_double_sum _ _)).trans ?_).symm
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      show dualOf (tallyForm s.1) i j * (v j * star (v i)) = star (v i) * dualOf (tallyForm s.1) i j * v j
      ring
    show 0 ≤ (∑ i, ∑ j, star (v i) * dualOf (tallyForm s.1) i j * v j).re
    rw [hq]
    exact a_nonzero_numbers_form_of_a_positive_matrix_is_at_least_nought s.1 s.2 _
      (the_matrix_of_a_vector_against_its_conjugate_is_positive v)
  · have h1 := a_functional_on_matrices_is_the_trace_against_its_matrix (tallyForm s.1) 1
    rw [Matrix.mul_one, tallyForm_apply, a_numbers_complex_form_of_the_unit_is_its_size, div_self] at h1
    · exact h1.symm
    · exact_mod_cast (the_size_of_a_nonzero_number_is_above_nought s.1 s.2).ne'
  · show ∑ o, (m.2.1 o).1.map GaussianInt.toComplex = 1
    rw [← the_complex_map_of_a_sum_is_the_sum, m.2.2]
    exact map_one (RingHom.mapMatrix GaussianInt.toComplex)
  · show ((readQ s.1 x.1 : ℚ) : ℝ) = (tr (dualOf (tallyForm s.1) * x.1.map GaussianInt.toComplex)).re
    rw [← a_functional_on_matrices_is_the_trace_against_its_matrix, tallyForm_apply,
      the_real_part_over_the_size, readQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, readZ_cast]
    rfl
  · have hct : ct ((ractZ w).map GaussianInt.toComplex) = ((ractZ w).map GaussianInt.toComplex)ᴴ := by
      ext a b
      rfl
    have hu : ((ractZ w).map GaussianInt.toComplex)ᴴ * (ractZ w).map GaussianInt.toComplex = 1 :=
      a_runs_complex_map_is_unitary w
    refine ⟨1, fun _ => (ractZ w).map GaussianInt.toComplex, ?_, fun s => ?_⟩
    · simp only [Fin.sum_univ_one]
      rw [hct]
      exact hu
    · simp only [Fin.sum_univ_one]
      rw [hct]
      exact the_matrix_of_a_functional_read_through_a_conjugation (tallyForm s.1)
        (tallyForm (ractZ w *ᵥ s.1)) _ (a_run_reads_a_matrix_as_its_conjugate w s.1)

/-- **11. Effect saturation fails.** For one ring or more, the matrix of one half is a positive contraction that
is no effect of the tallies' fragment. -/
theorem the_matrix_of_one_half_is_a_positive_contraction_and_no_tally_effect (hn : 0 < n) :
    PosContraction ((1 / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      ∀ x : TalEf n, x.1.map GaussianInt.toComplex ≠ (1 / 2 : ℂ) • 1 := by
  have hc : (0 : ℂ) ≤ 1 / 2 := by
    rw [Complex.nonneg_iff]
    norm_num
  have hP : Pos ((1 / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    a_positive_semidefinite_matrix_is_positive_for_the_far_end (PosSemidef.one.smul hc)
  refine ⟨⟨hP, ?_⟩, fun x hx => ?_⟩
  · have h : (1 : Matrix (Fin n) (Fin n) ℂ) - (1 / 2 : ℂ) • 1 = (1 / 2 : ℂ) • 1 := by
      rw [show (1 : Matrix (Fin n) (Fin n) ℂ) = (1 : ℂ) • 1 from (one_smul ℂ _).symm, smul_smul, mul_one,
        ← sub_smul]
      norm_num
    rw [h]
    exact hP
  · have h := congrFun (congrFun hx ⟨0, hn⟩) ⟨0, hn⟩
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    have hre := congrArg Complex.re h
    rw [← GaussianInt.intCast_re] at hre
    have h2 : ((2 * (x.1 ⟨0, hn⟩ ⟨0, hn⟩).re : ℤ) : ℝ) = 1 := by
      push_cast
      rw [hre]
      norm_num
    have h3 : 2 * (x.1 ⟨0, hn⟩ ⟨0, hn⟩).re = 1 := by exact_mod_cast h2
    omega

end APFSib.TheFarEndOnTallies
