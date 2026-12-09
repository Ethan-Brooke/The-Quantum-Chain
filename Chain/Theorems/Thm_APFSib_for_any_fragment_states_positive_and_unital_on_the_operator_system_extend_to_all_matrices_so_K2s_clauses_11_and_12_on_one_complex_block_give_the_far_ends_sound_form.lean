/-
APFSib.StateExtension. Draft, not gated, not reviewed. Sib, session EthanBrooke-01WrrBvt, 2026-12-02.

On whose word: the author, 23:12 Pacific, "Proceed - let's get as far on k2 as we can on this pass".

Source: Paper 5 Supplement v7.33, lines 2669 to 2699, "Physical-state density extension": on the operator
system spanned by the physical effects and the unit, "Every positive unital physical state" there "extends
to a positive unital functional on" the algebra, "and therefore has at least one density operator". The
premise, K2's clause 12, is that every physical state is such a functional on the operator system.

What is here.
A. (The extension, in general.) In ANY real vector space with a cone of positive elements: a functional on
   a subspace, at least nought on the subspace's positive elements, extends to the whole space and stays
   at least nought on the cone, provided the subspace holds an element u of which some real multiple,
   added to anything, is positive. This is M. Riesz's extension theorem, taken from Mathlib.
B. (The unit is such an element.) For complex square matrices: add to any matrix the unit times the sum of
   the sizes of its entries, and the form v* M v of the result has real part at least nought for every v.
C. For a matrix that is minus its own conjugate transpose, the real part of the form is nought.
D. THE STEP. Take any fragment. Suppose its effects are given complex matrices of rank n that are positive
   contractions, and the effects of each measurement sum to one (clause 11, with the measurement clause).
   Suppose there is a real subspace of hermitian matrices that holds the unit and every effect (the
   operator system), and each state has a real linear functional on it that is at least nought on its
   positive members, takes the unit to one, and gives the fragment's weight on each effect (clause 12).
   Then the fragment has the far end's sound form: items (i) to (iv).

What D adds to the last step of 22:40. That theorem asked for a complex linear functional on ALL the
matrices that respects the conjugate transpose. Both are now proved from clause 12 as the Supplement states
it, on the operator system alone.

What is not here. One complex block of rank n, not a sum of blocks. The representation of the effects as
complex matrices is taken as given: K3 is what the Supplement uses to get complex blocks, and none of it
is here. That the readings are the physical ones (clause 10). Items (v) and (vi).

No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a weight is a
probability.
-/
import Theorems.Thm_APFSib_for_any_fragment_a_matrix_representation_of_its_effects_with_a_positive_unital_functional_for_each_state_gives_the_far_ends_sound_form_by_trace_duality
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace APFSib.StateExtension

open APFTarget

/-- A. A positive functional on a subspace that holds an order unit extends to a positive functional. -/
theorem a_positive_functional_on_a_subspace_holding_an_order_unit_extends_to_a_positive_functional
    {E : Type*} [AddCommGroup E] [Module ℝ E] (s : PointedCone ℝ E) (S : Submodule ℝ E)
    (u : E) (hu : u ∈ S) (hunit : ∀ y : E, ∃ c : ℝ, c • u + y ∈ s)
    (f : S →ₗ[ℝ] ℝ) (hf : ∀ x : S, (x : E) ∈ s → 0 ≤ f x) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ x : S, g x = f x) ∧ ∀ x ∈ s, 0 ≤ g x := by
  refine riesz_extension s ⟨S, f⟩ hf ?_
  intro y
  obtain ⟨c, hc⟩ := hunit y
  exact ⟨⟨c • u, S.smul_mem c hu⟩, hc⟩

variable {n : ℕ}

/-- The form of a sum is the sum of the forms. -/
theorem the_form_of_a_sum (v : Fin n → ℂ) (M N : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, ∑ j, star (v i) * (M + N) i j * v j) =
      (∑ i, ∑ j, star (v i) * M i j * v j) + ∑ i, ∑ j, star (v i) * N i j * v j := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.add_apply]
  ring

/-- The form of a real multiple is the multiple of the form. -/
theorem the_form_of_a_real_multiple (v : Fin n → ℂ) (r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, ∑ j, star (v i) * (r • M) i j * v j) = (r : ℂ) * ∑ i, ∑ j, star (v i) * M i j * v j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, Complex.real_smul]
  ring

/-- The form of the unit is the sum of the squared sizes of the vector's entries. -/
theorem the_form_of_the_unit (v : Fin n → ℂ) :
    (∑ i, ∑ j, star (v i) * (1 : Matrix (Fin n) (Fin n) ℂ) i j * v j) =
      ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, mul_one, Complex.star_def, mul_comm, Complex.mul_conj]
  · intro j _ hji
    rw [Matrix.one_apply_ne (Ne.symm hji), mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The real part of the form is bounded below by the sizes of the entries. -/
theorem the_form_is_bounded_below_by_the_sizes_of_the_entries (v : Fin n → ℂ)
    (y : Matrix (Fin n) (Fin n) ℂ) :
    -((∑ i, ∑ j, ‖y i j‖) * ∑ k, Complex.normSq (v k)) ≤
      (∑ i, ∑ j, star (v i) * y i j * v j).re := by
  have hW : ∀ k, ‖v k‖ ^ 2 ≤ ∑ k, Complex.normSq (v k) := by
    intro k
    rw [← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (f := fun k => Complex.normSq (v k))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ k)
  have hterm : ∀ i j, ‖star (v i) * y i j * v j‖ ≤ ‖y i j‖ * ∑ k, Complex.normSq (v k) := by
    intro i j
    rw [norm_mul, norm_mul, norm_star]
    have h1 := hW i
    have h2 := hW j
    have h3 : ‖v i‖ * ‖v j‖ ≤ ∑ k, Complex.normSq (v k) := by
      nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
    calc ‖v i‖ * ‖y i j‖ * ‖v j‖ = ‖y i j‖ * (‖v i‖ * ‖v j‖) := by ring
      _ ≤ ‖y i j‖ * ∑ k, Complex.normSq (v k) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  have hnorm : ‖∑ i, ∑ j, star (v i) * y i j * v j‖ ≤
      (∑ i, ∑ j, ‖y i j‖) * ∑ k, Complex.normSq (v k) := by
    calc ‖∑ i, ∑ j, star (v i) * y i j * v j‖
        ≤ ∑ i, ‖∑ j, star (v i) * y i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖star (v i) * y i j * v j‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖y i j‖ * ∑ k, Complex.normSq (v k) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (∑ i, ∑ j, ‖y i j‖) * ∑ k, Complex.normSq (v k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
  have habs := Complex.abs_re_le_norm (∑ i, ∑ j, star (v i) * y i j * v j)
  linarith [(abs_le.mp habs).1]

/-- B. The unit times the sum of the sizes of a matrix's entries, added to the matrix, has a form whose
real part is at least nought. -/
theorem the_unit_times_the_sizes_of_the_entries_added_to_a_matrix_has_a_form_at_least_nought
    (y : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, star (v i) *
      ((∑ i, ∑ j, ‖y i j‖) • (1 : Matrix (Fin n) (Fin n) ℂ) + y) i j * v j).re := by
  rw [the_form_of_a_sum, the_form_of_a_real_multiple, the_form_of_the_unit, Complex.add_re,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  linarith [the_form_is_bounded_below_by_the_sizes_of_the_entries v y]

/-- C. For a matrix that is minus its own conjugate transpose, the real part of the form is nought. -/
theorem the_form_of_a_matrix_that_is_minus_its_conjugate_transpose_has_real_part_nought
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : ∀ i j, K j i = - star (K i j)) (v : Fin n → ℂ) :
    (∑ i, ∑ j, star (v i) * K i j * v j).re = 0 := by
  have h : star (∑ i, ∑ j, star (v i) * K i j * v j) = - ∑ i, ∑ j, star (v i) * K i j * v j := by
    rw [star_sum, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul', star_mul', star_star, hK i j, star_neg, star_star]
    ring
  have h2 := congrArg Complex.re h
  have h3 : (star (∑ i, ∑ j, star (v i) * K i j * v j)).re = (∑ i, ∑ j, star (v i) * K i j * v j).re :=
    Complex.conj_re _
  rw [h3, Complex.neg_re] at h2
  linarith

/-- D. THE STEP: K2's clauses 11 and 12, on one complex block, give the far end's sound form. -/
theorem for_any_fragment_states_positive_and_unital_on_the_operator_system_give_the_far_ends_sound_form
    (F : Fragment) (n : ℕ) (e : F.Ef → Matrix (Fin n) (Fin n) ℂ)
    (S : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (st : F.St → (S →ₗ[ℝ] ℝ))
    (heff : ∀ x, PosContraction (e x))
    (hmeas : ∀ m, (@Finset.univ (F.Out m) (F.outFin m)).sum (fun o => e (F.effectOf m o)) = 1)
    (hSherm : ∀ M ∈ S, Herm M)
    (hS1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ S)
    (heS : ∀ x, e x ∈ S)
    (hpos : ∀ t (M : S), Pos (M : Matrix (Fin n) (Fin n) ℂ) → 0 ≤ st t M)
    (hunit : ∀ t, st t ⟨1, hS1⟩ = 1)
    (hweight : ∀ t x, F.weight t x = st t ⟨e x, heS x⟩) :
    SoundTarget F := by
  let s : PointedCone ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {M | ∀ v : Fin n → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * M i j * v j).re}
      add_mem' := fun {a b} ha hb v => by
        rw [the_form_of_a_sum, Complex.add_re]
        exact add_nonneg (ha v) (hb v)
      zero_mem' := fun v => by simp
      smul_mem' := fun c M hM v => by
        have h : c • M = (c : ℝ) • M := rfl
        rw [h, the_form_of_a_real_multiple, Complex.re_ofReal_mul]
        exact mul_nonneg c.2 (hM v) }
  have hext : ∀ t : F.St, ∃ g : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ,
      (∀ x : S, g x = st t x) ∧ ∀ x ∈ s, 0 ≤ g x := by
    intro t
    refine a_positive_functional_on_a_subspace_holding_an_order_unit_extends_to_a_positive_functional
      s S 1 hS1 ?_ (st t) ?_
    · intro y
      exact ⟨∑ i, ∑ j, ‖y i j‖, fun v =>
        the_unit_times_the_sizes_of_the_entries_added_to_a_matrix_has_a_form_at_least_nought y v⟩
    · intro x hx
      exact hpos t x ⟨hSherm x x.2, hx⟩
  choose g hg1 hg2 using hext
  have hanti : ∀ t (K : Matrix (Fin n) (Fin n) ℂ), (∀ i j, K j i = - star (K i j)) → g t K = 0 := by
    intro t K hK
    have h1 : 0 ≤ g t K := hg2 t K fun v =>
      (the_form_of_a_matrix_that_is_minus_its_conjugate_transpose_has_real_part_nought K hK v).ge
    have hK' : ∀ i j, (-K) j i = - star ((-K) i j) := by
      intro i j
      show -K j i = - star (-K i j)
      rw [hK i j, star_neg]
    have h2 : 0 ≤ g t (-K) := hg2 t (-K) fun v =>
      (the_form_of_a_matrix_that_is_minus_its_conjugate_transpose_has_real_part_nought (-K) hK' v).ge
    rw [map_neg] at h2
    linarith
  have hval : ∀ t (M : Matrix (Fin n) (Fin n) ℂ),
      Module.Dual.extendRCLike (𝕜 := ℂ) (g t) M =
        ((g t M : ℝ) : ℂ) - Complex.I * ((g t (Complex.I • M) : ℝ) : ℂ) := fun t M => rfl
  have hre : ∀ t (M : Matrix (Fin n) (Fin n) ℂ),
      (Module.Dual.extendRCLike (𝕜 := ℂ) (g t) M).re = g t M := by
    intro t M
    rw [hval]
    simp
  refine APFSib.TraceDualityThm.for_any_fragment_effects_and_positive_unital_functionals_give_the_far_ends_sound_form
    F n e (fun t => Module.Dual.extendRCLike (𝕜 := ℂ) (g t)) heff hmeas ?_ ?_ ?_ ?_
  · intro t M
    have h1 : g t (ct M) = g t M := by
      have h := hanti t (ct M - M) (fun i j => by
        show star (M i j) - M j i = - star (star (M j i) - M i j)
        rw [star_sub, star_star]
        ring)
      rw [map_sub] at h
      linarith
    have h2 : g t (Complex.I • ct M) = - g t (Complex.I • M) := by
      have h := hanti t (Complex.I • ct M + Complex.I • M) (fun i j => by
        show Complex.I * star (M i j) + Complex.I * M j i =
          - star (Complex.I * star (M j i) + Complex.I * M i j)
        rw [star_add, star_mul', star_mul', star_star, Complex.star_def, Complex.conj_I]
        ring)
      rw [map_add] at h
      linarith
    show Module.Dual.extendRCLike (𝕜 := ℂ) (g t) (ct M) = star (Module.Dual.extendRCLike (𝕜 := ℂ) (g t) M)
    rw [hval, hval, h1, h2, star_sub, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal]
    push_cast
    ring
  · intro t M hM
    show 0 ≤ (Module.Dual.extendRCLike (𝕜 := ℂ) (g t) M).re
    rw [hre]
    exact hg2 t M hM.2
  · intro t
    have h1 : g t 1 = 1 := by
      have h := hg1 t ⟨1, hS1⟩
      rw [hunit t] at h
      exact h
    have h2 : g t (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
      refine hanti t _ (fun i j => ?_)
      show Complex.I * (1 : Matrix (Fin n) (Fin n) ℂ) j i =
        - star (Complex.I * (1 : Matrix (Fin n) (Fin n) ℂ) i j)
      rw [star_mul', Complex.star_def, Complex.conj_I]
      by_cases h : i = j
      · subst h
        simp
      · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
    show Module.Dual.extendRCLike (𝕜 := ℂ) (g t) 1 = 1
    rw [hval, h1, h2]
    simp
  · intro t x
    show F.weight t x = (Module.Dual.extendRCLike (𝕜 := ℂ) (g t) (e x)).re
    rw [hre, hweight t x]
    exact (hg1 t ⟨e x, heS x⟩).symm

end APFSib.StateExtension
