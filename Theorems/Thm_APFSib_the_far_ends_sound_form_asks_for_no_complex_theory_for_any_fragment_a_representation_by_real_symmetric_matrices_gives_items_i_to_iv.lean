/-
APF Foundation Ledger — theorem node (Sib, 2026-12-03; master header 2026-12-10; not gated, not reviewed)
name: APFSib_the_far_ends_sound_form_asks_for_no_complex_theory_for_any_fragment_a_representation_by_real_symmetric_matrices_gives_items_i_to_iv
title: For any fragment, a representation by real symmetric matrices gives the far end's sound form, items (i) to (iv)
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 2026-12-03, a check on what the far end's sound form asks. Paper 5 Supplement v7.33, the far
 end's sound form, items (i) to (iv).
status: PROVED (standard axioms). Supplied hypotheses, for any fragment; nothing here is a world.
statement: A real symmetric matrix whose form is at least nought on every real vector is positive in the far
 end's sense when read as a complex matrix. So if a fragment's effects are real symmetric matrices with form
 between nought and the squared length, its states real symmetric matrices of form at least nought and
 trace one, each measurement's effects sum to one, and the weight is the trace of the product, the fragment
 meets the far end's sound form. No quarter-turn is asked.
note: A check: the sound form alone does not ask for complex structure.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFSib.RealMeetsSound

open APFTarget

/-- A real symmetric matrix whose form is at least nought on every real vector, read as a complex matrix,
is positive in the far end's sense. -/
theorem a_real_symmetric_matrix_of_form_at_least_nought_read_as_complex_is_positive
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ i j, M j i = M i j)
    (hpos : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * M i j * v j) :
    Pos (Matrix.of fun i j => ((M i j : ℝ) : ℂ)) := by
  refine ⟨fun i j => ?_, fun v => ?_⟩
  · show ((M j i : ℝ) : ℂ) = star ((M i j : ℝ) : ℂ)
    rw [hsym i j]
    exact (Complex.conj_ofReal _).symm
  · show 0 ≤ (∑ i, ∑ j, star (v i) * ((M i j : ℝ) : ℂ) * v j).re
    have h : (∑ i, ∑ j, star (v i) * ((M i j : ℝ) : ℂ) * v j).re
        = (∑ i, ∑ j, (v i).re * M i j * (v j).re) + (∑ i, ∑ j, (v i).im * M i j * (v j).im) := by
      rw [Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs : star (v i) = (starRingEnd ℂ) (v i) := rfl
      rw [hs]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [h]
    exact add_nonneg (hpos _) (hpos _)

/-- For any fragment, a representation by real symmetric matrices gives the far end's sound form. -/
theorem for_any_fragment_a_representation_by_real_symmetric_matrices_gives_the_far_ends_sound_form
    (F : Fragment) (n : ℕ) (e : F.Ef → Matrix (Fin n) (Fin n) ℝ) (ρ : F.St → Matrix (Fin n) (Fin n) ℝ)
    (hesym : ∀ x i j, e x j i = e x i j)
    (hepos : ∀ x (v : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, v i * e x i j * v j)
    (hele : ∀ x (v : Fin n → ℝ), ∑ i, ∑ j, v i * e x i j * v j ≤ ∑ i, v i * v i)
    (hρsym : ∀ s i j, ρ s j i = ρ s i j)
    (hρpos : ∀ s (v : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, v i * ρ s i j * v j)
    (hρtr : ∀ s, ∑ i, ρ s i i = 1)
    (hmeas : ∀ m i j, (@Finset.univ (F.Out m) (F.outFin m)).sum (fun o => e (F.effectOf m o) i j)
      = if i = j then 1 else 0)
    (hweight : ∀ s x, F.weight s x = ∑ i, ∑ j, ρ s i j * e x j i) : SoundTarget F := by
  refine ⟨{ n := n, ρ := fun s => Matrix.of fun i j => ((ρ s i j : ℝ) : ℂ),
            e := fun x => Matrix.of fun i j => ((e x i j : ℝ) : ℂ),
            effects_pos := fun x => ⟨?_, ?_⟩, states_density := fun s => ⟨?_, ?_⟩,
            meas_sum := fun m => ?_, weight_trace := fun s x => ?_ }⟩
  · exact a_real_symmetric_matrix_of_form_at_least_nought_read_as_complex_is_positive (e x) (hesym x) (hepos x)
  · refine (congrArg Pos ?_).mpr (a_real_symmetric_matrix_of_form_at_least_nought_read_as_complex_is_positive
      (Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - e x i j) (fun i j => ?_) (fun v => ?_))
    · refine Matrix.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij
        simp [Matrix.sub_apply, Matrix.of_apply]
      · simp [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hij, hij]
    · show (if j = i then (1 : ℝ) else 0) - e x j i = (if i = j then (1 : ℝ) else 0) - e x i j
      rw [hesym x i j]
      by_cases hij : i = j
      · subst hij; rfl
      · rw [if_neg hij, if_neg (fun h => hij h.symm)]
    · show 0 ≤ ∑ i, ∑ j, v i * ((if i = j then (1 : ℝ) else 0) - e x i j) * v j
      have h : (∑ i, ∑ j, v i * ((if i = j then (1 : ℝ) else 0) - e x i j) * v j)
          = (∑ i, v i * v i) - ∑ i, ∑ j, v i * e x i j * v j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (∑ j, v i * ((if i = j then (1 : ℝ) else 0) - e x i j) * v j)
            = (∑ j, (if i = j then v i * v j else 0)) - ∑ j, v i * e x i j * v j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · rw [if_pos hij, if_pos hij]; ring
          · rw [if_neg hij, if_neg hij]; ring
        rw [h1, Finset.sum_ite_eq Finset.univ i (fun j => v i * v j), if_pos (Finset.mem_univ i)]
      rw [h]
      linarith [hele x v]
  · exact a_real_symmetric_matrix_of_form_at_least_nought_read_as_complex_is_positive (ρ s) (hρsym s) (hρpos s)
  · show (∑ i, ((ρ s i i : ℝ) : ℂ)) = 1
    rw [← Complex.ofReal_sum, hρtr s, Complex.ofReal_one]
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.sum_apply]
    show (@Finset.univ (F.Out m) (F.outFin m)).sum (fun o => ((e (F.effectOf m o) i j : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_sum, hmeas m i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, hij]
  · rw [hweight s x]
    unfold tr
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring

end APFSib.RealMeetsSound
