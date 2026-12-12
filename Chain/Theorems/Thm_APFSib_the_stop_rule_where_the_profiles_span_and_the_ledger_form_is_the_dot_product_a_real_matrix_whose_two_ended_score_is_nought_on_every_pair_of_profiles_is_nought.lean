/-
APF Foundation Ledger — theorem node (Sib, 2026-12-02; master header 2026-12-10; not gated, not reviewed)
name: APFSib_the_stop_rule_where_the_profiles_span_and_the_ledger_form_is_the_dot_product_a_real_matrix_whose_two_ended_score_is_nought_on_every_pair_of_profiles_is_nought
title: The stop rule: where the profiles span and the ledger form is the dot product, a real matrix whose two-ended score is nought on every pair of profiles is nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-02 23:12 Pacific ("Proceed - let's get as far on k2 as we can on this
 pass"). Paper 5 Supplement v7.33, lines 943 to 951, "Tomographic stop rule".
status: PROVED (standard axioms). On real matrices with the dot product as the ledger form.
statement: (1) If the preparation profiles span and the test profiles span, a matrix whose two-ended score is
 nought on every preparation and test is nought (asked with no context around the process, which is less than
 the Supplement asks). (2) So two matrices with the same two-ended score on every preparation and test are
 the same matrix.
note: In the represented architecture this makes the readout kernel nought, so clause 8 and clause 7 (b) hold
 and clause 6's quotient is the algebra itself. That the represented architecture is the declared one of
 clause 4 is the author's reading. That the profiles span is a hypothesis.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace APFSib.StopRule

open Matrix

variable {n : ℕ}

/-- 1. Where the profiles span, a matrix whose two-ended score is nought on every preparation and every
test is nought. -/
theorem where_the_profiles_span_a_matrix_with_no_two_ended_score_is_nought
    (M : Matrix (Fin n) (Fin n) ℝ) (P E : Set (Fin n → ℝ))
    (hP : Submodule.span ℝ P = ⊤) (hE : Submodule.span ℝ E = ⊤)
    (h : ∀ x ∈ P, ∀ y ∈ E, (M *ᵥ x) ⬝ᵥ y = 0) : M = 0 := by
  have h1 : ∀ x ∈ P, ∀ y : Fin n → ℝ, (M *ᵥ x) ⬝ᵥ y = 0 := by
    intro x hx y
    have hy : y ∈ Submodule.span ℝ E := by rw [hE]; exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => exact dotProduct_zero _
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul r a _ ha => rw [dotProduct_smul, ha, smul_zero]
  have h2 : ∀ x y : Fin n → ℝ, (M *ᵥ x) ⬝ᵥ y = 0 := by
    intro x y
    have hx : x ∈ Submodule.span ℝ P := by rw [hP]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact h1 x hx y
    | zero => rw [Matrix.mulVec_zero]; exact zero_dotProduct _
    | add a b _ _ ha hb => rw [Matrix.mulVec_add, add_dotProduct, ha, hb, add_zero]
    | smul r a _ ha => rw [Matrix.mulVec_smul, smul_dotProduct, ha, smul_zero]
  ext i j
  have h3 := h2 (Pi.single j 1) (Pi.single i 1)
  simpa using h3

/-- 2. Where the profiles span, two matrices with the same two-ended score on every preparation and test
are the same matrix. -/
theorem where_the_profiles_span_the_two_ended_scores_tell_every_two_matrices_apart
    (M N : Matrix (Fin n) (Fin n) ℝ) (P E : Set (Fin n → ℝ))
    (hP : Submodule.span ℝ P = ⊤) (hE : Submodule.span ℝ E = ⊤)
    (h : ∀ x ∈ P, ∀ y ∈ E, (M *ᵥ x) ⬝ᵥ y = (N *ᵥ x) ⬝ᵥ y) : M = N := by
  refine sub_eq_zero.mp (where_the_profiles_span_a_matrix_with_no_two_ended_score_is_nought (M - N) P E hP hE ?_)
  intro x hx y hy
  rw [Matrix.sub_mulVec, sub_dotProduct, h x hx y hy, sub_self]

end APFSib.StopRule
