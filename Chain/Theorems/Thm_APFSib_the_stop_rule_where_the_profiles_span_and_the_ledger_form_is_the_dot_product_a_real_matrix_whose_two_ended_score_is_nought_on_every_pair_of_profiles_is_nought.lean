/-
APFSib.StopRule. Draft, not gated, not reviewed. Sib, session EthanBrooke-01WrrBvt, 2026-12-02.

On whose word: the author, 23:12 Pacific, "Proceed - let's get as far on k2 as we can on this pass".

Source: Paper 5 Supplement v7.33, lines 943 to 951, "Tomographic stop rule": if the closed-context
algebra is an algebra of operators on the profile space, "the ledger form is nondegenerate, and the
admissible preparation and terminal-test profiles span" the space, "then a process whose two-ended score
vanishes in every context is the zero operator."

What is here, on real matrices with the dot product as the ledger form.
1. If the preparation profiles span and the test profiles span, a matrix whose two-ended score is nought
   on every preparation and every test is nought. The Supplement asks the score to vanish in every
   context; here it is asked with no context around the process, which is less, so the theorem says more.
2. So two matrices with the same two-ended score on every preparation and test are the same matrix.

What this gives K2 in the represented architecture, where the closed-context algebra is an algebra of
matrices: the readout kernel is nought. Clause 8 (the scores separate) and clause 7 (b) (a record-null
direction is quotient-null) then hold by this theorem, and the quotient of clause 6 is the algebra itself.

What is not here. That the represented architecture is the declared one of clause 4: that is the author's
reading. That the profiles span: here it is a hypothesis. A basis in which the ledger form is the dot
product is taken as given.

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
