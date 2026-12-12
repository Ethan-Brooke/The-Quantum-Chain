/-
APF Foundation Ledger — theorem node (Sib, 2026-12-10; not gated, not reviewed)
name: APFSib_the_score_null_space_lies_in_the_contextual_null_space_exactly_when_the_scores_separate_the_classes
title: The score null space lies in the contextual null space exactly when the scores separate the classes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: builder 281 c and Auditor 061: the name the_two_null_spaces_are_equal_exactly_when_the_scores_separate_the_classes,
 in Sib's readout quotient file (one of her ten), and its header item (3) overstate it: the theorem proves one
 inclusion. This is the successor with a narrower name, proved by the original. Paper 5 Supplement v7.33, the lemma
 "Contextual null versus score null".
status: PROVED (standard axioms). For any real algebra, any family of scores and any relation.
statement: Every element every score reads as nought is a combination of differences of related elements exactly
 when any two elements with the same value under every score differ by such a combination. The other inclusion,
 contextual null inside score null, is the readout quotient file's item 2, under its own premise.
note: The original theorem stays as it is, in its file; only its name and item (3) overstated.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_closed_readout_quotient_a_score_null_space_kept_by_contexts_and_adjoints_is_an_adjoint_stable_two_sided_ideal_and_the_quotient_by_one_carries_the_adjoint_and_every_score

set_option autoImplicit false

namespace APFSib.ReadoutQuotient

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The score null space lies in the contextual null space exactly when the scores separate the classes. -/
theorem the_score_null_space_lies_in_the_contextual_null_space_exactly_when_the_scores_separate_the_classes
    (Sig : Set (A →ₗ[ℝ] ℝ)) (rel : A → A → Prop) :
    (∀ x : A, (∀ σ ∈ Sig, σ x = 0) →
        x ∈ Submodule.span ℝ {d : A | ∃ a b : A, rel a b ∧ d = a - b}) ↔
      (∀ x y : A, (∀ σ ∈ Sig, σ x = σ y) →
        x - y ∈ Submodule.span ℝ {d : A | ∃ a b : A, rel a b ∧ d = a - b}) :=
  the_two_null_spaces_are_equal_exactly_when_the_scores_separate_the_classes Sig rel

end APFSib.ReadoutQuotient
