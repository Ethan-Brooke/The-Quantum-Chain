/-
name: APFBuilder_K1AsPaper5AsksItOfAScoreOnCompletedClassesTheTwoSpacesBuiltFromTheScoreAloneAndTheirClasses
title: K1 as Paper 5 asks it, of a score on completed classes: the two spaces built from the score alone, and their classes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 22 December 2026 (MSG builder 612), on the author's word of 08:01 Pacific:
 "No, I want k1 discharged, let's finish this"; research, carried under record 196.
status: definitions only.
statement: in words.
 1. prepReads, testReads: formal real combinations of completed preparations, or of tests, read by all of the other kind. VP, VE: those
    combinations over the ones read as nought. prepClass, testClass: the class of one completed preparation or test.
 2. K1Holds: there is one bilinear pairing on those spaces that gives the score back; it is nondegenerate; one linear map carries each
    preparation to the test in the opposite role; the diagonal is nonnegative and faithful; the ledger form is the pairing itself.
 3. asMap: a bilinear pairing as a map of maps.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_on_the_rebuilt_occupants_own_whole_drawing_B06s_drawing_K1s_typed_form_its_table_and_its_additivity_hold_together_at_k_one_and_a_bill_of_two_n_epsilon
import Theorems.Thm_APFAuditor_two_rings_read_only_against_each_other_have_no_signed_joint_that_each_rings_own_knock_turns_a_quarter_and_two_rings_read_against_a_third_have_one
import Theorems.Thm_APFSib_from_a_table_that_meets_K1s_typed_hypotheses_the_score_adds_over_families_drawn_side_by_side_and_the_space_and_its_pairing_are_built_from_the_table_alone

set_option autoImplicit false

namespace APFBuilder.K1Closed

open APFPaper5.K1 APFSib.K1Finish APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K1FromTheTable APFBuilder.K1OnHeldRings

open APFSib.MobiusOccupant.ContextHoldReach APFAuditor.Home275 APFAuditor.Table277

section Typed

variable {Q : Type*}

/-- Formal real combinations of completed preparations, read by every completed test. -/
noncomputable def prepReads (s : Q → Q → ℝ) : (Q →₀ ℝ) →ₗ[ℝ] (Q → ℝ) := Finsupp.linearCombination ℝ fun p e => s e p

/-- Formal real combinations of completed tests, read by every completed preparation. -/
noncomputable def testReads (s : Q → Q → ℝ) : (Q →₀ ℝ) →ₗ[ℝ] (Q → ℝ) := Finsupp.linearCombination ℝ fun e p => s e p

/-- The space of preparations: the combinations over the ones that every test reads as nought. -/
abbrev VP (s : Q → Q → ℝ) := (Q →₀ ℝ) ⧸ LinearMap.ker (prepReads s)

/-- The space of tests: the combinations over the ones that every preparation reads as nought. -/
abbrev VE (s : Q → Q → ℝ) := (Q →₀ ℝ) ⧸ LinearMap.ker (testReads s)

noncomputable def prepClass (s : Q → Q → ℝ) (p : Q) : VP s := Submodule.Quotient.mk (Finsupp.single p 1)

noncomputable def testClass (s : Q → Q → ℝ) (e : Q) : VE s := Submodule.Quotient.mk (Finsupp.single e 1)

/-- **K1, as Paper 5 asks it** (Supplement v7.33, section 44 and the theorem of the ordered score), of a score `s` of
completed tests with completed preparations, the two roles of one completed boundary. On the spaces built from the
score alone there is one bilinear pairing that gives it back, and it is nondegenerate. One linear map of the spaces
carries each completed preparation to the completed test in the opposite role. The diagonal so read is nonnegative and
faithful. So the ledger form is the pairing itself, and no part of it alternates. -/
def K1Holds (s : Q → Q → ℝ) : Prop :=
  ∃ (F : VE s → VP s → ℝ) (θ : VP s ≃ₗ[ℝ] VE s),
    Linearizes s (prepClass s) (testClass s) F ∧ IsBilinear F ∧ IsNondegenerate F ∧
    (∀ F' : VE s → VP s → ℝ, IsBilinear F' → Linearizes s (prepClass s) (testClass s) F' → F' = F) ∧
    (∀ p, θ (prepClass s p) = testClass s p) ∧
    (∀ θ' : VP s ≃ₗ[ℝ] VE s, (∀ p, θ' (prepClass s p) = testClass s p) → θ' = θ) ∧
    FaithfulNonnegDiagonal F θ ∧
    (∀ x y, ledgerForm F θ x y = F (θ x) y) ∧ ∀ x y, orientationForm F θ x y = 0

/-- A bilinear pairing, as a map of maps. -/
noncomputable def asMap {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (F : W → V → ℝ)
    (b : IsBilinear F) : W →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ F b.1 b.2.1 b.2.2.1 b.2.2.2

end Typed

end APFBuilder.K1Closed
