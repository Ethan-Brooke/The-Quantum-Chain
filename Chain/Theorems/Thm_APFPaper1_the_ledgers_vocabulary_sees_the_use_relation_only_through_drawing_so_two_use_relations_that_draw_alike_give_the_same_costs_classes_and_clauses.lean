/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFPaper1_the_ledgers_vocabulary_sees_the_use_relation_only_through_drawing_so_two_use_relations_that_draw_alike_give_the_same_costs_classes_and_clauses
title: The ledger's vocabulary sees the use relation only through drawing: where two use relations let each protocol draw the same distinctions, they give the same family cost, feasibility, admissibility, support novelty, serving, needs, joint class, and the same drawing clauses of B06
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 21:09 Pacific time: "Let’s close the bigger gaps". A direction. No
 ruling. The vocabulary of Def_APFPaper1_FamilyCost, Def_APFB06_ExtensionalJoint,
 Def_APFPaper5_K1_SourceScoreAndOwnRecord, Def_APFPaper1_DrawingIsKeeping, Def_APFPaper1_OneRecordEach and
 Def_APFPaper1_DrawsExactly. B06's terms in FOUNDATION_INPUTS 2026-11-20.2: "Draws: a protocol draws a
 distinction when it maintains a set of records sufficient for the distinction and uses it".
status: Ordinary logic on source data. No declared input is used. Every occurrence of the use relation in
 these definitions is inside one pattern: some set of records the protocol maintains is sufficient for the
 distinction and is used by the protocol for it. These theorems make that a statement.
statement: in words.
 Suppose two use relations let each protocol draw exactly the same distinctions. Then:
 1. family cost, feasibility and admissibility are the same under both;
 2. support novelty is the same;
 3. serving a family, the records a family needs, and the joint class of a family are the same;
 4. drawing exactly a family, every part drawn alone, one record each, and every record drawn are the same.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFPaper1_DrawsExactly
import Definitions.Def_APFB06_ExtensionalJoint

set_option autoImplicit false

namespace APFPaper1.Source

open APFPaper5.K1

section draw
variable {D P R Record : Type*}
variable (wholeResource : P → R) (calibration : R → NNReal)
  (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop)
  (u u' : P → D → Set Record → Prop)
  (h : ∀ (p : P) (d : D),
    (∃ sigma : Set Record, sigma ⊆ maintained p ∧ sufficient p sigma d ∧ u p d sigma) ↔
      ∃ sigma : Set Record, sigma ⊆ maintained p ∧ sufficient p sigma d ∧ u' p d sigma)
include h

/-- 1a. Family cost is the same under two use relations that draw alike. -/
theorem familyCost_is_the_same_where_use_draws_alike (S : Finset D) :
    familyCost wholeResource calibration maintained sufficient u S =
      familyCost wholeResource calibration maintained sufficient u' S := by
  unfold familyCost
  simp only [h]

/-- 1b. Feasibility is the same. -/
theorem familyFeasible_is_the_same_where_use_draws_alike (S : Finset D) :
    familyFeasible maintained sufficient u S ↔ familyFeasible maintained sufficient u' S := by
  unfold familyFeasible
  simp only [h]

/-- 1c. Admissibility is the same. -/
theorem familyAdmissible_is_the_same_where_use_draws_alike (C : ℝ) (S : Finset D) :
    familyAdmissible wholeResource calibration maintained sufficient u C S ↔
      familyAdmissible wholeResource calibration maintained sufficient u' C S := by
  unfold familyAdmissible
  rw [familyFeasible_is_the_same_where_use_draws_alike maintained sufficient u u' h,
    familyCost_is_the_same_where_use_draws_alike wholeResource calibration maintained sufficient u u' h]

/-- 2. Support novelty is the same. -/
theorem supportNovel_is_the_same_where_use_draws_alike (S : Finset D) (d : D) :
    supportNovel wholeResource calibration maintained sufficient u S d ↔
      supportNovel wholeResource calibration maintained sufficient u' S d := by
  unfold supportNovel
  rw [familyCost_is_the_same_where_use_draws_alike wholeResource calibration maintained sufficient u u' h]
  simp only [h]

/-- 3a. Serving a family is the same, in either spelling. -/
theorem serving_is_the_same_where_use_draws_alike (p : P) (S : Finset D) :
    (SourceServes maintained sufficient u p S ↔ SourceServes maintained sufficient u' p S) ∧
      (APFB06.Serves maintained sufficient u p S ↔ APFB06.Serves maintained sufficient u' p S) := by
  unfold SourceServes APFB06.Serves
  simp only [h, and_self]

/-- 3b. The records a family needs are the same. -/
theorem sourceNeeds_is_the_same_where_use_draws_alike (S : Finset D) :
    sourceNeeds maintained sufficient u S = sourceNeeds maintained sufficient u' S := by
  unfold sourceNeeds
  simp only [(serving_is_the_same_where_use_draws_alike maintained sufficient u u' h _ S).1]

/-- 3c. The joint class of a family is the same. -/
theorem extensionalJoint_is_the_same_where_use_draws_alike (S : Finset D) :
    APFB06.extensionalJoint maintained sufficient u S =
      APFB06.extensionalJoint maintained sufficient u' S := by
  ext p
  exact (serving_is_the_same_where_use_draws_alike maintained sufficient u u' h p S).2

/-- 4a. Drawing exactly a family is the same. -/
theorem drawsExactly_is_the_same_where_use_draws_alike (tested : D → Prop) (p : P) (S : Finset D) :
    DrawsExactly maintained sufficient u tested p S ↔ DrawsExactly maintained sufficient u' tested p S := by
  unfold DrawsExactly
  rw [(serving_is_the_same_where_use_draws_alike maintained sufficient u u' h p S).1]
  simp only [h]

/-- 4b. Every part drawn alone is the same. -/
theorem everyPartDrawnAlone_is_the_same_where_use_draws_alike (tested : D → Prop) (S0 : Finset D) :
    EveryPartDrawnAlone maintained sufficient u tested S0 ↔
      EveryPartDrawnAlone maintained sufficient u' tested S0 := by
  unfold EveryPartDrawnAlone
  simp only [drawsExactly_is_the_same_where_use_draws_alike maintained sufficient u u' h]

/-- 4c. One record each is the same. -/
theorem oneRecordEach_is_the_same_where_use_draws_alike :
    OneRecordEach maintained sufficient u ↔ OneRecordEach maintained sufficient u' := by
  unfold OneRecordEach
  simp only [h]

/-- 4d. Every record drawn is the same. -/
theorem everyRecordIsDrawn_is_the_same_where_use_draws_alike (tested : D → Prop) :
    EveryRecordIsDrawn maintained sufficient u tested ↔
      EveryRecordIsDrawn maintained sufficient u' tested := by
  unfold EveryRecordIsDrawn
  simp only [(serving_is_the_same_where_use_draws_alike maintained sufficient u u' h _ _).1,
    sourceNeeds_is_the_same_where_use_draws_alike maintained sufficient u u' h]

end draw

end APFPaper1.Source
