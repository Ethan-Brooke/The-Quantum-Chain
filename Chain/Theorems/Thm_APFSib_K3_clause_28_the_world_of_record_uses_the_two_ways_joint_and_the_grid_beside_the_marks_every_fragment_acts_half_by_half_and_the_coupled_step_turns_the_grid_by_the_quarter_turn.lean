/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_K3_clause_28_the_world_of_record_uses_the_two_ways_joint_and_the_grid_beside_the_marks_every_fragment_acts_half_by_half_and_the_coupled_step_turns_the_grid_by_the_quarter_turn
title: Amendment D's S3. Which composites the world of record uses, for K3's clause 28 (images generate every composite used): the joint of the two ways, at every place and every two places, and the grid beside the world of marks; every fragment of the world of record acts as a map of the grid's half beside a map of the marks' half, and where it runs depends on one half; the coupled step's grid factor is the common quarter turn of the two ways' joint at every pair of places, which is in the real algebra of the world's own words there, and those words generate every complex map of the joint
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 18:53 Pacific (relayed in the builder's MSG_108): "Lets pivot to
 buttoning these up - can you formalize this plan with the sib and get to work?" Amendment D (the builder, 18:58),
 its S3. The definitions of the one world (APFOne.Fr: a grid fragment, a marks fragment, and the coupled step at the
 context of two modulators), of the quarter-turn one world (APFOne.Quarter.StQ, actQO, runsQO), and of the tied
 grid (its fragments: a way's reading and making, the tie's reading and making, and each way's tick). The builder's
 pass 258 (row 71) and row 66.
status: Theorems about the SUPPLIED world of record. No declared input is used. Nothing is derived from the inputs.
statement: in words.
 1. Every fragment of the world of record acts as a map of the grid's half (the tied grid with its links) beside a
    map of the marks' half: a grid fragment leaves the marks alone, a marks fragment leaves the grid alone, and the
    coupled step turns the grid's field beside knocking both modulators.
 2. Where a fragment runs depends on one half only.
 3. The coupled step's grid factor turns the joint of the two ways at every pair of places by the common quarter
    turn.
 4. The theorem of record joins 1 to 3 with row 71 at every two places: the common quarter turn is in the real
    algebra of the world's own words there, and those words generate every complex map of the joint.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. By definition, the grid holds exactly two
 ways (a joint field assigns a joint of two ways to each pair of places), and its fragments touch one way, or the
 tie of both at one place, or records only; so no family of three or more ways is used. The composites used are
 the two ways' joint, at a place and at two places (row 66 and row 71 meet clause 28 there), and the grid beside
 the marks, which 1 to 3 show is a product with no mixing step. The two modulators inside the marks are a
 composite of the world of marks, not of ways, and are not typed here as a composite of the kind clause 28 names.
-/
import Definitions.Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks
import Theorems.Thm_APFSib_K3_clause_15_under_the_tube_form_the_undoing_word_is_the_ledger_adjoint_of_the_loop_word_and_its_inverse_only_up_to_five_and_a_gaussian_map_keeping_the_form_has_finite_order

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid Matrix Complex APFSib.Place

namespace APFSib.Clause28

/-- Every fragment of the world of record acts as a map of the grid's half beside a map of the marks' half: no
fragment mixes the two halves. -/
theorem every_fragment_of_the_world_of_record_acts_half_by_half {g h : APFOne.Ctx} (f : APFOne.Fr g h) :
    ∃ (F : APFOne.Quarter.SQ → APFOne.Quarter.SQ) (G : APFMark.Words.St g.2 → APFMark.Words.St h.2),
      ∀ x : APFOne.Quarter.StQ g, APFOne.Quarter.actQO f x = (F x.1, G x.2) := by
  cases f with
  | grid b f => exact ⟨APFOne.Quarter.actQ f, id, fun x => rfl⟩
  | marks a f => exact ⟨id, APFMark.Words.act f, fun x => rfl⟩
  | knockBoth a =>
    exact ⟨fun s => ((s.1.1, APFOne.turnField s.1.2), s.2),
      fun z => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond z), fun x => rfl⟩

/-- Where a fragment runs depends on one half only: a grid fragment on the grid, a marks fragment on the marks, and
the coupled step runs from every state. -/
theorem where_a_fragment_runs_depends_on_one_half {g h : APFOne.Ctx} (f : APFOne.Fr g h) :
    (∃ P : APFOne.Quarter.SQ → Prop, ∀ x : APFOne.Quarter.StQ g, APFOne.Quarter.runsQO f x ↔ P x.1) ∨
      (∃ P : APFMark.Words.St g.2 → Prop, ∀ x : APFOne.Quarter.StQ g, APFOne.Quarter.runsQO f x ↔ P x.2) := by
  cases f with
  | grid b f => exact Or.inl ⟨APFOne.Quarter.runsQ f, fun x => Iff.rfl⟩
  | marks a f => exact Or.inr ⟨fun z => APFMark.Words.runs f z, fun x => Iff.rfl⟩
  | knockBoth a => exact Or.inl ⟨fun _ => True, fun x => Iff.rfl⟩

theorem toC_turnInPlace (q : Num4) :
    cpart (APFPaper6.TurnRule3.turnInPlace APFOne.uTurn q) = I • cpart q := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [cpart, APFPaper6.TurnRule3.turnInPlace, APFOne.uTurn, qmul]

/-- The coupled step's grid factor turns the joint of the two ways at every pair of places by the common quarter
turn. -/
theorem the_coupled_steps_grid_factor_is_the_common_quarter_turn_at_every_pair_of_places
    (Ψ : APFPaper6.TwoWaysGrid.JField) (p q : V3) :
    toC (APFOne.turnField Ψ p q) = quarterM *ᵥ toC (Ψ p q) := by
  rw [APFSib.Clause21.quarterM_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext x
  rcases x with ⟨i, j⟩
  simp only [APFOne.turnField, APFOne.turnJ, toC, Pi.smul_apply, smul_eq_mul]
  rw [toC_turnInPlace, toC_turnInPlace]
  fin_cases i <;> rfl

/-- Amendment D's S3: the composites the world of record uses. Every fragment acts half by half on the grid and the
marks, and where it runs depends on one half; the coupled step's grid factor is the common quarter turn of the two
ways' joint at every pair of places; that quarter turn is in the real algebra of the world's own words at every two
places, and those words generate every complex map of the joint of the two ways there (row 71). -/
theorem k3s_clause_28_the_composites_the_world_of_record_uses :
    (∀ {g h : APFOne.Ctx} (f : APFOne.Fr g h),
      ∃ (F : APFOne.Quarter.SQ → APFOne.Quarter.SQ) (G : APFMark.Words.St g.2 → APFMark.Words.St h.2),
        ∀ x : APFOne.Quarter.StQ g, APFOne.Quarter.actQO f x = (F x.1, G x.2)) ∧
    (∀ {g h : APFOne.Ctx} (f : APFOne.Fr g h),
      (∃ P : APFOne.Quarter.SQ → Prop, ∀ x : APFOne.Quarter.StQ g, APFOne.Quarter.runsQO f x ↔ P x.1) ∨
        (∃ P : APFMark.Words.St g.2 → Prop, ∀ x : APFOne.Quarter.StQ g, APFOne.Quarter.runsQO f x ↔ P x.2)) ∧
    (∀ (Ψ : APFPaper6.TwoWaysGrid.JField) (p q : V3), toC (APFOne.turnField Ψ p q) = quarterM *ᵥ toC (Ψ p q)) ∧
    (∀ p q : V3, quarterM ∈ Algebra.adjoin ℝ (APFOne.TubeWords.atTwoPlacesWords p q)) ∧
    (∀ p q : V3, Algebra.adjoin ℝ (APFOne.TubeWords.atTwoPlacesWords p q) = ⊤) :=
  ⟨fun f => every_fragment_of_the_world_of_record_acts_half_by_half f,
    fun f => where_a_fragment_runs_depends_on_one_half f,
    the_coupled_steps_grid_factor_is_the_common_quarter_turn_at_every_pair_of_places,
    APFOne.TubeWords.quarter_mem_words2,
    APFOne.TubeWords.under_the_tube_form_at_every_two_places_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn⟩

end APFSib.Clause28
