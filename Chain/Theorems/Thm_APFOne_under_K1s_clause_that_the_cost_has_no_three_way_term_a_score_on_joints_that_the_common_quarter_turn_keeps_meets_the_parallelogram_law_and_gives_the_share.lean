/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 337, 2026-12-01; not gated, not reviewed)
name: APFOne_under_K1s_clause_that_the_cost_has_no_three_way_term_a_score_on_joints_that_the_common_quarter_turn_keeps_meets_the_parallelogram_law_and_gives_the_share
title: Under K1's clause that the cost has no three-way term, a score on joints that the common quarter turn keeps
 meets the parallelogram law, and gives the share
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 20:14 Pacific: "Sure under k1 - can we add it to the framework and
 call it good?", to this seat's question "do you hold that the cost has no three-way term, to go under K1?". The
 ruling record of 2026-11-27 05:27 (calls 26 to 28). K1's clause (APFPaper5.K1.NoThreeWayTerm). This seat's rows
 271 (APFOne.ParallelogramThm) and 274 (APFOne.CrossingThm). Sib's hinge (APFSib.Score) and her rows 267 and 268.
status: PROVED, from the files named.
statement: in words.
 1. (K1s_clause_is_that_the_cross_term_adds_in_each_place) No three-way term is the same as: the cross term of a
    score, q (a + b) - q a - q b, adds in its second place.
 2. (K1s_clause_with_a_thing_and_its_opposite_alike_is_the_parallelogram_law) K1's clause, with a thing and its
    opposite scoring alike, holds exactly when the parallelogram law does.
 3. (under_K1s_clause_a_score_on_joints_that_the_common_quarter_turn_keeps_is_the_hinges_form_with_a_symmetric_table)
    Under K1's clause on a joint's eight whole-number coordinates, a score the common quarter turn keeps is the
    hinge's form8 of a symmetric table.
 4. Rows 267 and 268 under K1's clause, with the quarter turn keeping the score in place of a symmetric table (two
    theorems, named under_K1s_clause_...).
note: K1's clause is a hypothesis in every statement here. It is said of a score on a joint's whole-number
 coordinates; that the cost on records is such a score is the carrying (pieces 1a, 1c and 1d of Sib's L1 table),
 and nothing here supplies it. That the common quarter turn keeps the score is asked as a hypothesis (row 3 of the
 L1 table, ruled in part). No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here
 says a score is a probability.
-/
import Definitions.Def_APFPaper5_K1_NoThreeWayTerm
import Theorems.Thm_APFOne_the_parallelogram_law_from_a_crossing_bound_with_doubling_or_from_no_three_way_term_with_a_thing_and_its_opposite_scoring_alike_so_on_a_joint_it_gives_the_share

set_option autoImplicit false

namespace APFOne.K1ClauseThm

open APFOne.ParallelogramThm APFOne.CrossingThm APFPaper5.K1

section General

variable {M : Type} [AddCommGroup M] (q : M → ℝ)

/-- **K1's clause is that the cross term adds in each place.** -/
theorem K1s_clause_is_that_the_cross_term_adds_in_each_place :
    NoThreeWayTerm q ↔ ∀ a b c : M,
      q (a + (b + c)) - q a - q (b + c) = (q (a + b) - q a - q b) + (q (a + c) - q a - q c) := by
  constructor
  · intro h a b c
    have e := h a b c
    rw [← add_assoc]
    linarith
  · intro h a b c
    have e := h a b c
    rw [← add_assoc] at e
    linarith

/-- **K1's clause, with a thing and its opposite alike, is the parallelogram law.** -/
theorem K1s_clause_with_a_thing_and_its_opposite_alike_is_the_parallelogram_law :
    (NoThreeWayTerm q ∧ ∀ a, q (-a) = q a) ↔ ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b := by
  constructor
  · rintro ⟨h3, hN⟩
    exact no_three_way_term_and_a_thing_and_its_opposite_scoring_alike_give_the_parallelogram_law q h3 hN
  · intro hP
    exact ⟨nothing_three_way q hP, q_neg q hP⟩

end General

section OnAJoint

open APFSib.Score

/-- **Under K1's clause, a score on joints that the common quarter turn keeps is the hinge's form with a symmetric
table.** -/
theorem under_K1s_clause_a_score_on_joints_that_the_common_quarter_turn_keeps_is_the_hinges_form_with_a_symmetric_table
    (s : APFPaper6.TwoWays.Joint2 → ℝ) (hK : ∀ J, s (APFPaper6.TwoWays.jquarter J) = s J)
    (h3 : NoThreeWayTerm (fun v : Fin 8 → ℤ => s (ofCoords8 v))) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ ∀ J, s J = form8 G J J :=
  on_a_joint_a_score_kept_by_the_common_quarter_turn_with_no_three_way_term_is_the_hinges_form_with_a_symmetric_table
    s hK h3

end OnAJoint

section Shares

open APFSib.Score APFSib.MTree APFSib.ResWorld APFSib.Fragment APFSib.JointBridge APFSib.JointFrag
  APFSib.ScoreShare

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}

/-- **Row 267 under K1's clause.** -/
theorem under_K1s_clause_a_score_on_joints_kept_by_the_quarter_turn_meeting_the_hinges_other_three_conditions_gives_the_worlds_weight
    (s : APFPaper6.TwoWays.Joint2 → ℝ) (hK : ∀ J, s (APFPaper6.TwoWays.jquarter J) = s J)
    (h3 : NoThreeWayTerm (fun v : Fin 8 → ℤ => s (ofCoords8 v))) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
      ∀ c : ℝ, KeptByTheCommonQuarterTurn8 G → CornersApart8 G → CornerUnits8 G c → c ≠ 0 →
        ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)),
          scoreShare G σ x = jointWeight σ x :=
  with_no_three_way_term_a_score_on_joints_kept_by_the_quarter_turn_meeting_the_hinges_other_three_conditions_gives_the_worlds_weight
    s hK h3

/-- **Row 268 under K1's clause.** -/
theorem under_K1s_clause_a_score_on_joints_kept_by_the_quarter_turn_that_agrees_with_K1_on_pairs_gives_the_worlds_weight
    (s : APFPaper6.TwoWays.Joint2 → ℝ) (hK : ∀ J, s (APFPaper6.TwoWays.jquarter J) = s J)
    (h3 : NoThreeWayTerm (fun v : Fin 8 → ℤ => s (ofCoords8 v))) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
      ∀ eps : ℝ, KeptByTheCommonQuarterTurn8 G → K1OnPairs8 G eps → eps ≠ 0 →
        ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)),
          scoreShare G σ x = jointWeight σ x :=
  with_no_three_way_term_a_score_on_joints_kept_by_the_quarter_turn_that_agrees_with_K1_on_pairs_gives_the_worlds_weight
    s hK h3

end Shares

end APFOne.K1ClauseThm
