/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 340, 2026-12-02; not gated, not reviewed)
name: APFOne_a_symmetric_tables_score_that_the_common_quarter_turn_keeps_has_its_table_kept_by_the_turn_so_under_K1s_clause_the_turn_is_asked_of_the_score_alone
title: A symmetric table's score that the common quarter turn keeps has its table kept by the turn, so under K1's
 clause the turn is asked of the score alone
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's links page, version 5 (2026-12-02 12:31 Pacific), section 7, item 5: "A score that
 the quarter turn keeps has a table that the turn keeps. By hand so far. It is on the builder's open list." This
 seat's row 276 (APFOne.K1ClauseThm), whose last two theorems ask KeptByTheCommonQuarterTurn8 of the table beside
 the score's being kept. Sib's hinge (APFSib.Score: form8, Symm8, KeptByTheCommonQuarterTurn8, CornersApart8,
 CornerUnits8, K1OnPairs8). The joint's sum (APFPaper6.TwoWays.jadd) and common quarter turn (jquarter).
status: PROVED, from the files named. Nothing is ruled or assumed.
statement: in words. A joint here is two ways' numbers at a place, with whole parts.
 1. (the_coordinates_of_a_sum_of_two_joints_are_the_sums_of_their_coordinates)
 2. (the_hinges_form_of_a_sum_of_two_joints_with_itself) The form of a sum with itself is the sum of the four forms
    of its parts.
 3. (a_symmetric_tables_form_is_symmetric)
 4. (the_common_quarter_turn_of_a_sum_is_the_sum_of_the_turns)
 5. (a_symmetric_table_whose_score_the_common_quarter_turn_keeps_is_kept_by_it) If the score of a symmetric table,
    each joint with itself, is kept by the common quarter turn, so is its form on every two joints.
 6. (a_score_that_the_common_quarter_turn_keeps_and_that_is_a_symmetric_tables_has_its_table_kept_by_the_turn)
 7. (under_K1s_clause_a_score_on_joints_kept_by_the_quarter_turn_meeting_corners_apart_and_corner_units_gives_the_worlds_weight)
    Row 276's third theorem with KeptByTheCommonQuarterTurn8 dropped: it follows.
 8. (under_K1s_clause_a_score_on_joints_kept_by_the_quarter_turn_that_agrees_with_K1_on_pairs_gives_the_worlds_weight_with_nothing_asked_of_the_turn_on_the_table)
    Row 276's fourth theorem with the same hypothesis dropped.
note: What it shows. The quarter turn's condition on a table comes from the same condition on its score, by
 polarization on whole joints. So on the route by K1's clause the turn is asked once, of the score. What it does
 not show. That the score is a symmetric table's, or that the turn keeps it: both stay hypotheses, the second
 ruled in part (row 3 of Sib's L1 table). Nothing here says a score or a share is a probability. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_under_K1s_clause_that_the_cost_has_no_three_way_term_a_score_on_joints_that_the_common_quarter_turn_keeps_meets_the_parallelogram_law_and_gives_the_share

set_option autoImplicit false

namespace APFOne.TurnTableThm

open APFSib.Score APFPaper5.K1 APFPaper6.TwoWays

section Table

/-- **The coordinates of a sum of two joints are the sums of their coordinates.** -/
theorem the_coordinates_of_a_sum_of_two_joints_are_the_sums_of_their_coordinates (J J' : Joint2) :
    coords8 (jadd J J') = coords8 J + coords8 J' := by
  funext i
  fin_cases i <;> simp [coords8, jadd, APFPaper6.TurnRule3.nadd]

/-- **The form of a sum with itself is the sum of the four forms of its parts.** -/
theorem the_hinges_form_of_a_sum_of_two_joints_with_itself (G : Fin 8 → Fin 8 → ℝ) (J J' : Joint2) :
    form8 G (jadd J J') (jadd J J') = form8 G J J + form8 G J J' + form8 G J' J + form8 G J' J' := by
  unfold form8
  rw [the_coordinates_of_a_sum_of_two_joints_are_the_sums_of_their_coordinates]
  simp only [tableForm, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- **A symmetric table's form is symmetric.** -/
theorem a_symmetric_tables_form_is_symmetric (G : Fin 8 → Fin 8 → ℝ) (hG : Symm8 G) (J J' : Joint2) :
    form8 G J' J = form8 G J J' := by
  unfold form8 tableForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hG j i]
  ring

/-- **The common quarter turn of a sum is the sum of the turns.** -/
theorem the_common_quarter_turn_of_a_sum_is_the_sum_of_the_turns (J J' : Joint2) :
    jquarter (jadd J J') = jadd (jquarter J) (jquarter J') := by
  simp only [jquarter, jadd, quarter, APFPaper6.TurnRule3.nadd]
  ext <;> simp <;> ring

/-- **If the score of a symmetric table is kept by the common quarter turn, so is its form.** -/
theorem a_symmetric_table_whose_score_the_common_quarter_turn_keeps_is_kept_by_it (G : Fin 8 → Fin 8 → ℝ)
    (hG : Symm8 G) (hQ : ∀ J : Joint2, form8 G (jquarter J) (jquarter J) = form8 G J J) :
    KeptByTheCommonQuarterTurn8 G := by
  intro J J'
  have h := hQ (jadd J J')
  rw [the_common_quarter_turn_of_a_sum_is_the_sum_of_the_turns, the_hinges_form_of_a_sum_of_two_joints_with_itself,
    the_hinges_form_of_a_sum_of_two_joints_with_itself, hQ J, hQ J',
    a_symmetric_tables_form_is_symmetric G hG (jquarter J) (jquarter J'),
    a_symmetric_tables_form_is_symmetric G hG J J'] at h
  linarith

/-- **A score that the common quarter turn keeps and that is a symmetric table's has its table kept by the
turn.** -/
theorem a_score_that_the_common_quarter_turn_keeps_and_that_is_a_symmetric_tables_has_its_table_kept_by_the_turn
    (s : Joint2 → ℝ) (hK : ∀ J, s (jquarter J) = s J) (G : Fin 8 → Fin 8 → ℝ) (hG : Symm8 G)
    (hs : ∀ J, s J = form8 G J J) : KeptByTheCommonQuarterTurn8 G :=
  a_symmetric_table_whose_score_the_common_quarter_turn_keeps_is_kept_by_it G hG (fun J => by
    rw [← hs, ← hs, hK])

end Table

section Shares

open APFSib.MTree APFSib.ResWorld APFSib.Fragment APFSib.JointBridge APFSib.JointFrag APFSib.ScoreShare

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}

/-- **Row 276's third theorem with nothing asked of the turn on the table.** -/
theorem under_K1s_clause_a_score_on_joints_kept_by_the_quarter_turn_meeting_corners_apart_and_corner_units_gives_the_worlds_weight
    (s : Joint2 → ℝ) (hK : ∀ J, s (jquarter J) = s J)
    (h3 : NoThreeWayTerm (fun v : Fin 8 → ℤ => s (ofCoords8 v))) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
      ∀ c : ℝ, CornersApart8 G → CornerUnits8 G c → c ≠ 0 →
        ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)),
          scoreShare G σ x = jointWeight σ x := by
  obtain ⟨G, hG, hs, h⟩ :=
    APFOne.K1ClauseThm.under_K1s_clause_a_score_on_joints_kept_by_the_quarter_turn_meeting_the_hinges_other_three_conditions_gives_the_worlds_weight
      (A := A) (sem := sem) (meets := meets) (s0 := s0) s hK h3
  exact ⟨G, hG, hs, fun c hA hU hc =>
    h c (a_score_that_the_common_quarter_turn_keeps_and_that_is_a_symmetric_tables_has_its_table_kept_by_the_turn
      s hK G hG hs) hA hU hc⟩

/-- **Row 276's fourth theorem with nothing asked of the turn on the table.** -/
theorem under_K1s_clause_a_score_on_joints_kept_by_the_quarter_turn_that_agrees_with_K1_on_pairs_gives_the_worlds_weight_with_nothing_asked_of_the_turn_on_the_table
    (s : Joint2 → ℝ) (hK : ∀ J, s (jquarter J) = s J)
    (h3 : NoThreeWayTerm (fun v : Fin 8 → ℤ => s (ofCoords8 v))) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
      ∀ eps : ℝ, K1OnPairs8 G eps → eps ≠ 0 →
        ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)),
          scoreShare G σ x = jointWeight σ x := by
  obtain ⟨G, hG, hs, h⟩ :=
    APFOne.K1ClauseThm.under_K1s_clause_a_score_on_joints_kept_by_the_quarter_turn_that_agrees_with_K1_on_pairs_gives_the_worlds_weight
      (A := A) (sem := sem) (meets := meets) (s0 := s0) s hK h3
  exact ⟨G, hG, hs, fun eps hP he =>
    h eps (a_score_that_the_common_quarter_turn_keeps_and_that_is_a_symmetric_tables_has_its_table_kept_by_the_turn
      s hK G hG hs) hP he⟩

end Shares

end APFOne.TurnTableThm
