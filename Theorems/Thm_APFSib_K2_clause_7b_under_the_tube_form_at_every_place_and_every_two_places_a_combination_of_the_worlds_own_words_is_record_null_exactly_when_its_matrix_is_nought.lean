/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_K2_clause_7b_under_the_tube_form_at_every_place_and_every_two_places_a_combination_of_the_worlds_own_words_is_record_null_exactly_when_its_matrix_is_nought
title: Amendment D's S1. K2's clause 7 (b) at every place and at every two places of the world of record under the tube form, with the world's own words and the quarter turn off the list (row 71): a real combination of the words read there is nought under every two-ended score exactly when its matrix is nought; each way's two makings less the identity is such a combination; a complex multiple of a held joint gives the same state on every map; and the quarter turn is in the real algebra of the words, is not record-null, squares to minus one, and with the reals is all that commutes with them
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 18:53 Pacific (relayed in the builder's MSG_108): "Lets pivot to
 buttoning these up - can you formalize this plan with the sib and get to work?" Amendment D (the builder, 18:58),
 its S1. This seat's clause 7 (b) file at a place (row 48) and its clause 8 file (separation). The builder's pass 258
 (row 71: the actions at a place and at two places from the world's own words, and their commutant).
status: Theorems about the SUPPLIED world of record under the tube form and the maps of a joint. No declared input
 is used. Nothing is derived from the inputs.
statement: in words.
 1. The two-ended score of a real combination of maps is the score of the combination's matrix; so a combination
    is nought under every two-ended score exactly when its matrix is nought (by clause 8's separation).
 2. At every place p, for combinations of members of the real algebra of the world's words read at p: record-null
    exactly when the matrix is nought; each way's two makings, which are among the words, less the identity is
    such a combination, and is nought; a complex multiple of a held joint gives the same state on every map; the
    quarter turn is in that algebra (row 71), is not record-null as a direction, squares to minus one, and with
    the real numbers is all that commutes with the words (row 71).
 3. The same with the first way at p and the second at q.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or any of its clauses, is discharged. Part 1 holds of every map of the joint,
 so the place enters only through which maps are the words there.
-/
import Theorems.Thm_APFOne_under_the_tube_form_the_common_quarter_turn_comes_from_six_ticks_read_back_to_either_side_so_clauses_4_and_21_hold_from_the_worlds_own_words
import Theorems.Thm_APFSib_K2_clause_7_b_at_a_place_a_combination_of_words_is_record_null_exactly_when_its_matrix_is_nought_and_a_complex_multiple_of_a_held_joint_gives_the_same_state

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid Matrix Complex APFSib.Place

namespace APFSib.Clause7bTube

/-- The two-ended score of a real combination of maps is the score of the combination's matrix. -/
theorem the_score_of_a_combination_of_maps_is_the_score_of_its_sum (cs : List (ℝ × Matrix Ix Ix ℂ)) (u v : Ix → ℂ) :
    (cs.map (fun c => c.1 * wform v (c.2 *ᵥ u))).sum = wform v ((cs.map (fun c => c.1 • c.2)).sum *ᵥ u) := by
  induction cs with
  | nil => simp [wform]
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, add_mulVec, wform_add_right, smul_mulVec,
      wform_smul_right]

/-- A real combination of maps is nought under every two-ended score exactly when its matrix is nought. -/
theorem a_combination_of_maps_is_record_null_exactly_when_its_sum_is_nought (cs : List (ℝ × Matrix Ix Ix ℂ)) :
    (∀ J J' : APFPaper6.TwoWays.Joint2, (cs.map (fun c => c.1 * wform (toC J') (c.2 *ᵥ toC J))).sum = 0) ↔
      (cs.map (fun c => c.1 • c.2)).sum = 0 := by
  constructor
  · intro h
    refine the_two_ended_score_separates_maps_of_the_joint _ fun J J' => ?_
    rw [← the_score_of_a_combination_of_maps_is_the_score_of_its_sum]
    exact h J J'
  · intro h J J'
    rw [the_score_of_a_combination_of_maps_is_the_score_of_its_sum, h, zero_mulVec]
    simp [wform]

/-- K2's clause 7 (b) at every place under the tube form, with the world's own words (the quarter turn off the
list): a real combination of the words read at the place is record-null exactly when its matrix is nought; each
way's two makings less the identity (the empty word) is such a combination, and is record-null; a complex multiple of a
held joint gives the same state on every map; and the quarter turn is in the real algebra of the words, is not
record-null as a direction, squares to minus one, and with the real numbers is all that commutes with them. -/
theorem k2s_clause_7b_at_every_place_under_the_tube_form (p : V3) :
    (∀ cs : List (ℝ × Matrix Ix Ix ℂ), (∀ c ∈ cs, c.2 ∈ Algebra.adjoin ℝ (APFOne.TubeWords.atAPlaceTubeWords p)) →
      ((∀ J J' : APFPaper6.TwoWays.Joint2, (cs.map (fun c => c.1 * wform (toC J') (c.2 *ᵥ toC J))).sum = 0) ↔
        (cs.map (fun c => c.1 • c.2)).sum = 0)) ∧
    (∀ w : Bool, makingM w true ∈ APFOne.TubeWords.atAPlaceTubeWords p ∧
      makingM w false ∈ APFOne.TubeWords.atAPlaceTubeWords p ∧
      ([((1 : ℝ), makingM w true), ((1 : ℝ), makingM w false), ((-1 : ℝ), (1 : Matrix Ix Ix ℂ))].map
        (fun c => c.1 • c.2)).sum = 0) ∧
    (∀ (ψ : Ix → ℂ) (κ : ℂ), κ ≠ 0 → ∀ M : Matrix Ix Ix ℂ, stateAt (κ • ψ) M = stateAt ψ M) ∧
    quarterM ∈ Algebra.adjoin ℝ (APFOne.TubeWords.atAPlaceTubeWords p) ∧
    (∃ J J' : APFPaper6.TwoWays.Joint2, wform (toC J') (quarterM *ᵥ toC J) ≠ 0) ∧
    quarterM * quarterM = -1 ∧
    (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ APFOne.TubeWords.atAPlaceTubeWords p, Commute N M) →
      ∃ a b : ℝ, M = a • 1 + b • quarterM) := by
  refine ⟨fun cs _ => a_combination_of_maps_is_record_null_exactly_when_its_sum_is_nought cs, fun w => ?_,
    a_complex_multiple_gives_the_same_state_on_every_map, APFOne.TubeWords.quarter_mem_words p,
    the_common_quarter_turn_as_a_direction_is_not_record_null, the_common_quarter_turn_squared_is_minus_one,
    APFOne.TubeWords.under_the_tube_form_at_every_place_what_commutes_with_every_word_there_is_a_plus_b_times_the_quarter_turn p⟩
  refine ⟨Or.inl ⟨w, true, rfl⟩, Or.inl ⟨w, false, rfl⟩, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_smul, neg_smul, add_zero]
  rw [← add_assoc, a_ways_two_makings_add_to_the_identity, add_neg_cancel]

/-- The same at every two places, the first way at p and the second at q. -/
theorem k2s_clause_7b_at_every_two_places_under_the_tube_form (p q : V3) :
    (∀ cs : List (ℝ × Matrix Ix Ix ℂ), (∀ c ∈ cs, c.2 ∈ Algebra.adjoin ℝ (APFOne.TubeWords.atTwoPlacesWords p q)) →
      ((∀ J J' : APFPaper6.TwoWays.Joint2, (cs.map (fun c => c.1 * wform (toC J') (c.2 *ᵥ toC J))).sum = 0) ↔
        (cs.map (fun c => c.1 • c.2)).sum = 0)) ∧
    (∀ w : Bool, makingM w true ∈ APFOne.TubeWords.atTwoPlacesWords p q ∧
      makingM w false ∈ APFOne.TubeWords.atTwoPlacesWords p q ∧
      ([((1 : ℝ), makingM w true), ((1 : ℝ), makingM w false), ((-1 : ℝ), (1 : Matrix Ix Ix ℂ))].map
        (fun c => c.1 • c.2)).sum = 0) ∧
    (∀ (ψ : Ix → ℂ) (κ : ℂ), κ ≠ 0 → ∀ M : Matrix Ix Ix ℂ, stateAt (κ • ψ) M = stateAt ψ M) ∧
    quarterM ∈ Algebra.adjoin ℝ (APFOne.TubeWords.atTwoPlacesWords p q) ∧
    (∃ J J' : APFPaper6.TwoWays.Joint2, wform (toC J') (quarterM *ᵥ toC J) ≠ 0) ∧
    quarterM * quarterM = -1 ∧
    (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ APFOne.TubeWords.atTwoPlacesWords p q, Commute N M) →
      ∃ a b : ℝ, M = a • 1 + b • quarterM) := by
  refine ⟨fun cs _ => a_combination_of_maps_is_record_null_exactly_when_its_sum_is_nought cs, fun w => ?_,
    a_complex_multiple_gives_the_same_state_on_every_map, APFOne.TubeWords.quarter_mem_words2 p q,
    the_common_quarter_turn_as_a_direction_is_not_record_null, the_common_quarter_turn_squared_is_minus_one,
    APFOne.TubeWords.under_the_tube_form_at_every_two_places_what_commutes_with_every_word_there_is_a_plus_b_times_the_quarter_turn p q⟩
  refine ⟨Or.inl ⟨w, true, rfl⟩, Or.inl ⟨w, false, rfl⟩, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_smul, neg_smul, add_zero]
  rw [← add_assoc, a_ways_two_makings_add_to_the_identity, add_neg_cancel]

end APFSib.Clause7bTube
