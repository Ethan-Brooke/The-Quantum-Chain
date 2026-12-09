/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_K2_clause_7_b_at_a_place_a_combination_of_words_is_record_null_exactly_when_its_matrix_is_nought_and_a_complex_multiple_of_a_held_joint_gives_the_same_state
title: K2's clause 7 part (b) at one place, in the world of two ways at a place, and the clause whole. A real combination of words, each scored two-ended as ruling C reads a completed word, is nought under every completed score exactly when its matrix is nought; so the Supplement's exact readout-null ideal is the kernel of the map to matrices, and with clause 4 the readout quotient is every complex map of the joint. The certain effect less doing nothing is such a combination. A complex multiple of a held joint gives the same state on every map, so the record quotient of held joints identifies it; the common quarter turn as a direction is not record-null, and is central with square minus one
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 10:57 Pacific: "Proceed", to this seat's next steps (7 (b) by
 math first). Ruling C of 2026-11-15 11:56 HST (the score of a completed word is K1's score between what the word
 makes of what is held and what the test reads). Paper 5 Supplement v7.33: lines 396 to 420 (the closed two-ended
 score, with a process in the channel B(Tx, y)); 790 to 860 (the score null space and the canonical quotient by
 "the exact readout-null ideal"); 932 to 950 ("Exact APF burden", "Tomographic stop rule"); 1425 to 1450 (the
 record functor and "A universally record-null difference is removed by the record quotient"); 1820 to 1834
 ("Only the diagonal common action is record-null"); 2012 to 2030 (the descent of the common phase to a central
 element of square minus one). The pull-back seat's memo of 2026-11-15, pass 48, section 3. This seat's clause 7
 (a) and clause 8 files, used as they stand.
status: Every statement is about SUPPLIED data: the world of two ways at a place and its joint read as four
 complex numbers. Nothing is derived from the inputs.
statement: in words.
 A. The two-ended score of a real combination of words is the score of its matrix. So a combination is nought
    under every completed score exactly when its matrix is nought. The certain effect less doing nothing (each of
    the first way's makings, less the empty word) is such a combination.
 B. A complex multiple, not nought, of a held joint gives the same state on every map; so does the common quarter
    turn of a held joint. The common quarter turn, as a map, is not nought under the two-ended score.
 C. Clause 7 together: record shares tell held joints apart exactly up to a complex multiple; a complex multiple
    gives the same state on every map; a combination of words is record-null exactly when its matrix is nought;
    the common quarter turn is not record-null as a direction, squares to minus one, and with the real numbers is
    all that commutes with every fragment.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or clause 7, is discharged: this is one place of a supplied world, a finite
 fragment. That a quotient taken by the contextual equivalence of single words, in place of the score form, would
 not remove the certain effect less doing nothing (its coefficients sum to one, and every difference of two words
 sums to nought) is said in words and not typed.
-/
import Theorems.Thm_APFSib_K2_clause_7_a_at_a_place_the_record_shares_of_sixteen_completed_contexts_tell_held_joints_apart_exactly_up_to_a_complex_multiple

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays Matrix Complex APFPaper1.Continuation

namespace APFSib.Place

/-! A. Directions: a real combination of words, scored two-ended as ruling C reads a completed word. -/

theorem the_score_of_a_combination_is_the_score_of_its_matrix {c : Ctx}
    (cs : List (ℝ × Σ h : Ctx, Word Fr c h)) (u v : Ix → ℂ) :
    (cs.map (fun p => p.1 * wform v (wordM p.2.2 *ᵥ u))).sum =
      wform v ((cs.map (fun p => p.1 • wordM p.2.2)).sum *ᵥ u) := by
  induction cs with
  | nil => simp [wform]
  | cons p cs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, add_mulVec, wform_add_right, smul_mulVec,
      wform_smul_right]

theorem a_combination_of_words_is_record_null_exactly_when_its_matrix_is_nought {c : Ctx}
    (cs : List (ℝ × Σ h : Ctx, Word Fr c h)) :
    (∀ J J' : Joint2, (cs.map (fun p => p.1 * wform (toC J') (wordM p.2.2 *ᵥ toC J))).sum = 0) ↔
      (cs.map (fun p => p.1 • wordM p.2.2)).sum = 0 := by
  constructor
  · intro h
    refine the_two_ended_score_separates_maps_of_the_joint _ fun J J' => ?_
    rw [← the_score_of_a_combination_is_the_score_of_its_matrix]
    exact h J J'
  · intro h J J'
    rw [the_score_of_a_combination_is_the_score_of_its_matrix, h, zero_mulVec]
    simp [wform]

theorem the_certain_effect_less_doing_nothing_is_a_record_null_combination (c : Ctx) :
    (List.map (fun p : ℝ × Σ h : Ctx, Word Fr c h => p.1 • wordM p.2.2)
      [(1, ⟨c, Word.single (Fr.mk c true true)⟩), (1, ⟨c, Word.single (Fr.mk c true false)⟩),
        (-1, ⟨c, Word.nil c⟩)]).sum = 0 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Word.single, wordM, fragM, one_mul,
    one_smul, neg_smul, add_zero]
  rw [← add_assoc, a_ways_two_makings_add_to_the_identity, add_neg_cancel]

/-! B. States: a complex multiple gives the same state on every map, so the record quotient of held joints
identifies it; the common quarter turn as a direction is not record-null, and is central with square minus one. -/

theorem a_complex_multiple_gives_the_same_state_on_every_map (ψ : Ix → ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (M : Matrix Ix Ix ℂ) : stateAt (κ • ψ) M = stateAt ψ M := by
  rw [stateAt, stateAt, mulVec_smul, wform_smul_smul, wform_smul_smul,
    mul_div_mul_left _ _ (Complex.normSq_pos.2 hκ).ne']

theorem the_common_quarter_turn_of_a_held_joint_gives_the_same_state_on_every_map (J : Joint2)
    (M : Matrix Ix Ix ℂ) : stateAt (toC (jquarter J)) M = stateAt (toC J) M := by
  rw [toC_jquarter, quarterM, smul_mulVec, one_mulVec, a_complex_multiple_gives_the_same_state_on_every_map _ _ I_ne_zero]

theorem the_common_quarter_turn_as_a_direction_is_not_record_null :
    ∃ J J' : Joint2, wform (toC J') (quarterM *ᵥ toC J) ≠ 0 := by
  refine ⟨(⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩), (⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩), ?_⟩
  simp [wform, quarterM, smul_mulVec, one_mulVec, toC, cpart, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

/-! C. Clause 7 at a place, both parts. -/

theorem k2s_clause_7_at_a_place_of_the_world_of_two_ways :
    (∀ J J' : Joint2, jweight J ≠ 0 → jweight J' ≠ 0 →
      ((∀ i j, recShare (toC J) i j = recShare (toC J') i j) ↔ ∃ κ : ℂ, toC J' = κ • toC J)) ∧
    (∀ (ψ : Ix → ℂ) (κ : ℂ), κ ≠ 0 → ∀ M : Matrix Ix Ix ℂ, stateAt (κ • ψ) M = stateAt ψ M) ∧
    (∀ (c : Ctx) (cs : List (ℝ × Σ h : Ctx, Word Fr c h)),
      (∀ J J' : Joint2, (cs.map (fun p => p.1 * wform (toC J') (wordM p.2.2 *ᵥ toC J))).sum = 0) ↔
        (cs.map (fun p => p.1 • wordM p.2.2)).sum = 0) ∧
    (∃ J J' : Joint2, wform (toC J') (quarterM *ᵥ toC J) ≠ 0) ∧
    quarterM * quarterM = -1 ∧
    (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ fragmentsAtAPlace, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) :=
  ⟨record_shares_tell_held_joints_apart_exactly_up_to_a_complex_multiple,
    a_complex_multiple_gives_the_same_state_on_every_map,
    fun _ cs => a_combination_of_words_is_record_null_exactly_when_its_matrix_is_nought cs,
    the_common_quarter_turn_as_a_direction_is_not_record_null,
    the_common_quarter_turn_squared_is_minus_one,
    what_commutes_with_every_fragment_is_a_complex_multiple_of_the_identity⟩

end APFSib.Place
