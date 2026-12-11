/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_under_call_35_K2s_clauses_4_6_8_10_and_12_at_a_place_of_the_one_world_and_the_word_with_a_making_partway_is_a_making_read_through_one_turn
title: K2's clauses 4, 6, 8, 10 and 12 at a place of the one world, under call 35, composed from pass 242 and Sib's files at a place. With each word read by a making there, the one world's actions at a place generate every complex map of the joint; adjoints are among them; the two-ended score separates every map; the makings, and each way's word with a making partway turned by the common quarter turn, are self-adjoint idempotents that do not commute; and each held joint gives a positive unital state. The word with a making partway is minus two i times the making with the axis read through one turn
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 10:50 Pacific: "proceed", to this seat's next step as reported at
 10:31 (MSG_070): the composition. Call 35 (Sib's ruling record of 10:15). Pass 242. Sib's K2 at a place (09:45),
 her clause 8 file (10:21) and her clause 7 (a) file (10:39), whose pieces hOne are used here. Sib's point of
 reading of 10:39 on reading each word by a making.
status: Every statement is about the SUPPLIED one world and its supplied fragments, at the origin, at even
 links, and about the maps of a joint at a place. Nothing is derived from the inputs. Clause 7 is not composed
 here: only the piece read through one turn is shown to come from the one world's word.
statement: in words.
 1. The word with a making partway acts at the origin by minus two i times the making with the axis read
    through one turn onto the next axis.
 2. Its adjoint is minus itself.
 3. Half the piece read through one turn is a self-adjoint idempotent, and it does not commute with the
    making with the axis.
 4. Each way's word is the sum of its two reads by that way's making.
 5. So, with each word read by a making as call 35 rules, the one world's actions at a place generate every
    complex map of the joint.
 6. The common quarter turn times the word, over four, is that way's making read through one turn.
 7. A matrix of one way is fixed by what it is on the joint.
 8. For each way, the making read through one turn is a self-adjoint idempotent that does not commute with
    that way's making with the axis.
 9. What commutes with every action read by a making is a real number plus a real multiple of the common
    quarter turn.
 10. The five clauses together at a place of the one world: clause 4, the algebra is everything and its
     centre is a + b times the quarter turn; clause 6, the adjoint for the weight form is the conjugate
     transpose, the word's adjoint is minus itself, the quarter turn's is three of it, and the algebra holds
     every adjoint; clause 8, the two-ended score separates every map; clause 10, each making is a
     self-adjoint idempotent, and so is the first way's making read through one turn, which comes from the
     word and the quarter turn and does not commute with the making, and every self-adjoint map is in the
     algebra; clause 12, each held joint gives a positive unital state whose value on a making is the share
     of the weight that making leaves.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or any of its clauses, is discharged. Nothing here says a weight, a state or
 a share is a probability.
-/
import Definitions.Def_APFOne_TheOneWorldsActionsAtAPlaceEachReadByAMakingThere
import Theorems.Thm_APFSib_K2_clause_7_a_at_a_place_the_record_shares_of_sixteen_completed_contexts_tell_held_joints_apart_exactly_up_to_a_complex_multiple
import Theorems.Thm_APFOne_under_call_35_ticks_alone_act_at_a_place_by_a_multiple_of_the_identity_a_making_partway_does_not_commute_and_the_one_worlds_actions_at_a_place_generate_every_complex_map

set_option autoImplicit false
open APFPaper6.TurnRule3 Matrix Complex APFSib.Place

namespace APFOne.AtAPlace

theorem the_word_is_minus_two_i_times_the_making_read_through_one_turn : Amat = (-2 * I) • hOne 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Amat, hOne, oneIdx, relayM, sideM, ix, Matrix.mul_apply, single, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] <;> ring_nf <;> simp [Complex.I_sq]

theorem the_words_adjoint_is_minus_itself : Amatᴴ = -Amat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Amat, Matrix.conjTranspose_apply]

theorem half_the_piece_is_a_self_adjoint_idempotent :
    ((1 / 2 : ℂ) • hOne 2)ᴴ = (1 / 2 : ℂ) • hOne 2 ∧
      ((1 / 2 : ℂ) • hOne 2) * ((1 / 2 : ℂ) • hOne 2) = (1 / 2 : ℂ) • hOne 2 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hOne, oneIdx, relayM, sideM, ix, Matrix.mul_apply, single, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] <;> ring_nf <;> simp [Complex.ext_iff] <;> norm_num

theorem the_making_read_through_one_turn_does_not_commute_with_the_making :
    ¬ Commute ((1 / 2 : ℂ) • hOne 2) (sideM true) := by
  intro h
  have := congrFun (congrFun h.eq 1) 0
  simp [hOne, oneIdx, relayM, sideM, ix, Matrix.mul_apply, single, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] at this


theorem the_word_is_its_two_reads_by_a_making_added :
    firstM Amat = makingM true true * firstM Amat + makingM true false * firstM Amat ∧
      secondM Amat = makingM false true * secondM Amat + makingM false false * secondM Amat := by
  have h1 := a_ways_two_makings_add_to_the_identity true
  have h2 := a_ways_two_makings_add_to_the_identity false
  constructor
  · rw [← add_mul, h1, one_mul]
  · rw [← add_mul, h2, one_mul]

theorem under_call_35_the_actions_each_read_by_a_making_generate_every_complex_map_of_the_joint :
    Algebra.adjoin ℝ atAPlaceReadByMakings = ⊤ := by
  rw [eq_top_iff, ← under_call_35_the_one_worlds_actions_at_a_place_generate_every_complex_map_of_the_joint]
  refine Algebra.adjoin_le fun M hM => ?_
  have mk : ∀ w s, makingM w s ∈ Algebra.adjoin ℝ atAPlaceReadByMakings :=
    fun w s => Algebra.subset_adjoin (Or.inl ⟨w, s, rfl⟩)
  rcases hM with ⟨w, s, rfl⟩ | ⟨u, rfl⟩ | rfl | rfl | rfl
  · exact mk w s
  · exact Algebra.subset_adjoin (Or.inr (Or.inl ⟨u, rfl⟩))
  · exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl)))
  · rw [the_word_is_its_two_reads_by_a_making_added.1]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl ⟨true, rfl⟩)))))
      (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, rfl⟩)))))
  · rw [the_word_is_its_two_reads_by_a_making_added.2]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr ⟨true, rfl⟩)))))
      (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr ⟨false, rfl⟩)))))

theorem the_word_then_the_common_quarter_turn_is_four_times_a_making_read_through_one_turn :
    firstM ((1 / 2 : ℂ) • hOne 2) = (1 / 4 : ℂ) • (quarterM * firstM Amat) ∧
      secondM ((1 / 2 : ℂ) • hOne 2) = (1 / 4 : ℂ) • (quarterM * secondM Amat) := by
  have e : (1 / 2 : ℂ) • hOne 2 = (1 / 4 : ℂ) • ((I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Amat) := by
    rw [the_word_is_minus_two_i_times_the_making_read_through_one_turn, smul_one_mul, smul_smul, smul_smul]
    congr 1
    ring_nf
    simp [Complex.I_sq]
    norm_num
  have q1 := (the_two_ways_share_one_quarter_turn).1
  have q2 := (the_two_ways_share_one_quarter_turn).2
  constructor
  · rw [e, firstM_smul, firstM_mul, q1]
  · rw [e, secondM_smul, secondM_mul, q2]


theorem firstM_injective {A B : Matrix (Fin 2) (Fin 2) ℂ} (h : firstM A = firstM B) : A = B := by
  ext a c
  have := congrFun (congrFun h (a, 0)) (c, 0)
  simpa [firstM] using this

theorem secondM_injective {A B : Matrix (Fin 2) (Fin 2) ℂ} (h : secondM A = secondM B) : A = B := by
  ext b d
  have := congrFun (congrFun h (0, b)) (0, d)
  simpa [secondM] using this

theorem the_first_ways_making_read_through_one_turn_is_a_self_adjoint_idempotent_that_does_not_commute_with_its_making :
    (firstM ((1 / 2 : ℂ) • hOne 2))ᴴ = firstM ((1 / 2 : ℂ) • hOne 2) ∧
      firstM ((1 / 2 : ℂ) • hOne 2) * firstM ((1 / 2 : ℂ) • hOne 2) = firstM ((1 / 2 : ℂ) • hOne 2) ∧
      ¬ Commute (firstM ((1 / 2 : ℂ) • hOne 2)) (makingM true true) := by
  obtain ⟨hs, hi⟩ := half_the_piece_is_a_self_adjoint_idempotent
  refine ⟨by rw [firstM_conjTranspose, hs], by rw [← firstM_mul, hi], fun h => ?_⟩
  apply the_making_read_through_one_turn_does_not_commute_with_the_making
  have e := h.eq
  simp only [makingM] at e
  rw [← firstM_mul, ← firstM_mul] at e
  exact firstM_injective e

theorem the_second_ways_making_read_through_one_turn_is_a_self_adjoint_idempotent_that_does_not_commute_with_its_making :
    (secondM ((1 / 2 : ℂ) • hOne 2))ᴴ = secondM ((1 / 2 : ℂ) • hOne 2) ∧
      secondM ((1 / 2 : ℂ) • hOne 2) * secondM ((1 / 2 : ℂ) • hOne 2) = secondM ((1 / 2 : ℂ) • hOne 2) ∧
      ¬ Commute (secondM ((1 / 2 : ℂ) • hOne 2)) (makingM false true) := by
  obtain ⟨hs, hi⟩ := half_the_piece_is_a_self_adjoint_idempotent
  refine ⟨by rw [secondM_conjTranspose, hs], by rw [← secondM_mul, hi], fun h => ?_⟩
  apply the_making_read_through_one_turn_does_not_commute_with_the_making
  have e := h.eq
  simp only [makingM] at e
  rw [← secondM_mul, ← secondM_mul] at e
  exact secondM_injective e

theorem under_call_35_what_commutes_with_every_action_read_by_a_making_is_a_plus_b_times_the_quarter_turn
    (M : Matrix Ix Ix ℂ) (hM : ∀ N ∈ atAPlaceReadByMakings, Commute N M) :
    ∃ a b : ℝ, M = a • 1 + b • quarterM := by
  have hall : ∀ N ∈ Algebra.adjoin ℝ atAPlaceReadByMakings, Commute N M := by
    intro N hN
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hN (fun x hx => (hM x hx).symm)).symm
  refine what_commutes_with_every_fragment_is_a_complex_multiple_of_the_identity M (fun N _ => hall N ?_)
  rw [under_call_35_the_actions_each_read_by_a_making_generate_every_complex_map_of_the_joint]
  trivial

theorem under_call_35_k2s_clauses_4_6_8_10_and_12_at_a_place_of_the_one_world :
    (Algebra.adjoin ℝ atAPlaceReadByMakings = ⊤ ∧
      ∀ M : Matrix Ix Ix ℂ, (∀ N ∈ atAPlaceReadByMakings, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
    ((∀ (M : Matrix Ix Ix ℂ) (u v : Ix → ℂ), wform (M *ᵥ u) v = wform u (Mᴴ *ᵥ v)) ∧
      Amatᴴ = -Amat ∧ quarterMᴴ = quarterM ^ 3 ∧
      ∀ M ∈ Algebra.adjoin ℝ atAPlaceReadByMakings, Mᴴ ∈ Algebra.adjoin ℝ atAPlaceReadByMakings) ∧
    (∀ X : Matrix Ix Ix ℂ, (∀ J J' : APFPaper6.TwoWays.Joint2, wform (toC J') (X *ᵥ toC J) = 0) → X = 0) ∧
    ((∀ w s : Bool, (makingM w s)ᴴ = makingM w s ∧ makingM w s * makingM w s = makingM w s) ∧
      Amat = (-2 * I) • hOne 2 ∧
      firstM ((1 / 2 : ℂ) • hOne 2) = (1 / 4 : ℂ) • (quarterM * firstM Amat) ∧
      ((firstM ((1 / 2 : ℂ) • hOne 2))ᴴ = firstM ((1 / 2 : ℂ) • hOne 2) ∧
        firstM ((1 / 2 : ℂ) • hOne 2) * firstM ((1 / 2 : ℂ) • hOne 2) = firstM ((1 / 2 : ℂ) • hOne 2) ∧
        ¬ Commute (firstM ((1 / 2 : ℂ) • hOne 2)) (makingM true true)) ∧
      ∀ M : Matrix Ix Ix ℂ, Mᴴ = M → M ∈ Algebra.adjoin ℝ atAPlaceReadByMakings) ∧
    (∀ J : APFPaper6.TwoWays.Joint2, APFPaper6.TwoWays.jweight J ≠ 0 → ∃ ω : Matrix Ix Ix ℂ →ₗ[ℝ] ℝ,
      ω 1 = 1 ∧ (∀ M : Matrix Ix Ix ℂ, 0 ≤ ω (Mᴴ * M)) ∧
      (∀ e : Matrix Ix Ix ℂ, IsEffectM e → 0 ≤ ω e ∧ ω e ≤ 1) ∧
      (∀ w s : Bool, ω (makingM w s) =
        (APFPaper6.TwoWays.jweight (APFPaper6.TwoWays.gained w s J) : ℝ) / (APFPaper6.TwoWays.jweight J : ℝ)) ∧
      ∀ M : Matrix Ix Ix ℂ, ω M = stateAt (toC J) M) := by
  have htop := under_call_35_the_actions_each_read_by_a_making_generate_every_complex_map_of_the_joint
  refine ⟨⟨htop, under_call_35_what_commutes_with_every_action_read_by_a_making_is_a_plus_b_times_the_quarter_turn⟩,
    ⟨the_adjoint_for_the_weight_form_is_the_conjugate_transpose, the_words_adjoint_is_minus_itself,
      the_common_quarter_turns_adjoint_is_three_of_it, fun M _ => by rw [htop]; trivial⟩,
    the_two_ended_score_separates_maps_of_the_joint,
    ⟨fun w s => ⟨a_making_is_its_own_adjoint w s, a_making_is_idempotent w s⟩,
      the_word_is_minus_two_i_times_the_making_read_through_one_turn,
      the_word_then_the_common_quarter_turn_is_four_times_a_making_read_through_one_turn.1,
      the_first_ways_making_read_through_one_turn_is_a_self_adjoint_idempotent_that_does_not_commute_with_its_making,
      fun M _ => by rw [htop]; trivial⟩,
    each_held_joint_gives_a_positive_unital_state⟩

end APFOne.AtAPlace
