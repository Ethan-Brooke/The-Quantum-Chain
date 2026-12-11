/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_K2_clause_8_at_a_place_the_two_ended_score_separates_every_map_the_one_ended_score_exactly_the_self_adjoint_ones_with_K4_and_K5_at_a_place
title: K2's clause 8 at one place, in the world of two ways at a place. The two-ended score between held joints separates every complex map of the joint, so a real combination of words that every completed context scores nought is the nought map; the one-ended score of a held joint separates exactly the self-adjoint maps, and sees nothing of the common quarter turn. With it, clauses 9 and 11 on a joint under K1's ruled score read on pairs as one theorem, and K4's clauses 25 to 28 and K5's 29, 31 and 32 at a place, the second way read as the reference
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 10:12 Pacific: "a word's action at a place means the word followed
 by a making there. proceed." (call 35, RULING_call_35_…_2026-11-27), and 09:08 Pacific (call 34, whose advice set
 this seat's next steps). Amendment B to THE ONE PLAN, R3, and the builder's MSG_066, which assign clause 8, then 7
 (a), then K4's 25 to 27 and K5's 31 and 29 at a place to this seat. Paper 5 Supplement v7.33, lines 723 to 960
 (the score null space, Lemma "Contextual null versus score null", the remark "Tomographic stop rule") and 2742 to
 2794. This seat's K2 file at a place, its hinge file and its pair file, used as they stand.
status: Every statement is about SUPPLIED data: the world of two ways at a place, its joint read as four complex
 numbers, and a score meeting this seat's named conditions. Nothing is derived from the inputs. Nothing here says
 the weight, a state or any score is a probability, and nothing identifies the matrices with physical readouts.
statement: in words.
 A. Clause 8. At each corner, the unit and i times the unit are held joints. What every held joint scores nought
    in the weight form is nought. So the two-ended score separates: a map of the joint whose score between every
    two held joints is nought is the nought map, and the score null space at a place is nought. The weight form
    is symmetric and adds in each place, and the sum of two joints reads as the sum of their four numbers. The
    one-ended score of every held joint separates the self-adjoint maps; it is nought on a map for every held
    joint exactly when the map's adjoint is its negative; so it sees nothing of the common quarter turn, which
    is not nought.
 B. Clauses 9 and 11 on a joint, with K1's ruled score read on pairs and epsilon at least nought, as one theorem:
    each way's two makings add to the whole, and each lies between nought and the whole.
 C. K4 at a place: a map of the first way and a map of the second commute; each way's maps are unital and
    multiply as that way's (section B of the K2 file); both ways share one quarter turn; and every map of the
    joint is a sum of products of a map of each way.
 D. K5 at a place, the second way read as the reference: a map of the first way applied to the joint with a
    reference is its own matrix, so it is fixed by what it does there; any map applied on both sides keeps a
    positive map of the joint positive, and so does each fragment acting on one way with the other left alone;
    a way's two makings account for the whole, and a turn onto the next axis for twice the whole.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, K4 or K5, or any of their clauses, is discharged: these are typed at one place
 of a supplied world, a finite fragment, and the physical identification of the Supplement is not touched.
-/
import Theorems.Thm_APFSib_K2_at_a_place_two_ways_turns_and_makings_generate_every_complex_map_of_the_joint_with_adjoints_among_words_self_adjoint_makings_and_a_positive_unital_state_from_each_held_joint

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays Matrix Complex

namespace APFSib.Place

/-! A. Clause 8 at a place: linear score separation. -/

theorem wform_single_one (i : Ix) (v : Ix → ℂ) : wform (Pi.single i 1) v = (v i).re := by
  simp [wform, dotProduct, Pi.single_apply]

theorem wform_single_I (i : Ix) (v : Ix → ℂ) : wform (Pi.single i I) v = (v i).im := by
  simp [wform, dotProduct, Pi.single_apply, apply_ite, Complex.mul_re]

theorem a_unit_and_i_at_each_corner_are_held_joints (i : Ix) :
    (∃ J : Joint2, toC J = Pi.single i 1) ∧ ∃ J : Joint2, toC J = Pi.single i I := by
  obtain ⟨a, b⟩ := i
  fin_cases a <;> fin_cases b
  · exact ⟨⟨(⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩), by funext j; obtain ⟨c, d⟩ := j; fin_cases c <;> fin_cases d <;>
      simp [toC, cpart, Complex.ext_iff]⟩,
      ⟨(⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩), by funext j; obtain ⟨c, d⟩ := j; fin_cases c <;> fin_cases d <;>
      simp [toC, cpart, Complex.ext_iff]⟩⟩
  · exact ⟨⟨(⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩), by funext j; obtain ⟨c, d⟩ := j; fin_cases c <;> fin_cases d <;>
      simp [toC, cpart, Complex.ext_iff]⟩,
      ⟨(⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩), by funext j; obtain ⟨c, d⟩ := j; fin_cases c <;> fin_cases d <;>
      simp [toC, cpart, Complex.ext_iff]⟩⟩
  · exact ⟨⟨(⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩), by funext j; obtain ⟨c, d⟩ := j; fin_cases c <;> fin_cases d <;>
      simp [toC, cpart, Complex.ext_iff]⟩,
      ⟨(⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩), by funext j; obtain ⟨c, d⟩ := j; fin_cases c <;> fin_cases d <;>
      simp [toC, cpart, Complex.ext_iff]⟩⟩
  · exact ⟨⟨(⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩), by funext j; obtain ⟨c, d⟩ := j; fin_cases c <;> fin_cases d <;>
      simp [toC, cpart, Complex.ext_iff]⟩,
      ⟨(⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩), by funext j; obtain ⟨c, d⟩ := j; fin_cases c <;> fin_cases d <;>
      simp [toC, cpart, Complex.ext_iff]⟩⟩

theorem what_every_held_test_scores_nought_is_nought (v : Ix → ℂ) (h : ∀ J : Joint2, wform (toC J) v = 0) :
    v = 0 := by
  funext i
  obtain ⟨⟨J1, h1⟩, ⟨J2, h2⟩⟩ := a_unit_and_i_at_each_corner_are_held_joints i
  have e1 := h J1
  have e2 := h J2
  rw [h1, wform_single_one] at e1
  rw [h2, wform_single_I] at e2
  exact Complex.ext e1 e2

theorem the_two_ended_score_separates_maps_of_the_joint (X : Matrix Ix Ix ℂ)
    (h : ∀ J J' : Joint2, wform (toC J') (X *ᵥ toC J) = 0) : X = 0 := by
  have hcol : ∀ J : Joint2, X *ᵥ toC J = 0 := fun J => what_every_held_test_scores_nought_is_nought _ (h J)
  ext i j
  obtain ⟨⟨J1, h1⟩, -⟩ := a_unit_and_i_at_each_corner_are_held_joints j
  have := congrFun (hcol J1) i
  rw [h1, mulVec_single_one] at this
  simpa using this


theorem wform_comm (u v : Ix → ℂ) : wform u v = wform v u := by
  simp [wform, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re]
  ring

theorem wform_add_left (u u' v : Ix → ℂ) : wform (u + u') v = wform u v + wform u' v := by
  simp [wform, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re]
  ring

theorem toC_jadd (J K : Joint2) : toC (jadd J K) = toC J + toC K := by
  funext i
  obtain ⟨a, b⟩ := i
  fin_cases a <;> fin_cases b <;> simp [toC, cpart, jadd, nadd, Complex.ext_iff]

theorem the_one_ended_score_separates_the_self_adjoint_maps (X : Matrix Ix Ix ℂ) (hX : Xᴴ = X)
    (h : ∀ J : Joint2, wform (toC J) (X *ᵥ toC J) = 0) : X = 0 := by
  have symm : ∀ u v : Ix → ℂ, wform u (X *ᵥ v) = wform v (X *ᵥ u) := fun u v => by
    rw [wform_comm, the_adjoint_for_the_weight_form_is_the_conjugate_transpose, hX]
  refine the_two_ended_score_separates_maps_of_the_joint X fun J J' => ?_
  have h1 := h (jadd J' J)
  rw [toC_jadd, mulVec_add, wform_add_left, wform_add_right, wform_add_right, h J, h J',
    symm (toC J) (toC J')] at h1
  linarith

theorem the_one_ended_score_sees_nothing_of_the_common_quarter_turn (u : Ix → ℂ) :
    wform u (quarterM *ᵥ u) = 0 := by
  simp [wform, quarterM, smul_mulVec, one_mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.mul_re]
  ring

theorem the_common_quarter_turn_is_not_nought : quarterM ≠ 0 := by
  intro h
  have := congrFun (congrFun h (0, 0)) (0, 0)
  simp [quarterM] at this

theorem a_map_scores_nought_for_every_held_joint_exactly_when_it_is_skew (X : Matrix Ix Ix ℂ) :
    (∀ J : Joint2, wform (toC J) (X *ᵥ toC J) = 0) ↔ Xᴴ = -X := by
  constructor
  · intro h
    have hH : (X + Xᴴ)ᴴ = X + Xᴴ := by rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    have h0 := the_one_ended_score_separates_the_self_adjoint_maps (X + Xᴴ) hH fun J => by
      rw [add_mulVec, wform_add_right, h J, ← the_adjoint_for_the_weight_form_is_the_conjugate_transpose,
        wform_comm, h J, add_zero]
    exact eq_neg_of_add_eq_zero_right h0
  · intro hX J
    have e : wform (toC J) (X *ᵥ toC J) = - wform (toC J) (X *ᵥ toC J) := by
      conv_lhs => rw [wform_comm, the_adjoint_for_the_weight_form_is_the_conjugate_transpose, hX, neg_mulVec,
        show -(X *ᵥ toC J) = (-1 : ℝ) • (X *ᵥ toC J) by simp, wform_smul_right]
      ring
    linarith

/-! B. Clauses 9 and 11 on a joint with K1's ruled score read on pairs, as one theorem. -/

theorem with_k1_on_pairs_each_ways_two_makings_add_to_the_whole_and_each_is_order_sound
    (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ) (heps : 0 ≤ eps) (hS : APFSib.Score.Symm8 G)
    (hJ : APFSib.Score.KeptByTheCommonQuarterTurn8 G) (hK : APFSib.Score.K1OnPairs8 G eps) (J : Joint2) :
    (APFSib.Score.form8 G (gainFirst true J) (gainFirst true J) +
        APFSib.Score.form8 G (gainFirst false J) (gainFirst false J) = APFSib.Score.form8 G J J) ∧
      (APFSib.Score.form8 G (gainSecond true J) (gainSecond true J) +
        APFSib.Score.form8 G (gainSecond false J) (gainSecond false J) = APFSib.Score.form8 G J J) ∧
      (∀ s, 0 ≤ APFSib.Score.form8 G (gainFirst s J) (gainFirst s J) ∧
        APFSib.Score.form8 G (gainFirst s J) (gainFirst s J) ≤ APFSib.Score.form8 G J J) ∧
      (∀ s, 0 ≤ APFSib.Score.form8 G (gainSecond s J) (gainSecond s J) ∧
        APFSib.Score.form8 G (gainSecond s J) (gainSecond s J) ≤ APFSib.Score.form8 G J J) := by
  obtain ⟨hA, hU⟩ := APFSib.Score.k1_on_pairs_holds_the_corners_apart G eps hK
  exact APFSib.Score.on_a_joint_each_ways_two_makings_add_to_the_whole_and_each_is_order_sound G _ hS hJ hA hU
    (by linarith) J

/-! C. K4's clauses 25 to 28 at a place. -/

theorem the_two_ways_maps_commute (A B : Matrix (Fin 2) (Fin 2) ℂ) : Commute (firstM A) (secondM B) := by
  show _ = _
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [firstM, secondM, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp [mul_ite, mul_comm]

theorem the_two_ways_share_one_quarter_turn :
    firstM (I • 1) = quarterM ∧ secondM (I • 1) = quarterM := by
  rw [firstM_smul, firstM_one, secondM_smul, secondM_one]; exact ⟨rfl, rfl⟩

theorem every_map_of_the_joint_is_a_sum_of_products_of_a_map_of_each_way (M : Matrix Ix Ix ℂ) :
    M = ∑ i : Ix, ∑ j : Ix, firstM (single i.1 j.1 (M i j)) * secondM (single i.2 j.2 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i.1 j.1 (M i j) = M i j • single i.1 j.1 (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one],
    firstM_smul, smul_mul_assoc, ← unit_eq, smul_single, smul_eq_mul, mul_one]


/-! D. K5's clauses 29, 31 and 32 at a place, the second way read as the reference. -/

theorem a_map_of_the_first_way_on_the_joint_with_a_reference_is_its_own_matrix (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ a b : Fin 2, (firstM X *ᵥ toC choiJoint) (a, b) = X a b := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [firstM, choiJoint, toC, cpart, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply] <;> simp [Complex.ext_iff]

theorem a_map_of_the_first_way_is_fixed_by_what_it_does_to_the_joint_with_a_reference
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) (h : firstM X *ᵥ toC choiJoint = firstM Y *ᵥ toC choiJoint) : X = Y := by
  ext a b
  rw [← a_map_of_the_first_way_on_the_joint_with_a_reference_is_its_own_matrix X a b,
    ← a_map_of_the_first_way_on_the_joint_with_a_reference_is_its_own_matrix Y a b, h]

theorem any_map_keeps_a_positive_map_positive_when_applied_on_both_sides (K ρ : Matrix Ix Ix ℂ)
    (hρ : ∀ u : Ix → ℂ, 0 ≤ wform u (ρ *ᵥ u)) : ∀ u : Ix → ℂ, 0 ≤ wform u ((K * ρ * Kᴴ) *ᵥ u) := by
  intro u
  have e := the_adjoint_for_the_weight_form_is_the_conjugate_transpose Kᴴ u (ρ *ᵥ (Kᴴ *ᵥ u))
  rw [conjTranspose_conjTranspose] at e
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← e]
  exact hρ _

theorem each_fragment_on_one_way_with_the_other_left_alone_keeps_positive_maps_of_the_joint_positive
    {g h : Ctx} (f : Fr g h) (ρ : Matrix Ix Ix ℂ) (hρ : ∀ u : Ix → ℂ, 0 ≤ wform u (ρ *ᵥ u)) :
    ∀ u : Ix → ℂ, 0 ≤ wform u ((fragM f * ρ * (fragM f)ᴴ) *ᵥ u) :=
  any_map_keeps_a_positive_map_positive_when_applied_on_both_sides _ ρ hρ

theorem a_ways_two_makings_account_for_the_whole (w : Bool) :
    (makingM w true)ᴴ * makingM w true + (makingM w false)ᴴ * makingM w false = 1 := by
  rw [a_making_is_its_own_adjoint, a_making_is_its_own_adjoint, a_making_is_idempotent, a_making_is_idempotent,
    a_ways_two_makings_add_to_the_identity]

theorem a_turn_onto_the_next_axis_accounts_for_twice_the_whole :
    (firstM relayM)ᴴ * firstM relayM = (2 : ℂ) • 1 ∧ (secondM relayM)ᴴ * secondM relayM = (2 : ℂ) • 1 := by
  have r : relayMᴴ * relayM = (2 : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [relayM, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.ext_iff] <;> norm_num
  exact ⟨by rw [firstM_conjTranspose, ← firstM_mul, r, firstM_smul, firstM_one],
    by rw [secondM_conjTranspose, ← secondM_mul, r, secondM_smul, secondM_one]⟩

end APFSib.Place
