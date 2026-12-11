/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_under_the_tube_form_clauses_9_11_and_30_to_32_at_every_place_and_every_two_places_and_clause_22_the_observable_action_is_faithful_up_to_a_common_factor
title: Under the tube form, at every place and every two places: a way's two makings, after any word, account for its whole weight, and each leaves between nought and it (clauses 9, 11 and 32); a map of one way extends to the joint by the identity on the other, and every action applied on both sides keeps a positive map of the joint positive (clauses 30 and 31); and two invertible maps act alike on every observable exactly when they are a common factor apart, which multiplies every record weight by one number (clause 22)
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 18:53 Pacific: "Lets pivot to buttoning these up - can you
 formalize this plan with the sib and get to work?" Amendment D to THE ONE PLAN (18:58), item D1. Paper 5
 Supplement v7.33, lines 2742 to 2794 (the clauses), as split in Sib's round-1 page and checklist. Sib's K2 file at
 a place (the makings; the adjoint for the weight form) and her clause 8 file (K4 and K5 at a place), and pass 258
 (generation at every place from the world's own words), used as they stand.
status: Theorems about the SUPPLIED world of record under the tube form and the maps of a joint. Nothing is derived
 from the inputs. Families of three or more ways are not typed. Clause 29's Choi corner is not typed beyond row 66.
statement: in words.
 1. Clause 9. A way's two makings add to the identity, the sure test, and each is a self-adjoint idempotent.
 2. At every place, and at every two places, each word of a way read by that way's making is among the world's
    actions there.
 3. Clauses 11 and 32. After any map of the joint, a way's two makings leave weights that add to the map's whole
    weight, and each lies between nought and it.
 4. Clause 30. A map of one way extends to the joint by the identity on the other: its entries are the way's
    entries times the identity's. The extension keeps the identity, products and adjoints, and a map of the first
    way commutes with a map of the second.
 5. Clause 31. Every map of the joint applied on both sides keeps a positive map of the joint positive.
 6. At every place and at every two places the world's words generate every complex map of the joint (pass 258).
 7. Clause 22. Two invertible maps of the joint act alike on every self-adjoint map, by conjugation, exactly when
    one is a nonzero complex multiple of the other. A common factor multiplies every record weight by one number,
    and between two isometries of the weight form it is a phase.
 8. The theorem of the file joins 1 to 7.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, K3, K4 or K5, or any of their clauses, is discharged. Whether these are clauses 9,
 11, 22 and 30 to 32 as Paper 5 states them is the author's reading; the physical identification of clause 10 is not
 touched. Nothing here says a weight, a state, a share or a ratio is a probability.
-/
import Theorems.Thm_APFOne_under_the_tube_form_the_common_quarter_turn_comes_from_six_ticks_read_back_to_either_side_so_clauses_4_and_21_hold_from_the_worlds_own_words
import Theorems.Thm_APFSib_K2_clause_8_at_a_place_the_two_ended_score_separates_every_map_the_one_ended_score_exactly_the_self_adjoint_ones_with_K4_and_K5_at_a_place

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid Matrix Complex APFSib.Place APFOne.TubeJoint APFOne.TubeWords

namespace APFOne.Buttons

/-! A. Clauses 9, 11 and 32. -/

theorem a_making_read_on_both_sides (w s : Bool) (x : Ix → ℂ) :
    wform (makingM w s *ᵥ x) (makingM w s *ᵥ x) = wform x (makingM w s *ᵥ x) := by
  rw [the_adjoint_for_the_weight_form_is_the_conjugate_transpose, a_making_is_its_own_adjoint, mulVec_mulVec,
    a_making_is_idempotent]

theorem a_ways_two_makings_after_any_map_account_for_its_whole_weight (w : Bool) (W : Matrix Ix Ix ℂ)
    (x : Ix → ℂ) :
    wform ((makingM w true * W) *ᵥ x) ((makingM w true * W) *ᵥ x) +
      wform ((makingM w false * W) *ᵥ x) ((makingM w false * W) *ᵥ x) = wform (W *ᵥ x) (W *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, a_making_read_on_both_sides, a_making_read_on_both_sides,
    ← wform_add_right, ← add_mulVec, a_ways_two_makings_add_to_the_identity, one_mulVec]

theorem after_any_map_each_making_leaves_between_nought_and_its_whole_weight (w s : Bool) (W : Matrix Ix Ix ℂ)
    (x : Ix → ℂ) :
    0 ≤ wform ((makingM w s * W) *ᵥ x) ((makingM w s * W) *ᵥ x) ∧
      wform ((makingM w s * W) *ᵥ x) ((makingM w s * W) *ᵥ x) ≤ wform (W *ᵥ x) (W *ᵥ x) := by
  have h := a_ways_two_makings_after_any_map_account_for_its_whole_weight w W x
  have h0 := the_weight_form_of_a_thing_with_itself_is_never_below_nought ((makingM w true * W) *ᵥ x)
  have h1 := the_weight_form_of_a_thing_with_itself_is_never_below_nought ((makingM w false * W) *ᵥ x)
  cases s
  · exact ⟨h1, by linarith⟩
  · exact ⟨h0, by linarith⟩

theorem the_sure_test_and_the_makings (w : Bool) :
    makingM w true + makingM w false = 1 ∧
      ∀ s, (makingM w s)ᴴ = makingM w s ∧ makingM w s * makingM w s = makingM w s :=
  ⟨a_ways_two_makings_add_to_the_identity w, fun s => ⟨a_making_is_its_own_adjoint w s, a_making_is_idempotent w s⟩⟩

theorem under_the_tube_form_at_every_place_each_words_completed_readings_are_actions_there (p : V3) (s : Bool) :
    makingM true s * firstM (sixMat p) ∈ atAPlaceTubeWords p ∧
      makingM false s * secondM (sixMat p) ∈ atAPlaceTubeWords p ∧
      makingM true s * firstM (partMat p) ∈ atAPlaceTubeWords p ∧
      makingM false s * secondM (partMat p) ∈ atAPlaceTubeWords p :=
  ⟨Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)), Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, rfl⟩))))⟩

theorem under_the_tube_form_at_every_two_places_each_words_completed_readings_are_actions_there (p q : V3)
    (s : Bool) :
    makingM true s * firstM (sixMat p) ∈ atTwoPlacesWords p q ∧
      makingM false s * secondM (sixMat q) ∈ atTwoPlacesWords p q ∧
      makingM true s * firstM (partMat p) ∈ atTwoPlacesWords p q ∧
      makingM false s * secondM (partMat q) ∈ atTwoPlacesWords p q :=
  ⟨Or.inr (Or.inl ⟨s, rfl⟩), Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)), Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr ⟨s, rfl⟩)))⟩

/-! B. Clauses 30 and 31. -/

theorem a_map_of_one_way_extends_to_the_joint_by_the_identity_on_the_other (A : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Ix) :
    firstM A i j = A i.1 j.1 * (if i.2 = j.2 then 1 else 0) ∧
      secondM A i j = (if i.1 = j.1 then 1 else 0) * A i.2 j.2 := by
  simp [firstM, secondM, Matrix.one_apply]

theorem the_extension_keeps_the_identity_products_and_adjoints (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    firstM 1 = 1 ∧ secondM 1 = 1 ∧ firstM (A * B) = firstM A * firstM B ∧
      secondM (A * B) = secondM A * secondM B ∧ (firstM A)ᴴ = firstM Aᴴ ∧ (secondM A)ᴴ = secondM Aᴴ ∧
      Commute (firstM A) (secondM B) :=
  ⟨firstM_one, secondM_one, firstM_mul A B, secondM_mul A B, firstM_conjTranspose A, secondM_conjTranspose A,
    the_two_ways_maps_commute A B⟩

theorem every_action_applied_on_both_sides_keeps_a_positive_map_of_the_joint_positive (M ρ : Matrix Ix Ix ℂ)
    (hρ : ∀ u : Ix → ℂ, 0 ≤ wform u (ρ *ᵥ u)) : ∀ u : Ix → ℂ, 0 ≤ wform u ((M * ρ * Mᴴ) *ᵥ u) :=
  any_map_keeps_a_positive_map_positive_when_applied_on_both_sides M ρ hρ

/-! C. Clause 22. -/

theorem a_unit_off_the_diagonal_from_two_self_adjoint_maps (N : Matrix Ix Ix ℂ) :
    ((1 / 2 : ℂ) • (N + Nᴴ))ᴴ = (1 / 2 : ℂ) • (N + Nᴴ) ∧ ((-(I / 2)) • (N - Nᴴ))ᴴ = (-(I / 2)) • (N - Nᴴ) ∧
      N = (1 / 2 : ℂ) • (N + Nᴴ) + I • ((-(I / 2)) • (N - Nᴴ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    congr 1
    simp
  · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    rw [show (Nᴴ - N) = (-1 : ℂ) • (N - Nᴴ) by rw [neg_one_smul, neg_sub], smul_smul]
    congr 1
    simp [Complex.ext_iff]
    norm_num
  · rw [smul_smul]
    rw [show I * -(I / 2) = (1 / 2 : ℂ) by rw [mul_neg, ← mul_div_assoc, I_mul_I]; ring]
    rw [← smul_add]
    rw [show N + Nᴴ + (N - Nᴴ) = (2 : ℂ) • N by rw [two_smul]; abel, smul_smul]
    norm_num

theorem what_commutes_with_every_self_adjoint_map_is_a_complex_multiple_of_the_identity (M : Matrix Ix Ix ℂ)
    (h : ∀ H : Matrix Ix Ix ℂ, Hᴴ = H → Commute M H) : ∃ c : ℂ, M = c • 1 := by
  have hall : ∀ N : Matrix Ix Ix ℂ, Commute M N := by
    intro N
    obtain ⟨h1, h2, e⟩ := a_unit_off_the_diagonal_from_two_self_adjoint_maps N
    rw [e]
    exact (h _ h1).add_right ((h _ h2).smul_right I)
  obtain ⟨z, hz⟩ := mem_range_scalar_of_commute_single (M := M) fun i j _ => (hall _).symm
  exact ⟨z, by rw [← hz]; ext i j; simp [Matrix.one_apply, Matrix.diagonal]⟩

theorem two_invertible_maps_act_alike_on_every_observable_exactly_when_a_common_factor_apart
    (W W' V V' : Matrix Ix Ix ℂ) (hW : W' * W = 1) (hW' : W * W' = 1) (hV : V' * V = 1) (hV' : V * V' = 1) :
    (∀ H : Matrix Ix Ix ℂ, Hᴴ = H → W * H * W' = V * H * V') ↔ ∃ c : ℂ, c ≠ 0 ∧ W = c • V := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := what_commutes_with_every_self_adjoint_map_is_a_complex_multiple_of_the_identity (V' * W)
      (fun H hH => by
        show V' * W * H = H * (V' * W)
        have e1 : W * H = W * H * W' * W := by
          rw [Matrix.mul_assoc (W * H), hW, Matrix.mul_one]
        rw [Matrix.mul_assoc, e1, h H hH, Matrix.mul_assoc V, Matrix.mul_assoc V, ← Matrix.mul_assoc V',
          hV, Matrix.one_mul, Matrix.mul_assoc])
    have hWc : W = c • V := by
      calc W = V * (V' * W) := by rw [← Matrix.mul_assoc, hV', Matrix.one_mul]
        _ = c • V := by rw [hc, Matrix.mul_smul, Matrix.mul_one]
    refine ⟨c, fun h0 => ?_, hWc⟩
    rw [hWc, h0, zero_smul, Matrix.mul_zero] at hW
    have := congrFun (congrFun hW (0, 0)) (0, 0)
    simp at this
  · rintro ⟨c, hc, rfl⟩ H _
    have hinv : W' = c⁻¹ • V' := by
      have hcv : (c • V) * (c⁻¹ • V') = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hV']
      calc W' = W' * ((c • V) * (c⁻¹ • V')) := by rw [hcv, Matrix.mul_one]
        _ = c⁻¹ • V' := by rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
    rw [hinv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem a_common_factor_multiplies_every_record_weight_by_one_number (c : ℂ) (W : Matrix Ix Ix ℂ)
    (x : Ix → ℂ) (i : Ix) : normSq (((c • W) *ᵥ x) i) = normSq c * normSq ((W *ᵥ x) i) := by
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul]

theorem between_two_isometries_of_the_weight_form_a_common_factor_is_a_phase (V : Matrix Ix Ix ℂ) (c : ℂ)
    (hV : Vᴴ * V = 1) (hW : (c • V)ᴴ * (c • V) = 1) : normSq c = 1 := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hV, smul_smul] at hW
  have e := congrFun (congrFun hW (0, 0)) (0, 0)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
  have := congrArg Complex.re e
  simpa [Complex.mul_re, Complex.normSq_apply, mul_comm] using this

/-! D. The theorem of the file. -/

theorem under_the_tube_form_clauses_9_11_and_30_to_32_at_every_place_and_every_two_places_and_clause_22 :
    (∀ w : Bool, makingM w true + makingM w false = 1 ∧
      ∀ s, (makingM w s)ᴴ = makingM w s ∧ makingM w s * makingM w s = makingM w s) ∧
    (∀ (p : V3) (s : Bool), makingM true s * firstM (sixMat p) ∈ atAPlaceTubeWords p ∧
      makingM false s * secondM (sixMat p) ∈ atAPlaceTubeWords p ∧
      makingM true s * firstM (partMat p) ∈ atAPlaceTubeWords p ∧
      makingM false s * secondM (partMat p) ∈ atAPlaceTubeWords p) ∧
    (∀ (p q : V3) (s : Bool), makingM true s * firstM (sixMat p) ∈ atTwoPlacesWords p q ∧
      makingM false s * secondM (sixMat q) ∈ atTwoPlacesWords p q ∧
      makingM true s * firstM (partMat p) ∈ atTwoPlacesWords p q ∧
      makingM false s * secondM (partMat q) ∈ atTwoPlacesWords p q) ∧
    (∀ (w : Bool) (W : Matrix Ix Ix ℂ) (x : Ix → ℂ),
      wform ((makingM w true * W) *ᵥ x) ((makingM w true * W) *ᵥ x) +
        wform ((makingM w false * W) *ᵥ x) ((makingM w false * W) *ᵥ x) = wform (W *ᵥ x) (W *ᵥ x)) ∧
    (∀ (w s : Bool) (W : Matrix Ix Ix ℂ) (x : Ix → ℂ),
      0 ≤ wform ((makingM w s * W) *ᵥ x) ((makingM w s * W) *ᵥ x) ∧
        wform ((makingM w s * W) *ᵥ x) ((makingM w s * W) *ᵥ x) ≤ wform (W *ᵥ x) (W *ᵥ x)) ∧
    (∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Ix), firstM A i j = A i.1 j.1 * (if i.2 = j.2 then 1 else 0) ∧
      secondM A i j = (if i.1 = j.1 then 1 else 0) * A i.2 j.2) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) ℂ, firstM 1 = 1 ∧ secondM 1 = 1 ∧ firstM (A * B) = firstM A * firstM B ∧
      secondM (A * B) = secondM A * secondM B ∧ (firstM A)ᴴ = firstM Aᴴ ∧ (secondM A)ᴴ = secondM Aᴴ ∧
      Commute (firstM A) (secondM B)) ∧
    (∀ M ρ : Matrix Ix Ix ℂ, (∀ u : Ix → ℂ, 0 ≤ wform u (ρ *ᵥ u)) →
      ∀ u : Ix → ℂ, 0 ≤ wform u ((M * ρ * Mᴴ) *ᵥ u)) ∧
    (∀ p : V3, Algebra.adjoin ℝ (atAPlaceTubeWords p) = ⊤) ∧
    (∀ p q : V3, Algebra.adjoin ℝ (atTwoPlacesWords p q) = ⊤) ∧
    (∀ W W' V V' : Matrix Ix Ix ℂ, W' * W = 1 → W * W' = 1 → V' * V = 1 → V * V' = 1 →
      ((∀ H : Matrix Ix Ix ℂ, Hᴴ = H → W * H * W' = V * H * V') ↔ ∃ c : ℂ, c ≠ 0 ∧ W = c • V)) ∧
    (∀ (c : ℂ) (W : Matrix Ix Ix ℂ) (x : Ix → ℂ) (i : Ix),
      normSq (((c • W) *ᵥ x) i) = normSq c * normSq ((W *ᵥ x) i)) ∧
    (∀ (V : Matrix Ix Ix ℂ) (c : ℂ), Vᴴ * V = 1 → (c • V)ᴴ * (c • V) = 1 → normSq c = 1) :=
  ⟨the_sure_test_and_the_makings,
    under_the_tube_form_at_every_place_each_words_completed_readings_are_actions_there,
    under_the_tube_form_at_every_two_places_each_words_completed_readings_are_actions_there,
    a_ways_two_makings_after_any_map_account_for_its_whole_weight,
    after_any_map_each_making_leaves_between_nought_and_its_whole_weight,
    a_map_of_one_way_extends_to_the_joint_by_the_identity_on_the_other,
    the_extension_keeps_the_identity_products_and_adjoints,
    every_action_applied_on_both_sides_keeps_a_positive_map_of_the_joint_positive,
    fun p => under_the_tube_form_at_every_place_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn p,
    fun p q =>
      under_the_tube_form_at_every_two_places_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn p q,
    fun W W' V V' h1 h2 h3 h4 =>
      two_invertible_maps_act_alike_on_every_observable_exactly_when_a_common_factor_apart W W' V V' h1 h2 h3 h4,
    a_common_factor_multiplies_every_record_weight_by_one_number,
    fun V c h1 h2 => between_two_isometries_of_the_weight_form_a_common_factor_is_a_phase V c h1 h2⟩

end APFOne.Buttons
