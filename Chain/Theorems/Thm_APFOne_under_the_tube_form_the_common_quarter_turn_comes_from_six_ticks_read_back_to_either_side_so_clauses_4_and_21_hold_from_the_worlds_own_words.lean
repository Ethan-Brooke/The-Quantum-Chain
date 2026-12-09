/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_under_the_tube_form_the_common_quarter_turn_comes_from_six_ticks_read_back_to_either_side_so_clauses_4_and_21_hold_from_the_worlds_own_words
title: Under the tube form, at every place, six ticks read back to either side by the first way's making multiply that side by a complex number that is not real; so the common quarter turn is a real combination of the world's own words read by makings, and with it left off the list the actions at every place and at every two places still generate every complex map of the joint, with the quarter turn central there
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 18:27 Pacific: "Proceed". Sib's clause 21 note of 18:05, which names
 leaving the quarter turn off the list at the tube form as pass 251's open item. Pass 247 (the same at the single
 link, there from the cross reads of six ticks); pass 251 (generation and the commutant at every place); pass 254
 (the same at two places); Sib's clause 21 file (from_generation), used as they stand.
status: Theorems about the SUPPLIED world of record under the tube form and the maps of a joint. Nothing is derived
 from the inputs. Families of three or more ways are not typed.
statement: in words.
 1. A matrix read from a side back to the same side is its entry there times that side's making. At every place,
    both diagonal entries of the six ticks' matrix have an imaginary part that is not nought.
 2. So i times the identity on a way's two parts is a real combination of the six ticks read back to each side and
    of the makings; and the common quarter turn of the joint, which is the first way's, lies in the real algebra of
    the world's words read by makings, at every place and at every two places.
 3. So with the common quarter turn left off the list, the actions at every place, and at every two places,
    generate every complex map of the joint; what commutes with them all is a plus b times the quarter turn.
 4. With Sib's clause 21: the quarter turn is central in that algebra, which is the complex matrices of the joint.
 5. The theorem of the file joins 1 to 4.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2 or K3, or any of their clauses, is discharged. At the tube form the six ticks'
 cross entries are nought on one side, so pass 247's cross route does not carry over; the reads back to the same
 side do. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheWorldsWordsAtAPlaceAndAtTwoPlacesUnderTheTubeFormWithTheCommonQuarterTurnLeftOut
import Theorems.Thm_APFOne_R4_under_the_tube_form_at_every_two_places_the_joints_sixteen_record_weights_are_the_single_links_clause_7a_holds_and_K4_and_K5_hold
import Theorems.Thm_APFSib_clause_21_by_math_under_the_tube_form_the_actions_generate_every_complex_map_so_the_quarter_turn_is_central_and_the_algebra_is_one_complex_block_with_no_import_needed

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm
  APFOne.TubeJoint

namespace APFOne.TubeWords

theorem side_F_side_same (F : Matrix (Fin 2) (Fin 2) ℂ) (s : Bool) :
    sideM s * F * sideM s = F (ix s) (ix s) • sideM s := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [sideM, ix, Matrix.mul_apply, single]

theorem at_every_place_six_ticks_read_back_to_either_side_turn_it (p : V3) :
    (sixMat p 0 0).im ≠ 0 ∧ (sixMat p 1 1).im ≠ 0 := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    simp [sixMat, byClass, hx, hy, F00, F10, F01, F11]

theorem i_times_one_from_the_two_reads_back (F : Matrix (Fin 2) (Fin 2) ℂ) (h0 : (F 0 0).im ≠ 0)
    (h1 : (F 1 1).im ≠ 0) :
    I • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (((F 0 0).im)⁻¹ : ℝ) • (sideM true * F * sideM true - ((F 0 0).re : ℝ) • sideM true) +
        (((F 1 1).im)⁻¹ : ℝ) • (sideM false * F * sideM false - ((F 1 1).re : ℝ) • sideM false) := by
  rw [side_F_side_same, side_F_side_same]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sideM, ix, single, Complex.ext_iff, h0, h1]

theorem firstM_rsmul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : firstM (r • A) = r • firstM A := by
  ext i j
  simp [firstM, Matrix.smul_apply, mul_assoc]

theorem secondM_rsmul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : secondM (r • A) = r • secondM A := by
  ext i j
  simp [secondM, Matrix.smul_apply, mul_left_comm]

theorem quarter_mem_words (p : V3) : quarterM ∈ Algebra.adjoin ℝ (atAPlaceTubeWords p) := by
  obtain ⟨h0, h1⟩ := at_every_place_six_ticks_read_back_to_either_side_turn_it p
  have hm : ∀ s, makingM true s ∈ Algebra.adjoin ℝ (atAPlaceTubeWords p) :=
    fun s => Algebra.subset_adjoin (Or.inl ⟨true, s, rfl⟩)
  have hw : ∀ s, makingM true s * firstM (sixMat p) ∈ Algebra.adjoin ℝ (atAPlaceTubeWords p) :=
    fun s => Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)))
  have e : quarterM = (((sixMat p 0 0).im)⁻¹ : ℝ) • (makingM true true * firstM (sixMat p) * makingM true true -
        ((sixMat p 0 0).re : ℝ) • makingM true true) +
      (((sixMat p 1 1).im)⁻¹ : ℝ) • (makingM true false * firstM (sixMat p) * makingM true false -
        ((sixMat p 1 1).re : ℝ) • makingM true false) := by
    rw [← (the_two_ways_share_one_quarter_turn).1, i_times_one_from_the_two_reads_back _ h0 h1]
    simp only [makingM, firstM_add, ← firstM_mul, firstM_sub, firstM_rsmul]
  rw [e]
  refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hw true) (hm true))
    (Subalgebra.smul_mem _ (hm true) _)) _) (Subalgebra.smul_mem _ (Subalgebra.sub_mem _
    (Subalgebra.mul_mem _ (hw false) (hm false)) (Subalgebra.smul_mem _ (hm false) _)) _)

theorem under_the_tube_form_at_every_place_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn
    (p : V3) : Algebra.adjoin ℝ (atAPlaceTubeWords p) = ⊤ := by
  rw [eq_top_iff,
    ← under_the_tube_form_at_every_place_the_one_worlds_actions_there_generate_every_complex_map_of_the_joint p]
  refine Algebra.adjoin_le fun M hM => ?_
  rcases hM with h | h | h | h | h | h | h
  · exact Algebra.subset_adjoin (Or.inl h)
  · exact Algebra.subset_adjoin (Or.inr (Or.inl h))
  · rw [h]; exact quarter_mem_words p
  · exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl h)))
  · exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem under_the_tube_form_at_every_place_what_commutes_with_every_word_there_is_a_plus_b_times_the_quarter_turn
    (p : V3) (M : Matrix Ix Ix ℂ) (hM : ∀ N ∈ atAPlaceTubeWords p, Commute N M) :
    ∃ a b : ℝ, M = a • 1 + b • quarterM := by
  have hall : ∀ N ∈ Algebra.adjoin ℝ (atAPlaceTubeWords p), Commute N M := by
    intro N hN
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hN (fun x hx => (hM x hx).symm)).symm
  refine what_commutes_with_every_fragment_is_a_complex_multiple_of_the_identity M (fun N _ => hall N ?_)
  rw [under_the_tube_form_at_every_place_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn]
  trivial

theorem quarter_mem_words2 (p q : V3) : quarterM ∈ Algebra.adjoin ℝ (atTwoPlacesWords p q) := by
  obtain ⟨h0, h1⟩ := at_every_place_six_ticks_read_back_to_either_side_turn_it p
  have hm : ∀ s, makingM true s ∈ Algebra.adjoin ℝ (atTwoPlacesWords p q) :=
    fun s => Algebra.subset_adjoin (Or.inl ⟨true, s, rfl⟩)
  have hw : ∀ s, makingM true s * firstM (sixMat p) ∈ Algebra.adjoin ℝ (atTwoPlacesWords p q) :=
    fun s => Algebra.subset_adjoin (Or.inr (Or.inl ⟨s, rfl⟩))
  have e : quarterM = (((sixMat p 0 0).im)⁻¹ : ℝ) • (makingM true true * firstM (sixMat p) * makingM true true -
        ((sixMat p 0 0).re : ℝ) • makingM true true) +
      (((sixMat p 1 1).im)⁻¹ : ℝ) • (makingM true false * firstM (sixMat p) * makingM true false -
        ((sixMat p 1 1).re : ℝ) • makingM true false) := by
    rw [← (the_two_ways_share_one_quarter_turn).1, i_times_one_from_the_two_reads_back _ h0 h1]
    simp only [makingM, firstM_add, ← firstM_mul, firstM_sub, firstM_rsmul]
  rw [e]
  refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hw true) (hm true))
    (Subalgebra.smul_mem _ (hm true) _)) _) (Subalgebra.smul_mem _ (Subalgebra.sub_mem _
    (Subalgebra.mul_mem _ (hw false) (hm false)) (Subalgebra.smul_mem _ (hm false) _)) _)

theorem under_the_tube_form_at_every_two_places_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn
    (p q : V3) : Algebra.adjoin ℝ (atTwoPlacesWords p q) = ⊤ := by
  rw [eq_top_iff,
    ← APFOne.TwoPlaces.under_the_tube_form_at_every_two_places_the_actions_there_generate_every_complex_map_of_the_joint p q]
  refine Algebra.adjoin_le fun M hM => ?_
  rcases hM with h | h | h | h | h | h
  · exact Algebra.subset_adjoin (Or.inl h)
  · rw [h]; exact quarter_mem_words2 p q
  · exact Algebra.subset_adjoin (Or.inr (Or.inl h))
  · exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl h)))
  · exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem under_the_tube_form_at_every_two_places_what_commutes_with_every_word_there_is_a_plus_b_times_the_quarter_turn
    (p q : V3) (M : Matrix Ix Ix ℂ) (hM : ∀ N ∈ atTwoPlacesWords p q, Commute N M) :
    ∃ a b : ℝ, M = a • 1 + b • quarterM := by
  have hall : ∀ N ∈ Algebra.adjoin ℝ (atTwoPlacesWords p q), Commute N M := by
    intro N hN
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hN (fun x hx => (hM x hx).symm)).symm
  refine what_commutes_with_every_fragment_is_a_complex_multiple_of_the_identity M (fun N _ => hall N ?_)
  rw [under_the_tube_form_at_every_two_places_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn]
  trivial

/-- The theorem of the file: with the common quarter turn left off the list, the world's own words read by
makings still give it, at every place and at every two places, so clauses 4 and 21 hold from the words alone. -/
theorem under_the_tube_form_clauses_4_and_21_hold_from_the_worlds_own_words_with_no_quarter_turn_among_the_actions :
    (∀ p : V3, (sixMat p 0 0).im ≠ 0 ∧ (sixMat p 1 1).im ≠ 0) ∧
    (∀ p : V3, quarterM ∈ Algebra.adjoin ℝ (atAPlaceTubeWords p) ∧ Algebra.adjoin ℝ (atAPlaceTubeWords p) = ⊤ ∧
      (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ atAPlaceTubeWords p, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
      (∀ M ∈ Algebra.adjoin ℝ (atAPlaceTubeWords p), Commute quarterM M) ∧
      Nonempty (Algebra.adjoin ℝ (atAPlaceTubeWords p) ≃ₐ[ℝ] Matrix Ix Ix ℂ)) ∧
    (∀ p q : V3, quarterM ∈ Algebra.adjoin ℝ (atTwoPlacesWords p q) ∧ Algebra.adjoin ℝ (atTwoPlacesWords p q) = ⊤ ∧
      (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ atTwoPlacesWords p q, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
      (∀ M ∈ Algebra.adjoin ℝ (atTwoPlacesWords p q), Commute quarterM M) ∧
      Nonempty (Algebra.adjoin ℝ (atTwoPlacesWords p q) ≃ₐ[ℝ] Matrix Ix Ix ℂ)) := by
  refine ⟨at_every_place_six_ticks_read_back_to_either_side_turn_it, fun p => ?_, fun p q => ?_⟩
  · obtain ⟨-, h1, -, -, -, -, h3⟩ := APFSib.Clause21.from_generation _
      (under_the_tube_form_at_every_place_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn p)
      (quarter_mem_words p)
      (under_the_tube_form_at_every_place_what_commutes_with_every_word_there_is_a_plus_b_times_the_quarter_turn p)
    exact ⟨quarter_mem_words p,
      under_the_tube_form_at_every_place_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn p,
      under_the_tube_form_at_every_place_what_commutes_with_every_word_there_is_a_plus_b_times_the_quarter_turn p, h1, h3⟩
  · obtain ⟨-, h1, -, -, -, -, h3⟩ := APFSib.Clause21.from_generation _
      (under_the_tube_form_at_every_two_places_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn p q)
      (quarter_mem_words2 p q)
      (under_the_tube_form_at_every_two_places_what_commutes_with_every_word_there_is_a_plus_b_times_the_quarter_turn p q)
    exact ⟨quarter_mem_words2 p q,
      under_the_tube_form_at_every_two_places_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn p q,
      under_the_tube_form_at_every_two_places_what_commutes_with_every_word_there_is_a_plus_b_times_the_quarter_turn p q, h1, h3⟩

end APFOne.TubeWords
