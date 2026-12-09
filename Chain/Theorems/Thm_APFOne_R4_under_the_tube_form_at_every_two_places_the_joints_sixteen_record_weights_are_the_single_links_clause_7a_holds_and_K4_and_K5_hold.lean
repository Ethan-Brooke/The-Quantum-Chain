/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_R4_under_the_tube_form_at_every_two_places_the_joints_sixteen_record_weights_are_the_single_links_clause_7a_holds_and_K4_and_K5_hold
title: R4 in the world of record. Under the tube form, with the first way at any place p and the second at any place q, both ways' words act on the joint at (p, q) by their places' matrices; the sixteen record weights there are the single link's at the origin and tell held joints apart up to a complex multiple; the actions there generate every complex map of the joint; and K4's and K5's clauses hold there
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 17:24 Pacific: "Proceed". Amendments B and C to THE ONE PLAN (R4).
 Call 34 (a family read together has the pair of its members' records), read as covering pairs only. Pass 251
 (both ways' words at one place act column by column; the row each context reads at every place is the single
 link's turned; generation at a place). Sib's K2 file at a place and her K4 and K5 at a place (clause 8 file), used
 as they stand.
status: Theorems about the SUPPLIED world of record under the tube form, its supplied fragments, and the maps of a
 joint. Nothing is derived from the inputs. Families of three or more are not typed. The tie, which keeps both
 ways at one place, is not used.
statement: in words.
 1. A first way's word on a joint held with the first way at p and the second at q leaves, with the second way at
    q, what the word leaves column by column, and nought with the second way anywhere else. Both ways' words read
    at (p, q) act there column by column.
 2. So the first way's context word at p and the second way's at q act on the joint at (p, q) by the matrices of
    p's and q's classes, together.
 3. The sixteen record weights at (p, q) are those of the single link at the origin; so they tell held joints
    apart exactly up to a complex multiple (clause 7 (a) at two places).
 4. K4's generating clause and clause 4 at two places: the actions at (p, q) generate every complex map of the
    joint, and what commutes with them all is a plus b times the common quarter turn.
 5. K5 at two places: the first way's context word at p, on the joint with a reference held at q, gives its own
    matrix, so it is fixed by what it does there.
 6. The theorem of the file joins 3 to 5 with K4's commuting, unital and shared-quarter-turn clauses and the sum
    of products, and each way's two makings accounting for the whole (Sib's, at a place).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, K4 or K5, or any of their clauses, is discharged. Nothing here says a weight,
 a state or a share is a probability. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TwoWaysAtTwoPlacesUnderTheTubeFormTheJointsWeightsThereAndTheActionsThere
import Theorems.Thm_APFOne_under_the_tube_form_at_every_place_the_record_weights_of_one_way_and_the_joint_are_the_single_links_so_K2s_clauses_4_6_7a_8_10_and_12_hold_at_every_place
import Theorems.Thm_APFSib_K2_clause_8_at_a_place_the_two_ended_score_separates_every_map_the_one_ended_score_exactly_the_self_adjoint_ones_with_K4_and_K5_at_a_place

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm
  APFOne.TubeJoint

namespace APFOne.TwoPlaces

theorem the_first_ways_word_from_both_ways_at_two_places (L : APFOne.Quarter.LinksQ) (l : List OneStep) (p q : V3)
    (J : APFPaper6.TwoWays.Joint2) (p' q' : V3) :
    runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p' q' =
      if q' = q then APFPaper6.TwoWaysGrid.swapJ (runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p',
        runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p')
      else APFPaper6.TwoWaysGrid.zeroJ := by
  obtain ⟨h1, h2⟩ := columns_of_runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p q J) q'
  by_cases hq : q' = q
  · subst hq
    have c1 : (fun r => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ p q' J r q')).1) =
        onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1 := by
      funext r; by_cases h : r = p <;> simp [APFPaper6.TwoWaysGrid.onlyAtJ, onlyAt, h, APFPaper6.TwoWaysGrid.swapJ,
        APFPaper6.TwoWaysGrid.zeroJ]
    have c2 : (fun r => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ p q' J r q')).2) =
        onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2 := by
      funext r; by_cases h : r = p <;> simp [APFPaper6.TwoWaysGrid.onlyAtJ, onlyAt, h, APFPaper6.TwoWaysGrid.swapJ,
        APFPaper6.TwoWaysGrid.zeroJ]
    rw [c1] at h1; rw [c2] at h2
    rw [if_pos rfl, ← congrFun h1 p', ← congrFun h2 p', Prod.mk.eta, swapJ_swapJ]
  · rw [if_neg hq]
    have z : ∀ r, APFPaper6.TwoWaysGrid.onlyAtJ p q J r q' = APFPaper6.TwoWaysGrid.zeroJ := fun r => by
      simp [APFPaper6.TwoWaysGrid.onlyAtJ, hq]
    have c1 : (fun r => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ p q J r q')).1) =
        fun _ => ⟨0, 0, 0, 0⟩ := by
      funext r; rw [z]; rfl
    have c2 : (fun r => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ p q J r q')).2) =
        fun _ => ⟨0, 0, 0, 0⟩ := by
      funext r; rw [z]; rfl
    rw [c1, runThrough_nought] at h1; rw [c2, runThrough_nought] at h2
    exact swapJ_eq_zeroJ _ (congrFun h1 p') (congrFun h2 p')

theorem both_ways_words_from_both_ways_at_two_places (L : APFOne.Quarter.LinksQ) (l l' : List OneStep) (p q : V3)
    (J : APFPaper6.TwoWays.Joint2) :
    runSecond L l' (runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p q J)) p q =
      (runThrough L l' (onlyAt q (APFPaper6.TwoWaysGrid.swapJ (runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p,
          runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p)).1) q,
        runThrough L l' (onlyAt q (APFPaper6.TwoWaysGrid.swapJ (runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p,
          runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p)).2) q) := by
  obtain ⟨h1, h2⟩ := columns_of_runSecond L l' (runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p q J)) p
  have e1 : (fun r => (runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p r).1) =
      onlyAt q (APFPaper6.TwoWaysGrid.swapJ (runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p,
        runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p)).1 := by
    funext r; rw [the_first_ways_word_from_both_ways_at_two_places]; by_cases hr : r = q <;>
      simp [onlyAt, hr, APFPaper6.TwoWaysGrid.zeroJ]
  have e2 : (fun r => (runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p r).2) =
      onlyAt q (APFPaper6.TwoWaysGrid.swapJ (runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p,
        runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p)).2 := by
    funext r; rw [the_first_ways_word_from_both_ways_at_two_places]; by_cases hr : r = q <;>
      simp [onlyAt, hr, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e1] at h1; rw [e2] at h2
  exact Prod.ext (congrFun h1 q) (congrFun h2 q)

theorem both_ways_contexts_at_two_places_act_by_their_matrices (p q : V3) (c d : Fin 4)
    (J : APFPaper6.TwoWays.Joint2) :
    toC (runSecond tubeFormLinks (wordsAt q d) (runFirst tubeFormLinks (wordsAt p c)
      (APFPaper6.TwoWaysGrid.onlyAtJ p q J)) p q) = (secondM (ctxMatAt q d) * firstM (ctxMatAt p c)) *ᵥ toC J := by
  rw [both_ways_words_from_both_ways_at_two_places,
    APFOne.WithTheLink.toC_second_of (fun v => runThrough tubeFormLinks (wordsAt q d) (onlyAt q v) q) (ctxMatAt q d)
      (at_every_place_under_the_tube_form_each_context_of_one_way_acts_by_its_matrix q d),
    APFOne.WithTheLink.toC_first_of (fun v => runThrough tubeFormLinks (wordsAt p c) (onlyAt p v) p) (ctxMatAt p c)
      (at_every_place_under_the_tube_form_each_context_of_one_way_acts_by_its_matrix p c), Matrix.mulVec_mulVec]

theorem under_the_tube_form_at_every_two_places_the_sixteen_joint_weights_are_those_of_the_single_link_at_the_origin
    (p q : V3) (c d : Fin 4) (J : APFPaper6.TwoWays.Joint2) :
    jointWeightAt2 tubeFormLinks p q c d J =
      APFOne.WithTheLink.jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J := by
  obtain ⟨ωc, hωc, hc⟩ := under_the_tube_form_the_row_each_context_reads_at_every_place_is_the_single_links_turned p c
  obtain ⟨ωd, hωd, hd⟩ := under_the_tube_form_the_row_each_context_reads_at_every_place_is_the_single_links_turned q d
  rw [jointWeightAt2, both_ways_contexts_at_two_places_act_by_their_matrices,
    APFOne.WithTheLink.the_joints_record_weight_is_a_corner_after_the_two_words_matrices,
    APFOne.WithTheLink.cornerVal_eq]
  have e : ((secondM (ctxMatAt q d) * firstM (ctxMatAt p c)) *ᵥ toC J) (ix (ctxSideAt p c), ix (ctxSideAt q d)) =
      (ωc * ωd) * ∑ i, APFOne.WithTheLink.ctxMat c (ix (APFOne.WithTheLink.ctxSide c)) i *
        ∑ j, APFOne.WithTheLink.ctxMat d (ix (APFOne.WithTheLink.ctxSide d)) j * toC J (i, j) := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [APFOne.WithTheLink.the_two_ways_matrices_together, hc, hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, Complex.normSq_mul, Complex.normSq_mul, hωc, hωd, one_mul, one_mul]

theorem under_the_tube_form_at_every_two_places_the_sixteen_record_weights_tell_held_joints_apart_exactly_up_to_a_complex_multiple
    (p q : V3) (J J' : APFPaper6.TwoWays.Joint2) (hJ : toC J ≠ 0) (hJ' : toC J' ≠ 0) :
    (∀ c d, jointWeightAt2 tubeFormLinks p q c d J * (jointWeightAt2 tubeFormLinks p q 0 0 J' +
        jointWeightAt2 tubeFormLinks p q 0 1 J' + jointWeightAt2 tubeFormLinks p q 1 0 J' +
        jointWeightAt2 tubeFormLinks p q 1 1 J') =
      jointWeightAt2 tubeFormLinks p q c d J' * (jointWeightAt2 tubeFormLinks p q 0 0 J +
        jointWeightAt2 tubeFormLinks p q 0 1 J + jointWeightAt2 tubeFormLinks p q 1 0 J +
        jointWeightAt2 tubeFormLinks p q 1 1 J)) ↔
      ∃ κ : ℂ, toC J' = κ • toC J := by
  simp only [under_the_tube_form_at_every_two_places_the_sixteen_joint_weights_are_those_of_the_single_link_at_the_origin]
  exact APFOne.WithTheLink.with_one_link_of_count_one_the_worlds_sixteen_record_weights_tell_held_joints_apart_exactly_up_to_a_complex_multiple
    J J' hJ hJ'

theorem quarter_mem2 (p q : V3) : quarterM ∈ Algebra.adjoin ℝ (atTwoPlaces p q) :=
  Algebra.subset_adjoin (Or.inr (Or.inl rfl))

theorem complex_smul_mem2 (p q : V3) (c : ℂ) {M : Matrix Ix Ix ℂ} (hM : M ∈ Algebra.adjoin ℝ (atTwoPlaces p q)) :
    c • M ∈ Algebra.adjoin ℝ (atTwoPlaces p q) := by
  have e : c • M = c.re • M + c.im • (quarterM * M) := by
    ext i j
    simp [quarterM, Complex.ext_iff]
    ring
  rw [e]
  exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ hM _)
    (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (quarter_mem2 p q) hM) _)

theorem firstP_mem2 (p q : V3) : firstM (partMat p) ∈ Algebra.adjoin ℝ (atTwoPlaces p q) := by
  have e : firstM (partMat p) = makingM true true * firstM (partMat p) + makingM true false * firstM (partMat p) := by
    rw [← add_mul, a_ways_two_makings_add_to_the_identity true, one_mul]
  rw [e]
  exact Subalgebra.add_mem _
    (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨true, rfl⟩))))))
    (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, rfl⟩))))))

theorem secondP_mem2 (p q : V3) : secondM (partMat q) ∈ Algebra.adjoin ℝ (atTwoPlaces p q) := by
  have e : secondM (partMat q) =
      makingM false true * secondM (partMat q) + makingM false false * secondM (partMat q) := by
    rw [← add_mul, a_ways_two_makings_add_to_the_identity false, one_mul]
  rw [e]
  exact Subalgebra.add_mem _
    (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨true, rfl⟩))))))
    (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨false, rfl⟩))))))

theorem first_unit_mem2 (p q : V3) (a c : Fin 2) : firstM (single a c 1) ∈ Algebra.adjoin ℝ (atTwoPlaces p q) := by
  have hP : ∀ s, firstM (sideM s) ∈ Algebra.adjoin ℝ (atTwoPlaces p q) :=
    fun s => Algebra.subset_adjoin (Or.inl ⟨true, s, rfl⟩)
  obtain ⟨h01, h10⟩ := the_partway_words_cross_entries_are_not_nought_at_every_place p
  fin_cases a <;> fin_cases c
  · exact hP true
  · have e : firstM (single 0 1 1) =
        (partMat p 0 1)⁻¹ • (firstM (sideM true) * firstM (partMat p) * firstM (sideM false)) := by
      rw [← firstM_mul, ← firstM_mul, side_P_side_one, ← firstM_smul, smul_smul, inv_mul_cancel₀ h01, one_smul]
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_mem2 p q _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP true) (firstP_mem2 p q)) (hP false))
  · have e : firstM (single 1 0 1) =
        (partMat p 1 0)⁻¹ • (firstM (sideM false) * firstM (partMat p) * firstM (sideM true)) := by
      rw [← firstM_mul, ← firstM_mul, side_P_side_ten, ← firstM_smul, smul_smul, inv_mul_cancel₀ h10, one_smul]
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_mem2 p q _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP false) (firstP_mem2 p q)) (hP true))
  · exact hP false

theorem second_unit_mem2 (p q : V3) (b d : Fin 2) : secondM (single b d 1) ∈ Algebra.adjoin ℝ (atTwoPlaces p q) := by
  have hP : ∀ s, secondM (sideM s) ∈ Algebra.adjoin ℝ (atTwoPlaces p q) :=
    fun s => Algebra.subset_adjoin (Or.inl ⟨false, s, rfl⟩)
  obtain ⟨h01, h10⟩ := the_partway_words_cross_entries_are_not_nought_at_every_place q
  fin_cases b <;> fin_cases d
  · exact hP true
  · have e : secondM (single 0 1 1) =
        (partMat q 0 1)⁻¹ • (secondM (sideM true) * secondM (partMat q) * secondM (sideM false)) := by
      rw [← secondM_mul, ← secondM_mul, side_P_side_one, ← secondM_smul, smul_smul, inv_mul_cancel₀ h01, one_smul]
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_mem2 p q _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP true) (secondP_mem2 p q)) (hP false))
  · have e : secondM (single 1 0 1) =
        (partMat q 1 0)⁻¹ • (secondM (sideM false) * secondM (partMat q) * secondM (sideM true)) := by
      rw [← secondM_mul, ← secondM_mul, side_P_side_ten, ← secondM_smul, smul_smul, inv_mul_cancel₀ h10, one_smul]
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_mem2 p q _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP false) (secondP_mem2 p q)) (hP true))
  · exact hP false

theorem under_the_tube_form_at_every_two_places_the_actions_there_generate_every_complex_map_of_the_joint
    (p q : V3) : Algebra.adjoin ℝ (atTwoPlaces p q) = ⊤ := by
  refine eq_top_iff.2 fun M _ => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
  rw [show single i j (M i j) = M i j • single i j (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one]]
  refine complex_smul_mem2 p q _ ?_
  rw [unit_eq]
  exact Subalgebra.mul_mem _ (first_unit_mem2 p q _ _) (second_unit_mem2 p q _ _)

theorem under_the_tube_form_at_every_two_places_what_commutes_with_every_action_there_is_a_plus_b_times_the_quarter_turn
    (p q : V3) (M : Matrix Ix Ix ℂ) (hM : ∀ N ∈ atTwoPlaces p q, Commute N M) :
    ∃ a b : ℝ, M = a • 1 + b • quarterM := by
  have hall : ∀ N ∈ Algebra.adjoin ℝ (atTwoPlaces p q), Commute N M := by
    intro N hN
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hN (fun x hx => (hM x hx).symm)).symm
  refine what_commutes_with_every_fragment_is_a_complex_multiple_of_the_identity M (fun N _ => hall N ?_)
  rw [under_the_tube_form_at_every_two_places_the_actions_there_generate_every_complex_map_of_the_joint]
  trivial

theorem a_first_ways_context_at_one_place_is_fixed_by_what_it_does_to_the_joint_with_a_reference_at_another
    (p q : V3) (c : Fin 4) :
    toC (runSecond tubeFormLinks (wordsAt q 0) (runFirst tubeFormLinks (wordsAt p c)
      (APFPaper6.TwoWaysGrid.onlyAtJ p q APFPaper6.TwoWays.choiJoint)) p q) =
        firstM (ctxMatAt p c) *ᵥ toC APFPaper6.TwoWays.choiJoint ∧
      ∀ a b : Fin 2, (firstM (ctxMatAt p c) *ᵥ toC APFPaper6.TwoWays.choiJoint) (a, b) = ctxMatAt p c a b := by
  refine ⟨?_, a_map_of_the_first_way_on_the_joint_with_a_reference_is_its_own_matrix _⟩
  rw [both_ways_contexts_at_two_places_act_by_their_matrices]
  have h0 : ctxMatAt q 0 = 1 := rfl
  rw [h0, secondM_one, one_mul]

/-- R4, the theorem of the file: under the tube form, with the first way at p and the second at q, the joint's
sixteen record weights are the single link's at the origin; they tell held joints apart up to a complex
multiple; the actions there generate every complex map of the joint, and what commutes with them all is a plus
b times the common quarter turn; the two ways' maps commute and share one quarter turn, and every map of the
joint is a sum of products of a map of each; and the first way's context words at p are fixed by what they do
to the joint with a reference at q, with each way's two makings accounting for the whole. -/
theorem under_the_tube_form_at_every_two_places_k2s_clause_7a_and_k4_and_k5_for_the_joint (p q : V3) :
    (∀ (c d : Fin 4) (J : APFPaper6.TwoWays.Joint2), jointWeightAt2 tubeFormLinks p q c d J =
      APFOne.WithTheLink.jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J) ∧
    (∀ J J' : APFPaper6.TwoWays.Joint2, toC J ≠ 0 → toC J' ≠ 0 →
      ((∀ c d, jointWeightAt2 tubeFormLinks p q c d J * (jointWeightAt2 tubeFormLinks p q 0 0 J' +
          jointWeightAt2 tubeFormLinks p q 0 1 J' + jointWeightAt2 tubeFormLinks p q 1 0 J' +
          jointWeightAt2 tubeFormLinks p q 1 1 J') =
        jointWeightAt2 tubeFormLinks p q c d J' * (jointWeightAt2 tubeFormLinks p q 0 0 J +
          jointWeightAt2 tubeFormLinks p q 0 1 J + jointWeightAt2 tubeFormLinks p q 1 0 J +
          jointWeightAt2 tubeFormLinks p q 1 1 J)) ↔ ∃ κ : ℂ, toC J' = κ • toC J)) ∧
    (Algebra.adjoin ℝ (atTwoPlaces p q) = ⊤ ∧
      ∀ M : Matrix Ix Ix ℂ, (∀ N ∈ atTwoPlaces p q, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
    ((∀ A B : Matrix (Fin 2) (Fin 2) ℂ, Commute (firstM A) (secondM B)) ∧ firstM 1 = 1 ∧ secondM 1 = 1 ∧
      (firstM (I • 1) = quarterM ∧ secondM (I • 1) = quarterM) ∧
      ∀ M : Matrix Ix Ix ℂ, M = ∑ i : Ix, ∑ j : Ix, firstM (single i.1 j.1 (M i j)) * secondM (single i.2 j.2 1)) ∧
    ((∀ c : Fin 4, toC (runSecond tubeFormLinks (wordsAt q 0) (runFirst tubeFormLinks (wordsAt p c)
        (APFPaper6.TwoWaysGrid.onlyAtJ p q APFPaper6.TwoWays.choiJoint)) p q) =
          firstM (ctxMatAt p c) *ᵥ toC APFPaper6.TwoWays.choiJoint ∧
        ∀ a b : Fin 2, (firstM (ctxMatAt p c) *ᵥ toC APFPaper6.TwoWays.choiJoint) (a, b) = ctxMatAt p c a b) ∧
      ∀ w : Bool, (makingM w true)ᴴ * makingM w true + (makingM w false)ᴴ * makingM w false = 1) :=
  ⟨under_the_tube_form_at_every_two_places_the_sixteen_joint_weights_are_those_of_the_single_link_at_the_origin p q,
    under_the_tube_form_at_every_two_places_the_sixteen_record_weights_tell_held_joints_apart_exactly_up_to_a_complex_multiple p q,
    ⟨under_the_tube_form_at_every_two_places_the_actions_there_generate_every_complex_map_of_the_joint p q,
      under_the_tube_form_at_every_two_places_what_commutes_with_every_action_there_is_a_plus_b_times_the_quarter_turn p q⟩,
    ⟨the_two_ways_maps_commute, firstM_one, secondM_one, the_two_ways_share_one_quarter_turn,
      every_map_of_the_joint_is_a_sum_of_products_of_a_map_of_each_way⟩,
    ⟨a_first_ways_context_at_one_place_is_fixed_by_what_it_does_to_the_joint_with_a_reference_at_another p q,
      a_ways_two_makings_account_for_the_whole⟩⟩

end APFOne.TwoPlaces
