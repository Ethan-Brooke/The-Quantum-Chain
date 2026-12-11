/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_clause_21_by_math_under_the_tube_form_the_actions_generate_every_complex_map_so_the_quarter_turn_is_central_and_the_algebra_is_one_complex_block_with_no_import_needed
title: K3's clause 21 by math, generator completeness with the finite real C*-classification import, at every place and at every two places of the world of record under the tube form. The world's actions there generate every complex map of the joint (the builder's clause 4, passes 251 and 254); so the quarter turn, which is among them, is central in the generated algebra with square minus one, the centre is the real span of one and the quarter turn, no map but nought anticommutes with it, and the generated algebra is the complex matrices of the joint, one complex block of size four. The classification's conclusion is reached directly, with no import. And one way's words commute with the quarter turn at every place before any complex matrix is written
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 17:57 Pacific: "Proceed". The builder's MSG_095 (16:32), whose split
 gives this seat "clause 21 by math: the generation half from clause 4, and naming the C*-classification import".
 Paper 5 Supplement v7.33 (sha256 31281a16...): the corollary on central complex orientation and block type, "If the
 typed elementary comparison morphisms generate the completed represented Q1-Q3 algebra A_H, then J_H is in Z(A_H),
 J_H^2 = -1, and the finite real C* classification gives A_H = sum of M_n(C)" (lines 1856 to 1881); the descent
 criterion, where generator completeness "is consumed here, not derived" (lines 2001 to 2016); the centrality
 antecedent T_LOCAL_J + NATURALITY + ORIENTATION_SYNCHRONIZATION + GENERATOR_COMPLETENESS (lines 3517 to 3530). The
 builder's passes 251 and 254 (generation and the commutant at every place and every two places); this seat's file
 of 15:33 (every list of steps commutes with multiplying both parts by a + bi).
status: Theorems about the SUPPLIED world of record under the tube form and the maps of a joint. No declared input
 is used. Nothing is derived from the inputs. Families of three or more ways are not typed.
statement: in words.
 1. The quarter turn on the joint is i times the identity; its square is minus one; it commutes with every map of
    the joint; and no map but nought anticommutes with it.
 2. For any set of actions that generates every complex map of the joint, contains the quarter turn in its
    generated algebra, and whose commutant is the real span of one and the quarter turn: the quarter turn is in the
    generated algebra and central there, the algebra is closed under it, its centre is that real span, nothing in
    it but nought anticommutes with the quarter turn, and it is isomorphic as a real algebra to the complex
    matrices of the joint.
 3. So at every place, and with the first way at any p and the second at any q, under the tube form.
 4. Every list of steps of one way, through any links, commutes with the quarter turn made at every place.
 5. The theorem of the file joins 1, 3 and 4.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. The finite real C*-classification is not
 imported and not proved here; it is not needed where the generated algebra is shown to be all the complex maps.
 Nothing here is a gauge group or a field.
-/
import Theorems.Thm_APFOne_R4_under_the_tube_form_at_every_two_places_the_joints_sixteen_record_weights_are_the_single_links_clause_7a_holds_and_K4_and_K5_hold
import Theorems.Thm_APFOne_under_the_tube_form_at_every_place_the_record_weights_of_one_way_and_the_joint_are_the_single_links_so_K2s_clauses_4_6_7a_8_10_and_12_hold_at_every_place
import Theorems.Thm_APFSib_clause_13_by_math_under_the_tube_form_no_record_weight_after_any_completion_carries_the_turn_of_a_places_loop_word_only_its_size_so_for_one_way_its_circle_is_a_common_phase

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid Matrix Complex APFSib.Place

namespace APFSib.Clause21

/-- The quarter turn on the joint is i times the identity. -/
theorem quarterM_eq : quarterM = (I : ℂ) • (1 : Matrix Ix Ix ℂ) := rfl

/-- Its square is minus one. -/
theorem quarterM_sq : quarterM * quarterM = -1 := by
  rw [quarterM_eq, smul_mul_smul_comm, one_mul, I_mul_I, neg_one_smul]

/-- It commutes with every map of the joint. -/
theorem quarterM_commutes (M : Matrix Ix Ix ℂ) : Commute quarterM M := by
  rw [quarterM_eq]
  exact (Commute.one_left M).smul_left I

/-- No map of the joint but nought anticommutes with it. -/
theorem nothing_but_nought_anticommutes_with_the_quarter_turn (N : Matrix Ix Ix ℂ)
    (h : N * quarterM = -(quarterM * N)) : N = 0 := by
  rw [← (quarterM_commutes N).eq] at h
  have h2 : (2 : ℂ) • (quarterM * N) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; simp
  have h3 : quarterM * N = 0 := by
    rcases smul_eq_zero.1 h2 with h' | h'
    · norm_num at h'
    · exact h'
  have h4 : quarterM * (quarterM * N) = -N := by rw [← mul_assoc, quarterM_sq, neg_one_mul]
  rw [h3, mul_zero] at h4
  exact neg_eq_zero.1 h4.symm

/-- Generator completeness, its centrality half and the classification's conclusion, for any set of actions that
generates every complex map of the joint, contains the quarter turn, and whose commutant is the real span of one
and the quarter turn. -/
theorem from_generation (S : Set (Matrix Ix Ix ℂ)) (hgen : Algebra.adjoin ℝ S = ⊤) (hq : quarterM ∈ Algebra.adjoin ℝ S)
    (hcomm : ∀ M : Matrix Ix Ix ℂ, (∀ N ∈ S, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) :
    quarterM ∈ Algebra.adjoin ℝ S ∧
    (∀ M ∈ Algebra.adjoin ℝ S, Commute quarterM M) ∧
    quarterM * quarterM = -1 ∧
    (∀ M ∈ Algebra.adjoin ℝ S, quarterM * M ∈ Algebra.adjoin ℝ S) ∧
    (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ Algebra.adjoin ℝ S, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
    (∀ N ∈ Algebra.adjoin ℝ S, N * quarterM = -(quarterM * N) → N = 0) ∧
    Nonempty (Algebra.adjoin ℝ S ≃ₐ[ℝ] Matrix Ix Ix ℂ) := by
  refine ⟨hq, fun M _ => quarterM_commutes M, quarterM_sq, fun M hM => Subalgebra.mul_mem _ hq hM,
    fun M hM => hcomm M (fun N hN => hM N (Algebra.subset_adjoin hN)),
    fun N _ h => nothing_but_nought_anticommutes_with_the_quarter_turn N h, ?_⟩
  exact ⟨(Subalgebra.equivOfEq _ _ hgen).trans Subalgebra.topEquiv⟩

/-- At every place under the tube form. -/
theorem at_every_place_under_the_tube_form (p : V3) :
    quarterM ∈ Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p) ∧
    (∀ M ∈ Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p), Commute quarterM M) ∧
    quarterM * quarterM = -1 ∧
    (∀ M ∈ Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p),
      quarterM * M ∈ Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p)) ∧
    (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p), Commute N M) →
      ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
    (∀ N ∈ Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p), N * quarterM = -(quarterM * N) → N = 0) ∧
    Nonempty (Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p) ≃ₐ[ℝ] Matrix Ix Ix ℂ) :=
  from_generation _
    (APFOne.TubeJoint.under_the_tube_form_at_every_place_the_one_worlds_actions_there_generate_every_complex_map_of_the_joint p)
    (APFOne.TubeJoint.quarter_memT p)
    (APFOne.TubeJoint.under_the_tube_form_at_every_place_what_commutes_with_every_action_there_is_a_plus_b_times_the_quarter_turn p)

/-- At every two places under the tube form. -/
theorem at_every_two_places_under_the_tube_form (p q : V3) :
    quarterM ∈ Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q) ∧
    (∀ M ∈ Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q), Commute quarterM M) ∧
    quarterM * quarterM = -1 ∧
    (∀ M ∈ Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q),
      quarterM * M ∈ Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q)) ∧
    (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q), Commute N M) →
      ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
    (∀ N ∈ Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q), N * quarterM = -(quarterM * N) → N = 0) ∧
    Nonempty (Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q) ≃ₐ[ℝ] Matrix Ix Ix ℂ) :=
  from_generation _
    (APFOne.TwoPlaces.under_the_tube_form_at_every_two_places_the_actions_there_generate_every_complex_map_of_the_joint p q)
    (APFOne.TwoPlaces.quarter_mem2 p q)
    (APFOne.TwoPlaces.under_the_tube_form_at_every_two_places_what_commutes_with_every_action_there_is_a_plus_b_times_the_quarter_turn p q)

/-- Naturality for one way, before any complex matrix is written: every list of steps through any links commutes
with the quarter turn made at every place. -/
theorem one_ways_words_commute_with_the_quarter_turn_at_every_place (L : APFOne.Quarter.LinksQ)
    (l : List APFOne.Mirror.OneStep) (ψ : V3 → Num4) :
    APFOne.Mirror.runThrough L l (fun p => APFSib.Links.iTurn (ψ p)) =
      fun p => APFSib.Links.iTurn (APFOne.Mirror.runThrough L l ψ p) := by
  have e : ∀ q : Num4, APFSib.Links.iTurn q = APFSib.TubeLoops.mulBy 0 1 q := fun q => by
    simp only [APFSib.TubeLoops.mulBy, APFSib.Links.iTurn_apply]
    ext <;> simp
  simp only [e]
  exact APFSib.TubeLoops.a_list_of_steps_through_any_links_commutes_with_multiplying_both_parts 0 1 L l ψ

/-- K3's clause 21 by math, for the ledger: at every place and at every two places under the tube form, the world's
actions generate every complex map of the joint, the quarter turn is central there with square minus one, the
centre is the real span of one and the quarter turn, nothing but nought anticommutes with it, and the generated
algebra is the complex matrices of the joint, one complex block of size four; and one way's words commute with the
quarter turn at every place before any complex matrix is written. -/
theorem k3s_clause_21_by_math_under_the_tube_form :
    (∀ p : V3, (∀ M ∈ Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p), Commute quarterM M) ∧
      (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p), Commute N M) →
        ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
      Nonempty (Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p) ≃ₐ[ℝ] Matrix Ix Ix ℂ)) ∧
    (∀ p q : V3, (∀ M ∈ Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q), Commute quarterM M) ∧
      (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q), Commute N M) →
        ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
      Nonempty (Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q) ≃ₐ[ℝ] Matrix Ix Ix ℂ)) ∧
    quarterM * quarterM = -1 ∧
    (∀ N : Matrix Ix Ix ℂ, N * quarterM = -(quarterM * N) → N = 0) ∧
    (∀ (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (ψ : V3 → Num4),
      APFOne.Mirror.runThrough L l (fun p => APFSib.Links.iTurn (ψ p)) =
        fun p => APFSib.Links.iTurn (APFOne.Mirror.runThrough L l ψ p)) := by
  refine ⟨fun p => ?_, fun p q => ?_, quarterM_sq, nothing_but_nought_anticommutes_with_the_quarter_turn,
    one_ways_words_commute_with_the_quarter_turn_at_every_place⟩
  · obtain ⟨_, h1, _, _, h2, _, h3⟩ := at_every_place_under_the_tube_form p
    exact ⟨h1, h2, h3⟩
  · obtain ⟨_, h1, _, _, h2, _, h3⟩ := at_every_two_places_under_the_tube_form p q
    exact ⟨h1, h2, h3⟩

end APFSib.Clause21
