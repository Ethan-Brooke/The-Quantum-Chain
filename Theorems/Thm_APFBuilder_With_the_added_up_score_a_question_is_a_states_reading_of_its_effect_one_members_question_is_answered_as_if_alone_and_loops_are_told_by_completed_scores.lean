/-
name: APFBuilder_With_the_added_up_score_a_question_is_a_states_reading_of_its_effect_one_members_question_is_answered_as_if_alone_and_loops_are_told_by_completed_scores
title: With the added up score a question is a states reading of its effect one members question is answered as if alone and loops are told by completed scores
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Results of Sib and the builder already on the tree, said again with a family scored by its members own scores added up (record 276, Auditor 316; after Sibs trial of 23 December and builder/673), 23 December 2026. No landed file is changed. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 the_embeddings_pass_to_the_merged_classes, a_common_turn_goes_through_every_family, loops_turn_alike_exactly_when_no_score_tells, paidAt_eq, a_question_descends, a_question_is_the_states_reading, where_a_question_may_be_asked, one_members_question_is_answered_as_alone, the_other_members_question_is_answered_as_alone, nothing_done_to_the_other_changes_it, nothing_done_to_the_first_changes_the_other, the_quarter_turn_descends, no_question_sees_a_common_turn, a_later_test_sees_every_turn_of_one_ring, loop_iff, the_table_is_read_off_completed_scores.
note: A familys score is its members own scores added up (record 276, a disclosed reading on the fixed fragment). It is the older score, number for number. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_With_a_family_scored_by_its_members_own_scores_added_up_it_is_told_by_its_net_counts_and_the_first_facts_on_scores_shares_and_the_readout_hold_as_they_did
import Definitions.Def_APFBuilder_AFamilysScoreAsItsMembersOwnScoresAddedUpAndWhatTheEndsSayBuiltOnIt
import Theorems.Thm_APFSib_the_two_members_readouts_commute_share_one_quarter_turn_and_generate_every_readout_and_the_composite_is_the_whole_complex_tensor_product
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Theorems.Thm_APFSib_the_loops_are_a_group_told_apart_by_completed_scores_and_the_common_turns_they_make_come_as_near_as_wanted_to_the_whole_circle_which_single_runs_do_not
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_with_each_question_carrying_its_own_fixed_reference_so_what_is_returned_is_of_the_merged_classes
import Theorems.Thm_APFSib_a_question_of_one_member_asked_of_a_pair_is_answered_as_if_it_were_alone_and_nothing_done_to_the_other_member_changes_it
import Theorems.Thm_APFSib_the_common_knock_descends_to_the_readout_as_a_central_quarter_turn_every_closed_process_keeps_its_way_round_and_no_question_sees_a_common_turn
import Theorems.Thm_APFSib_one_rings_signed_count_and_its_rate_of_change_settle_its_number_loops_turn_it_through_the_circle_to_any_fineness_and_a_later_test_sees_every_such_turn
import Theorems.Thm_APFSib_a_loop_is_a_family_that_its_walk_back_undoes_to_every_completed_score_and_loops_done_one_after_another_or_walked_back_are_loops
import Theorems.Thm_APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn

set_option autoImplicit false

section

namespace APFBuilder.AddedUp

open APFSib.K4OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

open scoped Kronecker TensorProduct

variable {m n : ℕ}

/-- **7. The embeddings are of merged classes, not of listings.** A formal sum of one member's runs is readout-null for
that member exactly when, done on the context, it is readout-null there. -/
theorem the_embeddings_pass_to_the_merged_classes (eps : ℝ) (heps : 0 < eps) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (T₁ : Outs m → List (Hold m)) (h₁ : ∀ o, Tests (T₁ o) o) (T₂ : Outs n → List (Hold n)) (h₂ : ∀ o, Tests (T₂ o) o)
    (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o) :
    (∀ X : Formal m, X ∈ nullCont eps T₁ ↔ liftFirst n X ∈ nullCont eps T) ∧
      ∀ X : Formal n, X ∈ nullCont eps T₂ ↔ liftSecond m X ∈ nullCont eps T := by
  have k : ∀ X, X ∈ nullCont eps T ↔ mat (m * n) X = 0 := fun X =>
    (linear_score_separation eps heps T hT X).trans (nullScore_iff eps heps X)
  have k₁ : ∀ X, X ∈ nullCont eps T₁ ↔ mat m X = 0 := fun X =>
    (linear_score_separation eps heps T₁ h₁ X).trans (nullScore_iff eps heps X)
  have k₂ : ∀ X, X ∈ nullCont eps T₂ ↔ mat n X = 0 := fun X =>
    (linear_score_separation eps heps T₂ h₂ X).trans (nullScore_iff eps heps X)
  refine ⟨fun X => ?_, fun X => ?_⟩
  · rw [k₁, k, mat_liftFirst, map_eq_zero_iff _ (inFirst_injective hn)]
  · rw [k₂, k, mat_liftSecond, map_eq_zero_iff _ (inSecond_injective hm)]

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include hT in
/-- **A common turn goes through every family.** To do it first or last is one to every completed score. -/
theorem a_common_turn_goes_through_every_family (he : 0 < e) (z : ℂ) (L : ℕ) (Z : List (List (RMove n))) (hz : turnOf L Z = z • 1)
    (hL : 1 ≤ L) (S : List (List (RMove n))) : StrongEq (e : ℝ) T (then_ Z S) (then_ S Z) := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have l0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have num : runNum Z = ((L : ℂ) * z) • 1 := by
    have := congrArg ((L : ℝ) • ·) hz
    simp only [turnOf, smul_smul, mul_inv_cancel₀ l0, one_smul] at this
    rw [this]; ext a b; simp [Matrix.smul_apply]; ring
  rw [(strongly_equivalent_exactly_when_scored_alike _ en T hT _ _).2, then_num, then_num, num]; simp

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **3. Two loops turn alike exactly when no completed score tells them apart,** each taken as many times as the other's
reference. So distinct turns are told apart, and the group acts faithfully. -/
theorem loops_turn_alike_exactly_when_no_score_tells (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n))
    (hT : ∀ o, Tests (T o) o) (L L' : ℕ) (S S' : List (List (RMove n))) (hL : 1 ≤ L) (hL' : 1 ≤ L') :
    turnOf L S = turnOf L' S' ↔ StrongEq eps T (copies L' S) (copies L S') := by
  have a : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have a' : (L' : ℝ) ≠ 0 := by exact_mod_cast (show L' ≠ 0 by omega)
  rw [(strongly_equivalent_exactly_when_scored_alike eps heps T hT _ _).2, copies_num, copies_num, turnOf, turnOf]
  constructor
  · intro h
    have := congrArg (((L : ℝ) * L') • ·) h
    simp only [smul_smul] at this
    rwa [show (L : ℝ) * L' * (L : ℝ)⁻¹ = L' by field_simp, show (L : ℝ) * L' * (L' : ℝ)⁻¹ = L by field_simp] at this
  · intro h
    have := congrArg (((L : ℝ) * L')⁻¹ • ·) h
    simp only [smul_smul] at this
    rwa [show ((L : ℝ) * L')⁻¹ * L' = (L : ℝ)⁻¹ by field_simp, show ((L : ℝ) * L')⁻¹ * L = (L' : ℝ)⁻¹ by field_simp] at this

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K2FixedClose

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include hT in
theorem paidAt_eq (L : ℕ) (P : List (Outs n)) (S : List (List (RMove n))) :
    paidAt eps T L P S = eps * (L * twoEnded (famNum P) (famNum P) 1 + twoEnded (famNum P) (famNum P) (runNum S)) := by
  rw [paidAt, runScore_eq eps T hT, runNum_append, reference_num, map_add, map_smul, smul_eq_mul]

include heps hT in
/-- **1. What a question returns descends.** Families of runs that are strongly equivalent, put to the same question after
any closed prefix and before any closed suffix, on families of preparations with the same oriented multiplicities, pay the
same, return the same, and have one effect. -/
theorem a_question_descends (L : ℕ) (S S' : List (List (RMove n))) (h : StrongEq eps T S S') (P P' : List (Outs n))
    (hP : ∀ i, oriented P i = oriented P' i) :
    paidAt eps T L P S = paidAt eps T L P' S' ∧ shareAt eps T L P S = shareAt eps T L P' S' ∧ effectAt L S = effectAt L S' ∧
      ∀ V Un, shareAt eps T L P (through V S Un) = shareAt eps T L P' (through V S' Un) := by
  have k : runNum S = runNum S' := (strongly_equivalent_exactly_when_scored_alike eps heps T hT S S').2.1 h
  have kP : famNum P = famNum P' := (same_counts_iff_same_number _ _).1 hP
  have pay : ∀ A B : List (List (RMove n)), runNum A = runNum B → paidAt eps T L P A = paidAt eps T L P' B := fun A B hAB => by
    rw [paidAt_eq eps T hT, paidAt_eq eps T hT, hAB, kP]
  refine ⟨pay _ _ k, ?_, by rw [effectAt, effectAt, k], fun V Un => ?_⟩
  · rw [shareAt, shareAt, pay _ _ k, pay _ _ rfl]
  · rw [shareAt, shareAt, pay (through V S Un) (through V S' Un) (by rw [runNum_through, runNum_through, k]), pay _ _ rfl]

include heps hT in
/-- **2. It is the state's reading of the question's effect.** -/
theorem a_question_is_the_states_reading (L : ℕ) (hL : 1 ≤ L) (P : Prep n) (S : List (List (RMove n))) :
    0 < paidAt eps T L P.1 (reference n L) ∧ shareAt eps T L P.1 S = stateOf P (effectAt L S) := by
  have hs := size_pos P
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have whole : paidAt eps T L P.1 (reference n L) = eps * (2 * L * twoEnded (famNum P.1) (famNum P.1) 1) := by
    rw [paidAt_eq eps T hT, reference_num, map_smul, smul_eq_mul]; ring
  refine ⟨by rw [whole]; positivity, ?_⟩
  rw [shareAt, whole, paidAt_eq eps T hT, stateOf, effectAt, LinearMap.smul_apply, map_add, map_smul, map_smul, map_add, twoEnded_adj]
  simp only [smul_eq_mul]
  field_simp
  ring

include heps hT in
theorem where_a_question_may_be_asked (L : ℕ) (hL : 1 ≤ L) (S : List (List (RMove n))) :
    ((∀ P : Prep n, 0 ≤ shareAt eps T L P.1 S ∧ shareAt eps T L P.1 S ≤ 1) ↔
      (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef) ∧
    ((∃ S', StrongEq eps T S S' ∧ S'.length ≤ L) → (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef) := by
  have r := fun P : Prep n => (a_question_is_the_states_reading eps heps T hT L hL P S).2
  refine ⟨⟨fun h => order_soundness.1 _ (effectAt_adj L S) fun P => by rw [← r]; exact h P, fun h P => ?_⟩, ?_⟩
  · have one : stateOf P 1 = 1 := by simp only [stateOf, LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ (size_pos P).ne'
    have b := (preparations_determine_the_order _ h.2.1).1 h.2 P
    rw [map_sub, one] at b
    rw [r]; exact ⟨(preparations_determine_the_order _ h.1.1).1 h.1 P, by linarith⟩
  · rintro ⟨S', h, hl⟩
    rw [effectAt, (strongly_equivalent_exactly_when_scored_alike eps heps T hT S S').2.1 h, ← effectAt]
    exact effectAt_of_few L S' hl hL

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K4OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

open scoped Kronecker ComplexOrder

variable {m n : ℕ}

variable (eps : ℝ) (T₁ : Outs m → List (Hold m)) (h₁ : ∀ o, Tests (T₁ o) o)
  (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o)

include h₁ hT in
/-- **22. One member's question is answered as if it were alone.** Ask the question on the context, of two families of
preparations taken pair by pair: it returns what it returns on the first member's own context, whatever the second holds. -/
theorem one_members_question_is_answered_as_alone (L : ℕ) (F : List (Outs m)) (G : List (Outs n)) (hG : famNum G ≠ 0)
    (S : List (List (RMove m))) :
    shareAt eps T L (pairs F G) (S.map (firstRun n)) = shareAt eps T₁ L F S := by
  have size : (star (famNum G) ⬝ᵥ famNum G).im = 0 := by
    have := (Complex.le_def.1 (dotProduct_star_self_nonneg (famNum G))).2
    simpa using this.symm
  have big : 0 < (star (famNum G) ⬝ᵥ famNum G).re := (Complex.lt_def.1 (dotProduct_star_self_pos_iff.2 hG)).1
  have key : ∀ X : Matrix (Fin m) (Fin m) ℂ, twoEnded (famNum (pairs F G)) (famNum (pairs F G)) (inFirst n X) =
      twoEnded (famNum F) (famNum F) X * (star (famNum G) ⬝ᵥ famNum G).re := by
    intro X
    have := two_ended_of_products _ _ _ _ _ _ (pairs_num F G) (pairs_num F G) X 1
    rw [map_one, mul_one, one_mulVec] at this
    rw [twoEnded_is, this, Complex.mul_re, size, mul_zero, sub_zero]; rfl
  have k1 := key 1
  rw [map_one] at k1
  have pay : ∀ S : List (List (RMove m)), paidAt eps T L (pairs F G) (S.map (firstRun n)) =
      paidAt eps T₁ L F S * (star (famNum G) ⬝ᵥ famNum G).re := fun S => by
    rw [paidAt_eq eps T hT, paidAt_eq eps T₁ h₁, (runNum_lift S []).1, key, k1]; ring
  have ref : reference (m * n) L = (reference m L).map (firstRun n) := by simp [reference, firstRun]
  rw [shareAt, shareAt, pay, ref, pay, mul_div_mul_right _ _ big.ne']

include hT in
/-- The same of the second member's question, whatever the first holds. -/
theorem the_other_members_question_is_answered_as_alone (T₂ : Outs n → List (Hold n)) (h₂ : ∀ o, Tests (T₂ o) o) (L : ℕ)
    (F : List (Outs m)) (hF : famNum F ≠ 0) (G : List (Outs n)) (S : List (List (RMove n))) :
    shareAt eps T L (pairs F G) (S.map (secondRun m)) = shareAt eps T₂ L G S := by
  have size : (star (famNum F) ⬝ᵥ famNum F).im = 0 := by
    have := (Complex.le_def.1 (dotProduct_star_self_nonneg (famNum F))).2
    simpa using this.symm
  have big : 0 < (star (famNum F) ⬝ᵥ famNum F).re := (Complex.lt_def.1 (dotProduct_star_self_pos_iff.2 hF)).1
  have key : ∀ Y : Matrix (Fin n) (Fin n) ℂ, twoEnded (famNum (pairs F G)) (famNum (pairs F G)) (inSecond m Y) =
      twoEnded (famNum G) (famNum G) Y * (star (famNum F) ⬝ᵥ famNum F).re := by
    intro Y
    have := two_ended_of_products _ _ _ _ _ _ (pairs_num F G) (pairs_num F G) 1 Y
    rw [map_one, one_mul, one_mulVec] at this
    rw [twoEnded_is, this, Complex.mul_re, size, zero_mul, sub_zero, mul_comm]; rfl
  have k1 := key 1
  rw [map_one] at k1
  have pay : ∀ S : List (List (RMove n)), paidAt eps T L (pairs F G) (S.map (secondRun m)) =
      paidAt eps T₂ L G S * (star (famNum F) ⬝ᵥ famNum F).re := fun S => by
    rw [paidAt_eq eps T hT, paidAt_eq eps T₂ h₂, (runNum_lift [] S).2, key, k1]; ring
  have ref : reference (m * n) L = (reference n L).map (secondRun m) := by simp [reference, secondRun]
  rw [shareAt, shareAt, pay, ref, pay, mul_div_mul_right _ _ big.ne']

include hT in
/-- **23. Nothing done to the other member changes it.** Whatever family of readings the context has, pairs or not, a run
of the second member leaves what every question of the first returns as it was. -/
theorem nothing_done_to_the_other_changes_it (L : ℕ) (Q : List (Outs (m * n))) (S : List (List (RMove m))) (w' : List (RMove n)) :
    shareAt eps T L (Q.map (doneTo (holdsOf (secondRun m w')))) (S.map (firstRun n)) = shareAt eps T L Q (S.map (firstRun n)) := by
  have key : ∀ X : Matrix (Fin m) (Fin m) ℂ, twoEnded (famNum (Q.map (doneTo (holdsOf (secondRun m w')))))
      (famNum (Q.map (doneTo (holdsOf (secondRun m w'))))) (inFirst n X) = twoEnded (famNum Q) (famNum Q) (inFirst n X) := by
    intro X
    rw [twoEnded_is, twoEnded_is]
    rw [runs_of_a_family, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    congr 3
    rw [(a_members_run_in_the_context [] w').2, mul_assoc, (clause_25_they_commute X (ract w')).eq, ← mul_assoc, ← star_eq_conjTranspose, ← map_star,
      ← map_mul, star_eq_conjTranspose, ract_unitary, map_one, one_mul]
  have k1 := key 1
  rw [map_one] at k1
  have pay : ∀ S : List (List (RMove m)), paidAt eps T L (Q.map (doneTo (holdsOf (secondRun m w')))) (S.map (firstRun n)) =
      paidAt eps T L Q (S.map (firstRun n)) := fun S => by
    rw [paidAt_eq eps T hT, paidAt_eq eps T hT, (runNum_lift S []).1, key, k1]
  have ref : reference (m * n) L = (reference m L).map (firstRun n) := by simp [reference, firstRun]
  rw [shareAt, shareAt, pay, ref, pay]

include hT in
/-- The same with the members changed over. -/
theorem nothing_done_to_the_first_changes_the_other (L : ℕ) (Q : List (Outs (m * n))) (S : List (List (RMove n))) (w : List (RMove m)) :
    shareAt eps T L (Q.map (doneTo (holdsOf (firstRun n w)))) (S.map (secondRun m)) = shareAt eps T L Q (S.map (secondRun m)) := by
  have key : ∀ Y : Matrix (Fin n) (Fin n) ℂ, twoEnded (famNum (Q.map (doneTo (holdsOf (firstRun n w)))))
      (famNum (Q.map (doneTo (holdsOf (firstRun n w))))) (inSecond m Y) = twoEnded (famNum Q) (famNum Q) (inSecond m Y) := by
    intro Y
    rw [twoEnded_is, twoEnded_is]
    rw [runs_of_a_family, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    congr 3
    rw [(a_members_run_in_the_context w []).1, mul_assoc, ← (clause_25_they_commute (ract w) Y).eq, ← mul_assoc, ← star_eq_conjTranspose,
      ← map_star, ← map_mul, star_eq_conjTranspose, ract_unitary, map_one, one_mul]
  have k1 := key 1
  rw [map_one] at k1
  have pay : ∀ S : List (List (RMove n)), paidAt eps T L (Q.map (doneTo (holdsOf (firstRun n w)))) (S.map (secondRun m)) =
      paidAt eps T L Q (S.map (secondRun m)) := fun S => by
    rw [paidAt_eq eps T hT, paidAt_eq eps T hT, (runNum_lift [] S).2, key, k1]
  have ref : reference (m * n) L = (reference n L).map (secondRun m) := by simp [reference, secondRun]
  rw [shareAt, shareAt, pay, ref, pay]

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **7. The quarter turn is in the readout, central, and squares to minus one.** The common knock is a run. Its class
multiplies by `i`: it commutes with every class, its square is minus the unit, its walk back is minus it, and the readout
is closed under it. It is the only class of the readout that acts so. The runs' classes, over the reals, are the whole
readout, and that is one block of complex matrices. -/
theorem the_quarter_turn_descends (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) :
    ∃ j : List (RMove n), (∀ o, doneTo (holdsOf j) o = cknock o) ∧ mat n (run j) = Complex.I • 1 ∧
      (∀ X, run j * X - X * run j ∈ nullCont eps T) ∧ (run j * run j + 1 ∈ nullCont eps T) ∧
      ((walkBack n (run j)).unop + run j ∈ nullCont eps T) ∧ (∀ X, mat n (run j * X) = Complex.I • mat n X) ∧
      (∀ Y, mat n Y = Complex.I • 1 → Y - run j ∈ nullCont eps T) ∧
      Submodule.span ℝ (Set.range (ract (n := n))) = ⊤ := by
  have k : ∀ X, X ∈ nullCont eps T ↔ mat n X = 0 := fun X =>
    (linear_score_separation eps heps T hT X).trans (nullScore_iff eps heps X)
  obtain ⟨j, hj⟩ := turns_after_an_exchange_are_a_run (fun _ : Fin n => 1) 1
  have h : ract j = Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hj, P_one', Matrix.mul_one]; ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hm : mat n (run j) = Complex.I • 1 := by rw [mat_run, h]
  refine ⟨j, fun o => phases_tell_all ?_, hm, fun X => ?_, ?_, ?_, fun X => ?_, fun Y hY => ?_, ?_⟩
  · rw [a_run_does_what_its_matrix_does, h, common_knock_num, smul_mulVec, one_mulVec]
  · rw [k, map_sub, map_mul, map_mul, hm]; simp
  · rw [k, map_add, map_mul, hm, map_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.I_mul_I]; simp
  · rw [k, map_add, the_adjoint_is_the_walk_back, hm, conjTranspose_smul, conjTranspose_one, ← add_smul]; simp
  · rw [map_mul, hm, Matrix.smul_mul, Matrix.one_mul]
  · rw [k, map_sub, hY, hm, sub_self]
  · rw [eq_top_iff]
    intro M _
    obtain ⟨X, rfl⟩ := mat_onto M
    induction every_formal_sum_is_of_runs X using Submodule.span_induction with
    | mem Y h => obtain ⟨w, rfl⟩ := h; rw [mat_run]; exact Submodule.subset_span ⟨w, rfl⟩
    | zero => simp
    | add Y Z _ _ hY hZ => rw [map_add]; exact Submodule.add_mem _ (hY trivial) (hZ trivial)
    | smul r Y _ hY => rw [map_smul]; exact Submodule.smul_mem _ _ (hY trivial)

/-- **8. No record sees a common turn, and the hold keeps it.** Put a common turn to any family of preparations: every
question then returns what it returned before. Yet unless it is no turn at all, some completed two-ended score tells it
from doing nothing. -/
theorem no_question_sees_a_common_turn (hn : 1 ≤ n) (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)
    (z : ℂ) (L : ℕ) (S : List (List (RMove n))) (hS : LoopNum L S) (hz : turnOf L S = z • 1) :
    (∀ (N : ℕ), 1 ≤ N → ∀ P : List (Outs n), famNum P ≠ 0 → ∀ Q, shareAt eps T N (endsAfter S P) Q = shareAt eps T N P Q) ∧
      (z ≠ 1 → ∃ o p, runScore eps T [o] S [p] ≠ runScore eps T [o] (reference n L) [p]) := by
  have l0 : (0 : ℝ) < L := by exact_mod_cast hS.1
  have num : runNum S = ((L : ℂ) * z) • 1 := by
    have := congrArg ((L : ℝ) • ·) hz
    simp only [turnOf, smul_smul, mul_inv_cancel₀ l0.ne', one_smul] at this
    rw [this]; ext a b; simp [Matrix.smul_apply]; ring
  have zz : ‖z‖ = 1 := a_common_turn_has_size_one hn z ⟨L, S, hS, hz⟩
  constructor
  · intro N hN P hP Q
    have sc : ∀ M : Matrix (Fin n) (Fin n) ℂ, twoEnded (famNum (endsAfter S P)) (famNum (endsAfter S P)) M = L * L * twoEnded (famNum P) (famNum P) M := by
      intro M
      rw [endsAfter_num, num, smul_mulVec, one_mulVec]
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have : star ((L : ℂ) * z) * ((L : ℂ) * z) = ((L * L : ℝ) : ℂ) := by
        have q : star z * z = 1 := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, zz]; norm_num
        rw [star_mul', show star (L : ℂ) = L by simp]
        calc (L : ℂ) * star z * (L * z) = L * L * (star z * z) := by ring
          _ = _ := by rw [q]; push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [shareAt, shareAt, paidAt_eq eps T hT, paidAt_eq eps T hT, paidAt_eq eps T hT, paidAt_eq eps T hT, sc, sc, sc]
    have ll : (L * L : ℝ) ≠ 0 := by positivity
    rw [show eps * (N * (L * L * twoEnded (famNum P) (famNum P) 1) + L * L * twoEnded (famNum P) (famNum P) (runNum Q)) =
        (L * L) * (eps * (N * twoEnded (famNum P) (famNum P) 1 + twoEnded (famNum P) (famNum P) (runNum Q))) by ring,
      show eps * (N * (L * L * twoEnded (famNum P) (famNum P) 1) + L * L * twoEnded (famNum P) (famNum P) (runNum (reference n N))) =
        (L * L) * (eps * (N * twoEnded (famNum P) (famNum P) 1 + twoEnded (famNum P) (famNum P) (runNum (reference n N)))) by ring,
      mul_div_mul_left _ _ ll]
  · intro hz1
    by_contra hall
    push Not at hall
    have k := (strongly_equivalent_exactly_when_scored_alike eps heps T hT S (reference n L))
    have e := k.2.1 (k.1.2 hall)
    rw [num, reference_num] at e
    have := congrFun (congrFun e ⟨0, hn⟩) ⟨0, hn⟩
    have c : (L : ℂ) * z = (L : ℂ) * 1 := by
      simpa only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Complex.real_smul, Complex.ofReal_natCast] using this
    exact hz1 (mul_left_cancel₀ (by exact_mod_cast (show L ≠ 0 by have := hS.1; omega)) c)

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **7. A later test sees every such turn.** With two or more rings, whatever turn of one ring against the others a loop
makes, unless it is none, some question put afterwards returns differently from before. -/
theorem a_later_test_sees_every_turn_of_one_ring (hn : 2 ≤ n) (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n))
    (hT : ∀ o, Tests (T o) o) (r : Fin n) (z : ℂ) (hz : z ≠ 1) (L : ℕ) (S : List (List (RMove n))) (hS : LoopNum L S)
    (e : turnOf L S = turnOne r z) : ∃ (P : List (Outs n)) (q : List (RMove n)),
      shareAt eps T 1 (endsAfter S P) [q] ≠ shareAt eps T 1 P [q] := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ r := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne r
  have l0 : (L : ℝ) ≠ 0 := by have := hS.1; exact_mod_cast (show L ≠ 0 by omega)
  have z1 : ‖z‖ = 1 := by
    refine a_sector_turn_has_size_one r z ⟨L, S, hS, ?_⟩
    rw [e]; funext s
    simp only [turnOne, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hs : s = r <;> simp [hs]
  have zz := size_one_inv z z1
  let q : List (RMove n) := [RMove.exch (Equiv.swap r j)]
  let x : Fin n → ℂ := fun _ => 1
  let y : Fin n → ℂ := fun s => if s = r then z else 1
  have hx : famNum [(fun _ => false : Outs n)] = x := by funext s; simp [famNum, phases, ph, x]
  have hy : famNum (endsAfter S [(fun _ => false : Outs n)]) = (L : ℂ) • y := by
    have : runNum S = (L : ℝ) • turnOne r z := by rw [← e, turnOf, smul_smul, mul_inv_cancel₀ l0, one_smul]
    rw [endsAfter_num, hx, this, smul_mulVec]
    funext s; simp [turnOne, mulVec_diagonal, x, y]
  have act : ∀ v : Fin n → ℂ, ract q *ᵥ v = fun s => v (Equiv.swap r j s) := by
    intro v; rw [show ract q = P (Equiv.swap r j) by simp [q, ract, rmat]]; funext s; simp [P, Matrix.mulVec, dotProduct]
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have t1 : twoEnded x x 1 = n := by simp [twoEnded, dotProduct, x]
  have t2 : twoEnded x x (ract q) = n := by
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]; rw [act]; simp [dotProduct, x]
  have t3 : twoEnded y y 1 = n := by
    have : ∀ s, star (y s) * y s = 1 := fun s => by
      simp only [y]; split_ifs
      · exact zz
      · simp
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec, dotProduct, Pi.star_apply, this]; simp
  have t4 : twoEnded y y (ract q) = n + 2 * (z.re - 1) := by
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]; rw [act]
    have term : ∀ s, star y s * y (Equiv.swap r j s) = 1 + (if s = r then star z - 1 else 0) + (if s = j then z - 1 else 0) := by
      intro s
      by_cases h1 : s = r
      · subst h1; rw [Equiv.swap_apply_left]; simp [y, hj, hj.symm]
      · by_cases h2 : s = j
        · subst h2; rw [Equiv.swap_apply_right]; simp [y, hj]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [y, h1, h2]
    simp only [dotProduct, term, Finset.sum_add_distrib]
    simp; ring
  have pull : ∀ M : Mt n, twoEnded ((L : ℂ) • y) ((L : ℂ) • y) M = L * L * twoEnded y y M := by
    intro M
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      show star (L : ℂ) * (L : ℂ) = ((L * L : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  refine ⟨[fun _ => false], q, fun h => hz ?_⟩
  have s1 : shareAt eps T 1 [(fun _ => false : Outs n)] [q] = 1 := by
    rw [shareAt, paidAt_eq eps T hT, paidAt_eq eps T hT, reference_num, map_smul, hx, show runNum [q] = ract q by simp [runNum], t1, t2]
    push_cast; rw [smul_eq_mul, one_mul]; apply div_self; positivity
  have s2 : shareAt eps T 1 (endsAfter S [(fun _ => false : Outs n)]) [q] = (n + (n + 2 * (z.re - 1))) / (2 * n) := by
    rw [shareAt, paidAt_eq eps T hT, paidAt_eq eps T hT, reference_num, map_smul, hy, show runNum [q] = ract q by simp [runNum],
      pull, pull, t3, t4]
    push_cast; rw [smul_eq_mul]; field_simp; ring
  rw [s1, s2, div_eq_one_iff_eq (by positivity)] at h
  have re1 : z.re = 1 := by linarith
  have im0 : z.im = 0 := by
    have : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, z1]; norm_num
    rw [Complex.normSq_apply, re1] at this
    nlinarith
  exact Complex.ext (by simp [re1]) (by simp [im0])

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

theorem loop_iff (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (L : ℕ)
    (S : List (List (RMove n))) : IsLoop eps T L S ↔ LoopNum L S := by
  have k := fun A B => (strongly_equivalent_exactly_when_scored_alike eps heps T hT A B).2
  have r : runNum (reference n (L * L)) = ((L : ℝ) * L) • (1 : Matrix (Fin n) (Fin n) ℂ) := by rw [reference_num]; push_cast; rfl
  unfold IsLoop LoopNum
  rw [k, k, then_num, then_num, r, back, runNum_back]
  refine and_congr_right fun hL => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have l0 : ((L : ℝ) * L) ≠ 0 := by have : (0 : ℝ) < L := by exact_mod_cast hL
                                    positivity
  have a : ((((L : ℝ) * L)⁻¹) • (runNum S)ᴴ) * runNum S = 1 := by rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ l0, one_smul]
  have b := mul_eq_one_comm.1 a
  rw [Matrix.mul_smul] at b
  calc runNum S * (runNum S)ᴴ = ((L : ℝ) * L) • (((L : ℝ) * L)⁻¹ • (runNum S * (runNum S)ᴴ)) := by
        rw [smul_smul, mul_inv_cancel₀ l0, one_smul]
    _ = _ := by rw [b]

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

/-- **1. The table is read off completed scores,** `eps` at a time and over the loop's reference. -/
theorem the_table_is_read_off_completed_scores (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)
    (L : ℕ) (S : List (List (RMove n))) (o p : Outs n) : table n (turnOf L S) o p = runScore eps T [o] S [p] / (eps * L) := by
  have one : ∀ o : Outs n, famNum [o] = phases o := fun o => by simp [famNum]
  rw [runScore_eq eps T hT, one, one, mul_div_mul_left _ _ heps.ne', turnOf, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, APFSib.K3OnTheOccupant.table, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inv_mul_eq_div]

end APFBuilder.AddedUp

end
