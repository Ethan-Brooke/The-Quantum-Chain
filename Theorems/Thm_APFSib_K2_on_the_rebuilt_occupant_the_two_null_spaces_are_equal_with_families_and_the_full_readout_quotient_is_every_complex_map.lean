/-
name: APFSib_K2_on_the_rebuilt_occupant_the_two_null_spaces_are_equal_with_families_and_the_full_readout_quotient_is_every_complex_map
title: K2 on the rebuilt occupant: with families the two null spaces are equal, and the full readout quotient is every complex map
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet f32bce58c, 22 December 2026, on the author's words to her: 09:20 "Let's move on to k2 - what is required to discharge k2" and 09:24
 "Yes, we should be able to prove that, proceed and try to close all of it"; research, not reviewed by the Auditor, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Linear score separation: the contextual null space and the score null space are equal.
 2. Without families it fails: a run, and the same run turned right round, added, are nought to every score, and are no combination of differences
    of equivalent runs.
 3. The adjoint of a map is the walk back. The null space is an ideal, kept by the walk back.
 4. Every complex map is reached; the kernel is the contextual null space; and every algebra map that is nought on it passes through the quotient
    in one way.
note: Sib: research, not reviewed. Only the rebuilt occupant. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_DifferencesOfFamiliesOfRunsAndTheWalkBackOnFormalSums
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_strong_equivalence_is_scoring_alike_and_a_congruence_and_completed_records_tell_apart_what_scores_do
import Definitions.Def_APFSib_StrongEquivalenceOfFamiliesOfRunsFormalSumsOfRunsAndTheTwoNullSpaces

set_option autoImplicit false

namespace APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

variable (m : Made)

/-- Every map, doubled, is a formal sum's, chosen linearly; and for a map of Gaussian whole numbers that sum is a
difference of families. -/
theorem every_doubled_map_is_a_formal_sums : ∃ R : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Formal n,
    (∀ M, mat n (R M) = (2 : ℝ) • M) ∧ ∀ M : Matrix (Fin n) (Fin n) GaussianInt, R (M.map GaussianInt.toComplex) ∈ famDiff n := by
  choose Un hU using fun a b : Fin n => every_doubled_map_is_a_familys (Matrix.single a b (1 : GaussianInt))
  choose V hV using fun a b : Fin n => every_doubled_map_is_a_familys (Matrix.single a b (⟨0, 1⟩ : GaussianInt))
  let R : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Formal n :=
    ∑ a, ∑ b, ((Complex.reLm.comp (Matrix.entryLinearMap ℝ ℂ a b)).smulRight (fam (Un a b)) +
      (Complex.imLm.comp (Matrix.entryLinearMap ℝ ℂ a b)).smulRight (fam (V a b)))
  have R_apply : ∀ M, R M = ∑ a, ∑ b, ((M a b).re • fam (Un a b) + (M a b).im • fam (V a b)) := fun M => by
    simp [R, LinearMap.sum_apply]
  have inG : ∀ S : List (List (RMove n)), fam S ∈ famDiff n := fun S => ⟨S, [], by simp [fam]⟩
  refine ⟨R, fun M => ?_, fun M => ?_⟩
  · rw [R_apply]
    simp only [map_sum, map_add, map_smul, mat_fam, hU, hV]
    ext i j
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp [GaussianInt.toComplex_def']
      conv_rhs => rw [← Complex.re_add_im (M i j)]
      ring
    · intro b _ hb; simp [hb]
    · simp
    · intro a _ ha; simp [ha]
    · simp
  · rw [R_apply]
    refine (famDiff n).sum_mem fun a _ => (famDiff n).sum_mem fun b _ => (famDiff n).add_mem ?_ ?_
    · rw [Matrix.map_apply, ← GaussianInt.intCast_re, Int.cast_smul_eq_zsmul]; exact (famDiff n).zsmul_mem (inG _) _
    · rw [Matrix.map_apply, ← GaussianInt.intCast_im, Int.cast_smul_eq_zsmul]; exact (famDiff n).zsmul_mem (inG _) _

include heps hT in
/-- **6. Linear score separation.** With families drawn side by side, what every completed score reads as nought is
exactly what strong equivalence makes nought: no formal sum of runs is null to the scores and not to the contexts. -/
theorem linear_score_separation (X : Formal n) : X ∈ nullCont eps T ↔ X ∈ nullScore eps := by
  have k := fun A B => (strongly_equivalent_exactly_when_scored_alike eps heps T hT A B).2
  rw [nullScore_iff eps heps]
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem X h => obtain ⟨S, S', h, rfl⟩ := h; rw [map_sub, mat_fam, mat_fam, (k _ _).1 h, sub_self]
    | zero => simp
    | add X Y _ _ hX hY => rw [map_add, hX, hY, add_zero]
    | smul r X _ hX => rw [map_smul, hX, smul_zero]
  · intro h
    obtain ⟨R, matR, inR⟩ := every_doubled_map_is_a_formal_sums (n := n)
    have null : ∀ Y ∈ famDiff n, mat n Y = 0 → Y ∈ nullCont eps T := by
      rintro _ ⟨S, S', rfl⟩ h
      refine Submodule.subset_span ⟨S, S', (k _ _).2 ?_, rfl⟩
      rwa [map_sub, mat_fam, mat_fam, sub_eq_zero] at h
    have one : ∀ w : List (RMove n), (2 : ℝ) • run w - R (ract w) ∈ nullCont eps T := by
      intro w
      refine null _ ((famDiff n).sub_mem ?_ ?_) ?_
      · exact ⟨[w, w], [], by rw [two_smul]; simp [fam]⟩
      · rw [← ractZ_map]; exact inR _
      · rw [map_sub, matR, map_smul, mat_run, sub_self]
    have all : ∀ Y : Formal n, (2 : ℝ) • Y - R (mat n Y) ∈ nullCont eps T := by
      intro Y
      induction every_formal_sum_is_of_runs Y using Submodule.span_induction with
      | mem Y h => obtain ⟨w, rfl⟩ := h; rw [mat_run]; exact one w
      | zero => simp
      | add Y Z _ _ hY hZ =>
          have := Submodule.add_mem _ hY hZ
          convert this using 1
          rw [map_add, map_add, smul_add]; abel
      | smul r Y _ hY =>
          have := Submodule.smul_mem _ r hY
          convert this using 1
          rw [map_smul, map_smul, smul_sub, smul_comm]
    have := all X
    rw [h, map_zero, sub_zero] at this
    have h2 := Submodule.smul_mem _ (1 / 2 : ℝ) this
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h2

/-- **7. Without families it fails.** Take strong equivalence of single runs alone, and add runs only by bookkeeping. Then
a run and the same run turned right round, added, are nought to every completed score, and are no combination of
differences of equivalent runs. So drawing side by side is what makes the separation hold. -/
theorem without_families_separation_fails :
    ∃ X : Formal n, X ∈ nullScore eps ∧
      X ∉ Submodule.span ℝ {Y | ∃ w w' : List (RMove n), StrongEq eps T [w] [w'] ∧ Y = run w - run w'} := by
  obtain ⟨t, ht⟩ := the_turn_right_round_is_a_run (n := n)
  have h0 : mat n (run [] + run t) = 0 := by rw [map_add, mat_run, mat_run, ht]; simp [ract]
  refine ⟨run [] + run t, ?_, fun h => ?_⟩
  · simp only [nullScore, Submodule.mem_iInf, LinearMap.mem_ker]
    intro e p; simp [formalScore, h0]
  · let count : Formal n →ₐ[ℝ] ℝ := MonoidAlgebra.lift ℝ _ _ 1
    have c1 : ∀ w : List (RMove n), count (run w) = 1 := fun w => by simp [count, run]
    have : ∀ Y ∈ Submodule.span ℝ {Y | ∃ w w' : List (RMove n), StrongEq eps T [w] [w'] ∧ Y = run w - run w'}, count Y = 0 := by
      intro Y hY
      induction hY using Submodule.span_induction with
      | mem Y h => obtain ⟨w, w', _, rfl⟩ := h; rw [map_sub, c1, c1, sub_self]
      | zero => simp
      | add Y Z _ _ hY hZ => rw [map_add, hY, hZ, add_zero]
      | smul r Y _ hY => rw [map_smul, hY, smul_zero]
    have h2 := this _ h
    rw [map_add, c1, c1] at h2
    norm_num at h2

theorem run_append (w w' : List (RMove n)) : run (w ++ w') = run w * run w' := by
  simp only [run, FreeMonoid.ofList_append, map_mul]

theorem walkBack_run (w : List (RMove n)) : walkBack n (run w) = MulOpposite.op (run (rwalkBack w)) := by
  rw [walkBack, run, MonoidAlgebra.lift_of]
  induction w with
  | nil => rfl
  | cons k w ih =>
      rw [FreeMonoid.ofList_cons, map_mul, ih, FreeMonoid.lift_eval_of, rwalkBack, run_append, MulOpposite.op_mul]

/-- On the readout it is the adjoint. -/
theorem the_adjoint_is_the_walk_back (X : Formal n) : mat n (walkBack n X).unop = (mat n X)ᴴ := by
  induction every_formal_sum_is_of_runs X using Submodule.span_induction with
  | mem Y h =>
      obtain ⟨w, rfl⟩ := h
      rw [walkBack_run, MulOpposite.unop_op, mat_run, mat_run, ← ractZ_map, ← ractZ_map, ← the_adjoint_of_a_runs_map_is_its_walk_back,
        conjTranspose_map _ toComplex_semiconj]
  | zero => simp
  | add Y Z _ _ hY hZ => rw [map_add, MulOpposite.unop_add, map_add, hY, hZ, map_add, conjTranspose_add]
  | smul r Y _ hY =>
      rw [map_smul, MulOpposite.unop_smul, map_smul, hY, map_smul, conjTranspose_smul]; simp

include heps hT in
/-- **8. The null space is a two-sided ideal that walking back keeps, and it is not everything.** -/
theorem the_null_space_is_an_ideal (hn : 1 ≤ n) :
    (∀ X ∈ nullCont eps T, ∀ L R : Formal n, L * X * R ∈ nullCont eps T) ∧
      (∀ X ∈ nullCont eps T, (walkBack n X).unop ∈ nullCont eps T) ∧ (1 : Formal n) ∉ nullCont eps T := by
  have k : ∀ X, X ∈ nullCont eps T ↔ mat n X = 0 := fun X =>
    (linear_score_separation eps heps T hT X).trans (nullScore_iff eps heps X)
  refine ⟨fun X hX L R => ?_, fun X hX => ?_, fun h => ?_⟩
  · rw [k] at hX ⊢; rw [map_mul, map_mul, hX]; simp
  · rw [k] at hX ⊢; rw [the_adjoint_is_the_walk_back, hX, conjTranspose_zero]
  · rw [k, map_one] at h
    have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp at this

theorem mat_onto : Function.Surjective (mat n) := by
  intro M
  obtain ⟨R, hR, _⟩ := every_doubled_map_is_a_formal_sums (n := n)
  exact ⟨(1 / 2 : ℝ) • R M, by rw [map_smul, hR, smul_smul]; norm_num⟩

include heps hT in
/-- **9. The closed-readout quotient is all the `n` by `n` complex matrices.** The matrix of a formal sum is onto, takes
composition to product, doing nothing to the unit and walking back to the adjoint, and its null elements are exactly the
readout-null ones. Every algebra map that is nought on them passes through it in one way, so it is Paper 5's quotient;
and so does every completed score. -/
theorem the_closed_readout_quotient :
    Function.Surjective (mat n) ∧ (∀ X, mat n X = 0 ↔ X ∈ nullCont eps T) ∧
      (∀ X, mat n (walkBack n X).unop = (mat n X)ᴴ) ∧
      (∀ (B : Type) [Ring B] [Algebra ℝ B] (f : Formal n →ₐ[ℝ] B), (∀ X ∈ nullCont eps T, f X = 0) →
        ∃! g : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] B, ∀ X, g (mat n X) = f X) ∧
      ∀ e p : Outs n, ∃! g : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ, ∀ S, g (runNum S) = runScore eps T [e] S [p] := by
  have k : ∀ X, X ∈ nullCont eps T ↔ mat n X = 0 := fun X =>
    (linear_score_separation eps heps T hT X).trans (nullScore_iff eps heps X)
  refine ⟨mat_onto, fun X => (k X).symm, the_adjoint_is_the_walk_back, ?_, fun e p => ?_⟩
  · intro B _ _ f hf
    have same : ∀ X Y, mat n X = mat n Y → f X = f Y := fun X Y h => by
      rw [← sub_eq_zero, ← map_sub]; exact hf _ ((k _).2 (by rw [map_sub, h, sub_self]))
    choose s hs using mat_onto (n := n)
    let g : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] B :=
      { toFun := fun M => f (s M)
        map_one' := (same _ 1 (by rw [hs, map_one])).trans (map_one f)
        map_mul' := fun M N => (same _ (s M * s N) (by rw [hs, map_mul, hs, hs])).trans (map_mul f _ _)
        map_zero' := (same _ 0 (by rw [hs, map_zero])).trans (map_zero f)
        map_add' := fun M N => (same _ (s M + s N) (by rw [hs, map_add, hs, hs])).trans (map_add f _ _)
        commutes' := fun r => (same _ (algebraMap ℝ _ r) (by rw [hs, AlgHom.commutes])).trans (f.commutes r) }
    refine ⟨g, fun X => same _ _ (hs _), fun g' h' => ?_⟩
    refine AlgHom.ext fun M => ?_
    obtain ⟨X, rfl⟩ := mat_onto M
    rw [h']; exact (same _ _ (hs _)).symm
  · refine ⟨eps • twoEnded (phases p) (phases e), fun S => ?_, fun g' h' => ?_⟩
    · rw [runScore_eq eps T hT]; simp [famNum]
    · refine LinearMap.ext fun M => ?_
      obtain ⟨X, rfl⟩ := mat_onto M
      induction every_formal_sum_is_of_runs X using Submodule.span_induction with
      | mem Y h =>
          obtain ⟨w, rfl⟩ := h
          have := h' [w]
          rw [runScore_eq eps T hT] at this
          rw [mat_run]
          simpa [runNum, famNum] using this
      | zero => simp
      | add Y Z _ _ hY hZ => simp only [map_add, hY, hZ]
      | smul r Y _ hY => simp only [map_smul, hY]

end APFSib.K2OnTheOccupant
