/-
name: APFSib_states_and_events_of_two_members_of_one_context_have_the_tensor_products_of_their_matrices_and_the_frame_between_them_is_unitary
title: States and events of two members of one context have the tensor products of their matrices, and the frame between them is unitary
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. a_state_of_each_is_a_state_of_both, backOf_both: a state of each, and an event of each, done together, have the tensor products as their matrices.
 2. frame_facts: the frame between pairs of rings and the context's own rings is unitary, and carries the one form to the other.
note: Two members of one context, as in record 257. No premise on two occupants at one place is used. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_WhatTwoMembersMakeTogetherTheirStatesAndEventsDoneTogetherAndTheFrameBetweenTheirPairsAndTheContextsRings
import Theorems.Thm_APFSib_every_density_every_finite_measurement_and_every_channel_is_approached_by_the_fragments_states_questions_and_changes_so_the_far_end_as_ruled_holds

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker TensorProduct

variable {m n : ℕ}

theorem both_eq (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) : both X Y = (X ⊗ₖ Y).submatrix ringAt.symm ringAt.symm := both_together X Y

theorem both_mul (X X' : Matrix (Fin m) (Fin m) ℂ) (Y Y' : Matrix (Fin n) (Fin n) ℂ) : both X Y * both X' Y' = both (X * X') (Y * Y') := by
  rw [both_eq, both_eq, both_eq, submatrix_mul_equiv, ← mul_kronecker_mul]

theorem both_adj (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) : (both X Y)ᴴ = both Xᴴ Yᴴ := by
  rw [both_eq, both_eq, conjTranspose_submatrix, conjTranspose_kronecker]

theorem both_pos {X : Matrix (Fin m) (Fin m) ℂ} {Y : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) : (both X Y).PosSemidef := by
  obtain ⟨A, rfl⟩ := a_positive_matrix_is_a_square hX
  obtain ⟨B, rfl⟩ := a_positive_matrix_is_a_square hY
  rw [← both_mul, ← both_adj]; exact posSemidef_conjTranspose_mul_self _

theorem both_trace (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) : (both X Y).trace = X.trace * Y.trace := by
  rw [both_eq, ← trace_kronecker]
  exact Equiv.sum_comp ringAt.symm fun p => (X ⊗ₖ Y) p p

theorem both_add_left (X X' : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) : both (X + X') Y = both X Y + both X' Y := by
  rw [both, map_add, add_mul]; rfl

theorem both_add_right (X : Matrix (Fin m) (Fin m) ℂ) (Y Y' : Matrix (Fin n) (Fin n) ℂ) : both X (Y + Y') = both X Y + both X Y' := by
  rw [both, map_add, mul_add]; rfl

theorem both_smul (c d : ℂ) (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) : both (c • X) (d • Y) = (c * d) • both X Y := by
  rw [both, map_smul, map_smul, smul_mul_smul_comm]; rfl

theorem both_zero_left (Y : Matrix (Fin n) (Fin n) ℂ) : both (0 : Matrix (Fin m) (Fin m) ℂ) Y = 0 := by rw [both, map_zero, zero_mul]

theorem both_zero_right (X : Matrix (Fin m) (Fin m) ℂ) : both X (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by rw [both, map_zero, mul_zero]

theorem outerOf_pairs (F : List (List (Outs m))) (G : List (List (Outs n))) : outerOf (pairsKept F G) = both (outerOf F) (outerOf G) := by
  have one : ∀ (P : List (Outs m)) (Q : List (Outs n)), vecMulVec (famNum (pairs P Q)) (star (famNum (pairs P Q))) =
      both (vecMulVec (famNum P) (star (famNum P))) (vecMulVec (famNum Q) (star (famNum Q))) := fun P Q => by
    ext r s
    obtain ⟨⟨i, a⟩, rfl⟩ := ringAt.surjective r
    obtain ⟨⟨j, b⟩, rfl⟩ := ringAt.surjective s
    rw [both_eq, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, kroneckerMap_apply]
    simp only [vecMulVec_apply, Pi.star_apply, pairs_num, star_mul']; ring
  have row : ∀ (P : List (Outs m)) (G : List (List (Outs n))), outerOf (G.map (pairs P)) = both (vecMulVec (famNum P) (star (famNum P))) (outerOf G) := by
    intro P G
    induction G with
    | nil => rw [show outerOf ([] : List (List (Outs n))) = 0 by simp [outerOf], both_zero_right]; simp [outerOf]
    | cons Q G ih => rw [List.map_cons, outerOf_cons, ih, one, outerOf_cons, both_add_right]
  induction F with
  | nil => rw [show outerOf ([] : List (List (Outs m))) = 0 by simp [outerOf], both_zero_left]; simp [pairsKept, outerOf]
  | cons P F ih =>
      rw [show pairsKept (P :: F) G = G.map (pairs P) ++ pairsKept F G from rfl, outerOf_append, ih, row, outerOf_cons, both_add_left]

/-- **10. A state of each is a state of the two,** and its matrix is the two matrices' product. -/
theorem a_state_of_each_is_a_state_of_both (F : Kept m) (G : Kept n) :
    (∃ P ∈ pairsKept F.1 G.1, famNum P ≠ 0) ∧ rho (pairsKept F.1 G.1) = both (rho F.1) (rho G.1) := by
  have a := outerOf_big F.2
  have b := outerOf_big G.2
  have tr : (outerOf (pairsKept F.1 G.1)).trace.re = (outerOf F.1).trace.re * (outerOf G.1).trace.re := by
    rw [outerOf_pairs, both_trace, outerOf_trace_real F.1, outerOf_trace_real G.1, ← Complex.ofReal_mul]; simp only [Complex.ofReal_re]
  refine ⟨some_is_kept fun z => ?_, ?_⟩
  · rw [z] at tr; simp only [trace_zero, Complex.zero_re] at tr; exact (mul_pos a b).ne tr
  · rw [rho, tr, outerOf_pairs, rho, rho, both_smul, Complex.ofReal_mul, mul_inv]

theorem branchOfBoth_num (S : Branch m) (S' : Branch n) : runNum (branchOfBoth S S') = both (runNum S) (runNum S') := by
  rw [branchOfBoth, runNum_through, (runNum_lift S S').1, (runNum_lift S S').2, show runNum ([[]] : Branch (m * n)) = 1 by simp [runNum, ract], mul_one]; rfl

theorem backOf_both (N L N' L' : ℕ) (E : Event m) (E' : Event n) :
    backOf (N * N') (L * L') (eventOfBoth E E') = both (backOf N L E) (backOf N' L' E') := by
  have row : ∀ (S : Branch m) (E' : Event n), ((E'.map (branchOfBoth S)).map fun S => (runNum S)ᴴ * runNum S).sum =
      both ((runNum S)ᴴ * runNum S) (E'.map fun S => (runNum S)ᴴ * runNum S).sum := by
    intro S E'
    induction E' with
    | nil => simp [both_zero_right]
    | cons S' E' ih => rw [List.map_cons, List.map_cons, List.sum_cons, ih, branchOfBoth_num, both_adj, both_mul, List.map_cons, List.sum_cons, both_add_right]
  have all : ((eventOfBoth E E').map fun S => (runNum S)ᴴ * runNum S).sum =
      both (E.map fun S => (runNum S)ᴴ * runNum S).sum (E'.map fun S => (runNum S)ᴴ * runNum S).sum := by
    induction E with
    | nil => simp [eventOfBoth, both_zero_left]
    | cons S E ih =>
        rw [show eventOfBoth (S :: E) E' = E'.map (branchOfBoth S) ++ eventOfBoth E E' from rfl, List.map_append, List.sum_append, row, ih,
          List.map_cons, List.sum_cons, both_add_left]
  rw [backOf, all, backOf, backOf, both_smul]
  congr 1
  rw [← Complex.ofReal_mul]; congr 1
  push_cast; rw [div_mul_div_comm, one_mul]; congr 1; ring

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

theorem frame_facts : (frame m n)ᴴ * frame m n = 1 ∧ frame m n * (frame m n)ᴴ = 1 ∧
    ∀ (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ), both X Y = (frame m n)ᴴ * (X ⊗ₖ Y) * frame m n := by
  refine ⟨?_, ?_, fun X Y => ?_⟩
  · rw [frame, conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, mul_one, submatrix_id_id]
  · rw [frame, conjTranspose_submatrix, conjTranspose_one, show ((1 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ).submatrix ringAt id) *
      (1 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ).submatrix id ringAt = ((1 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) * 1).submatrix ringAt ringAt from
      submatrix_mul_equiv 1 1 _ (Equiv.refl _) _, mul_one, submatrix_one_equiv]
  · rw [both_eq]
    ext r s
    rw [frame, conjTranspose_submatrix, conjTranspose_one, mul_apply]
    simp only [mul_apply, submatrix_apply, id, one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (ringAt.symm s) (fun p _ h => by rw [if_neg fun c => h (by rw [← c, Equiv.symm_apply_apply])]) (by simp)]
    rw [Equiv.apply_symm_apply, if_pos rfl]
    rw [Finset.sum_eq_single (ringAt.symm r) (fun p _ h => by rw [if_neg fun c => h (by rw [c, Equiv.symm_apply_apply])]) (by simp)]
    rw [Equiv.apply_symm_apply, if_pos rfl]

end APFSib.ClosingOnTheOccupant
