/-
name: APFSib_with_every_record_an_answer_what_each_answer_leaves_is_one_vector_whose_size_is_its_share_and_trials_that_leave_the_same_vectors_agree_in_every_later_question
title: With every record an answer, what each answer leaves is one vector whose size is its share, and trials that leave the same vectors agree in every later question
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 One preparation, one apparatus, and one branch to each answer.
 1. branches_that_do: matrices with rational entries are what branches do, all at one reference.
 2. what_is_left, of_vec: an answer leaves one vector, and its share is that vector's size against the preparation's.
 3. nothing_later_tells: if two trials leave the same vector for each answer, then all later question shares agree, answer by answer.
note: The last says that later shares agree. It does not say that no physical record differs (Auditor 293). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_ATrialWithEveryRecordKeptWhatIsAskedAfterAnAnswerAndWhenLaterQuestionsAgreeAnswerByAnswer
import Theorems.Thm_APFSib_with_a_further_condition_on_a_member_held_beside_the_chances_are_the_shares_by_counting_rings_with_each_question_that_is_summed_of_one_branch
import Theorems.Thm_APFSib_rings_that_all_read_alike_are_counted_by_one_branch_that_keeps_some_of_them_and_doing_nothing_returns_the_whole
import Theorems.Thm_APFSib_a_turn_with_rational_entries_carries_one_vector_to_another_of_its_length_and_leaves_a_vector_they_meet_alike_and_each_such_turn_is_one_change_with_one_branch
import Definitions.Def_APFSib_WhatIsAskedOfChancesWhenAnotherMemberIsHeldBeside
import Definitions.Def_APFSib_RingsThatAllReadAlikeAndTheQuestionThatDoesNothing

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n k j : ℕ}

theorem does_adj (L : ℕ) (S : Branch n) : (does L S)ᴴ = (L : ℂ)⁻¹ • (runNum S)ᴴ := by
  rw [does, conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_natCast]

theorem act_does (L : ℕ) (S : Branch n) (X : Matrix (Fin n) (Fin n) ℂ) : actOf 1 L [S] X = does L S * X * (does L S)ᴴ := by
  rw [actOf_apply, does_adj, does]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [smul_mul_assoc, smul_mul_smul_comm]
  congr 1; push_cast; rw [one_mul, one_div, sq, mul_inv]

theorem back_does (L : ℕ) (S : Branch n) : backOf 1 L [S] = (does L S)ᴴ * does L S := by
  rw [backOf_squares, does_adj, does, smul_mul_smul_comm]
  simp only [squares, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [sq, mul_inv]

theorem does_through (L L' : ℕ) (S S' : Branch n) : does (L' * L) (through S' S [[]]) = does L' S' * does L S := by
  rw [does, does, does, runNum_through, smul_mul_smul_comm]
  congr 1
  · push_cast; rw [mul_inv]
  · simp [runNum, ract]

/-- Any finite list of matrices whose entries have rational parts is done by branches, on one scale. -/
theorem branches_that_do {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin n) (Fin n) ℂ) (hr : ∀ i, Rational (K i)) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ S : ι → Branch n, ∀ i, does L (S i) = K i := by
  obtain ⟨D, hD, g, hg⟩ := a_common_scale (fun x : ι × Fin n × Fin n => K x.1 x.2.1 x.2.2) fun x => hr x.1 x.2.1 x.2.2
  choose S hS using fun i => every_doubled_map_is_a_familys (Matrix.of fun a b => g (i, a, b))
  refine ⟨2 * D, by omega, S, fun i => ?_⟩
  have D0 : ((2 * D : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * D ≠ 0 by omega)
  have : runNum (S i) = ((2 * D : ℕ) : ℂ) • K i := by
    rw [hS, two_smul ℤ]; ext a b
    simp only [Matrix.add_apply, Matrix.map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, hg]; push_cast; ring
  rw [does, this, smul_smul, inv_mul_cancel₀ D0, one_smul]

section one_member

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include heps hT in
/-- The shares make up the whole on every state exactly when the branches keep every length. -/
theorem all_iff (L : ℕ) (hL : 1 ≤ L) (S : Fin k → Branch n) :
    (∀ F : Kept n, ∑ o, share eps T 1 L [S o] F.1 = 1) ↔ ∑ o, (does L (S o))ᴴ * does L (S o) = 1 := by
  have a : ∀ F, share eps T 1 L (List.ofFn S) F = ∑ o, share eps T 1 L [S o] F := fun F => by
    simp only [share, List.map_ofFn, List.sum_ofFn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.sum_div, Function.comp]
  have b : backOf 1 L (List.ofFn S) = ∑ o, (does L (S o))ᴴ * does L (S o) := by
    rw [backOf_squares, squares_ofFn, Finset.smul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← back_does, backOf_squares]; simp [squares]
  rw [← b, ← (the_bills_say eps heps T hT 1 L le_rfl hL _).2]
  exact forall_congr' fun F => by rw [a]

theorem rho_alone (P : Prep n) : rho (alone P).1 = (((star (famNum P.1) ⬝ᵥ famNum P.1).re : ℝ) : ℂ)⁻¹ • vecMulVec (famNum P.1) (star (famNum P.1)) := by
  have : outerOf (alone P).1 = vecMulVec (famNum P.1) (star (famNum P.1)) := by
    show outerOf [P.1] = _; rw [outerOf_cons]; simp [outerOf]
  rw [rho, this, trace_vecMulVec, dotProduct_comm]

/-- What an answer leaves is one vector, against the size of the preparation. -/
theorem what_is_left (L : ℕ) (S : Branch n) (P : Prep n) : actOf 1 L [S] (rho (alone P).1) =
    (((star (famNum P.1) ⬝ᵥ famNum P.1).re : ℝ) : ℂ)⁻¹ • vecMulVec (does L S *ᵥ famNum P.1) (star (does L S *ᵥ famNum P.1)) := by
  rw [act_does, rho_alone, mul_smul_comm, smul_mul_assoc, mul_vecMulVec, vecMulVec_mul, star_mulVec]

include heps hT in
theorem of_vec (M : Full eps T k) (P : Prep n) (o : Fin k) : M.of eps T P o =
    (star (does M.L (M.S o) *ᵥ famNum P.1) ⬝ᵥ (does M.L (M.S o) *ᵥ famNum P.1)).re / (star (famNum P.1) ⬝ᵥ famNum P.1).re := by
  rw [Full.of, (the_share_is_a_trace eps heps T hT 1 M.L le_rfl M.hL _ (alone P)).2, what_is_left, trace_smul, trace_vecMulVec, dotProduct_comm (does M.L (M.S o) *ᵥ famNum P.1), smul_eq_mul,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]

include heps hT in
theorem nothing_later_tells (M M' : Full eps T k) (P : Prep n) (h : ∀ o, does M.L (M.S o) *ᵥ famNum P.1 = does M'.L (M'.S o) *ᵥ famNum P.1) :
    NothingLaterTells eps T M M' P P := fun o r => by
  rw [(the_share_is_a_trace eps heps T hT _ _ (Nat.mul_pos r.hN one_pos) (Nat.mul_pos r.hL M.hL) _ (alone P)).2, one_event_after_another, LinearMap.comp_apply,
    (the_share_is_a_trace eps heps T hT _ _ (Nat.mul_pos r.hN one_pos) (Nat.mul_pos r.hL M'.hL) _ (alone P)).2, one_event_after_another, LinearMap.comp_apply,
    what_is_left, what_is_left, h]

end one_member

section two_members

theorem both_ones {m n : ℕ} : both (m := m) (n := n) 1 1 = 1 := by rw [both, map_one, map_one, mul_one]

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

theorem ones_num (m : ℕ) (hm : 1 ≤ m) : famNum (ones m hm).1 = fun _ => (1 : ℂ) := by funext i; simp [ones, famNum, phases, ph]

theorem does_alongside {m : ℕ} (M : Full eps (T n) k) (o : Fin k) : does (M.L * 1) (branchOfBoth (n := m) (M.S o) [[]]) = both (does M.L (M.S o)) 1 := by
  rw [does, does, branchOfBoth_num, both, both, map_smul, smul_mul_assoc, mul_one, show runNum ([[]] : Branch m) = 1 by simp [runNum, ract]]

theorem beside_num {m : ℕ} (P : Prep n) (Q : Prep m) (K : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) (a : Fin m) :
    (both K 1 *ᵥ famNum (besideIt P Q).1) (ringAt (i, a)) = (K *ᵥ famNum P.1) i * famNum Q.1 a := by
  rw [mulVec, dotProduct, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type]
  simp only [both_eq, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply, besideIt, pairs_num]
  rw [mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single a (fun c _ h => by rw [one_apply_ne h.symm]; ring) (by simp), one_apply_eq]; ring

end two_members

end APFSib.ClosingOnTheOccupant
