/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K1s_end_on_n_rings_the_occupants_score_of_a_test_on_a_preparation_meets_K1s_three_hypotheses_and_with_the_reading_across_the_common_knock_is_its_hermitian_product
title: K1's end on n rings: the occupant's score of a test on a preparation meets K1's three hypotheses, and with the
 reading across the common knock it is the hermitian product
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 06:40 ("do k1"), to Sib's proposal of 06:33: K1's end of record on the
 occupant, on the carrier of K2's readout end. K1's hypotheses are Paper 5's, as the master types them
 (Def_APFPaper5_K1_OrderedScore: IsBilinear, IsNondegenerate, Linearizes, FaithfulNonnegDiagonal, ledgerForm,
 orientationForm). Imported: the master's K2 readout on n rings (the adjoint of a run is its walk back) and K2
 clause 7 on n rings (every run's matrix is unitary).
status: PROVED (standard axioms).
statement: in words. Numbers are on the occupant's n rings, read on the raw form (record 165).
 1. The score of a test on a preparation, read at the unit, is real-bilinear (K1's clause 2).
 2. It is nondegenerate on both sides.
 3. With the identity as the boundary-role exchange, its diagonal is nonnegative and nought only at nought
    (K1's clause 3).
 4. The occupant's score of a completed word (prepare by one run from ring r, walk another back, read the state at
    ring r) is the pairing of the two runs' classes (K1's clause 1, Linearizes).
 5. The classes runs make from one ring span the numbers on the n rings as a real space. One exchange carries
    ring r's unit number to ring j's; a knock after it gives i on ring j.
 6. The ledger form of the score is the score itself.
 7. Read at the unit, the score has no orientation part.
 8. The common knock, the run that knocks every ring once, is multiplication by i.
 9. The reading across the common knock is the score with the preparation knocked.
 10. The reading across the common knock is alternating.
 11. The two readings assemble the hermitian product: e-star times p is the score minus i times the reading across
    the common knock.
 12. Every run keeps both readings.
 13. The diagonal of the score is the state at the number reading the unit, K2's certain effect.
 14. (K1's end on n rings.) Items 1, 2, 3, 4, 5, 10 and 11 together.
note: What it shows, and what it does not. On the carrier of K2's readout end, K1's three hypotheses hold of the
 occupant's own score, and the score's spaces are spanned by the classes the occupant's runs make. Clause 2 holds
 because the score is read on the raw form, which is record 165's reading: it is not derived from records. The
 orientation form of the score at the unit is nought; the alternating part K1 leaves room for is carried by the
 reading across the common knock, the same J as K3's descent, so the score and that reading are the real and
 imaginary parts of the hermitian product. It does not show: that the occupant's records (record 153) are read by
 this score; K1's table on records, whose last sentence (row 393, an output is party to no record but its own) stays
 open; K1 for an arbitrary fragment. No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K1OnNRingsTheScoreOfATestOnAPreparationAtTheUnitTheReadingAcrossTheCommonKnockAndTheClassesRunsMakeFromOneRing
import Theorems.Thm_APFSib_K2_clause_7_on_n_rings_two_runs_are_told_apart_by_a_completed_context_exactly_when_they_differ_by_more_than_a_common_phase_and_states_alone_do_not_separate

set_option autoImplicit false

namespace APFSib.K1OnNRings

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K2Readout APFPaper5.K1 Matrix Complex

variable {n : ℕ}

/-- The score as a sum over the rings. -/
theorem score_eq (e p : Fin n → ℂ) : score e p = ∑ i, (star (e i) * p i).re := by
  simp [score, twoEnded, dotProduct, Complex.re_sum]

/-- Each ring's term of the score is symmetric. -/
theorem term_symm (a b : ℂ) : (star a * b).re = (star b * a).re := by
  simp [Complex.mul_re]; ring

/-- The diagonal of the score is the size of the number. -/
theorem score_self (x : Fin n → ℂ) : score x x = ∑ i, Complex.normSq (x i) := by
  rw [score_eq]; refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re, Complex.normSq_apply]

/-- 1. K1's clause 2 on the occupant: the score is real-bilinear. -/
theorem the_score_is_bilinear : IsBilinear (score (n := n)) := by
  refine ⟨fun e e' p => ?_, fun r e p => ?_, fun e p p' => ?_, fun r e p => ?_⟩
  · simp only [score_eq, Pi.add_apply, star_add, add_mul, Complex.add_re, Finset.sum_add_distrib]
  · simp only [score_eq, Pi.smul_apply, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
      mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum]
  · simp only [score_eq, Pi.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib]
  · simp only [score_eq, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, Complex.re_ofReal_mul]

/-- The score's diagonal is nought only at nought. -/
theorem score_self_eq_zero (x : Fin n → ℂ) (h : score x x = 0) : x = 0 := by
  rw [score_self] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (x i)).1 h
  funext i; exact Complex.normSq_eq_zero.1 (h' i (Finset.mem_univ i))

/-- 2. The score is nondegenerate on both sides. -/
theorem the_score_is_nondegenerate : IsNondegenerate (score (n := n)) := by
  refine ⟨fun e h => score_self_eq_zero e (h e), fun p h => score_self_eq_zero p (h p)⟩

/-- 3. K1's clause 3 on the occupant, with the identity as the boundary-role exchange: the diagonal is
nonnegative and nought only at nought. -/
theorem the_diagonal_is_faithful_and_nonnegative :
    FaithfulNonnegDiagonal (score (n := n)) (LinearEquiv.refl ℝ (Fin n → ℂ)) := by
  refine ⟨fun x => ?_, fun x h => score_self_eq_zero x h⟩
  simp only [LinearEquiv.refl_apply, score_self]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)

/-- 4. K1's clause 1 on the occupant: the score of a completed word, prepared by one run from a ring and read
after walking another back, is the pairing of the two runs' classes. -/
theorem the_score_of_a_completed_word_is_the_pairing_of_its_classes (r : Fin n) :
    Linearizes (wordScore r) (runClass r) (runClass r) (score (n := n)) := by
  intro v w
  simp only [score, wordScore, state, runClass, twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec]
  rw [← the_adjoint_of_a_runs_matrix_is_its_walk_back, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- A run of one exchange carries ring `r`'s unit number to ring `j`'s. -/
theorem exch_single (r j : Fin n) :
    runClass r [RMove.exch (Equiv.swap r j)] = Pi.single j 1 := by
  funext a
  simp only [runClass, ract, rmat, P, Matrix.mul_one, mulVec, dotProduct, of_apply, Pi.single_apply]
  by_cases ha : a = j
  · subst ha; simp [Equiv.swap_apply_right]
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = Equiv.swap r j a
    · subst hb
      have : Equiv.swap r j a ≠ r := by
        intro h; apply ha
        have := congrArg (Equiv.swap r j) h; simpa using this
      simp [this]
    · simp [hb]

/-- A knock after the exchange carries ring `r`'s unit number to `i` on ring `j`. -/
theorem knock_exch_single (r j : Fin n) :
    runClass r [RMove.knock j, RMove.exch (Equiv.swap r j)] = Pi.single j I := by
  have h := exch_single r j
  simp only [runClass, ract, rmat, Matrix.mul_one] at h ⊢
  rw [← mulVec_mulVec, h]
  funext a
  simp [D, mulVec_diagonal, Pi.single_apply, Function.update_apply]
  split_ifs <;> simp_all

/-- 5. The classes the runs make from one ring span the numbers on the n rings as a real space. -/
theorem the_classes_runs_make_from_one_ring_span (r : Fin n) :
    Submodule.span ℝ (Set.range (runClass r)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ j, ((x j).re • (Pi.single j (1 : ℂ) : Fin n → ℂ) + (x j).im • (Pi.single j I : Fin n → ℂ)) := by
    funext a
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, Complex.real_smul]
    simp only [mul_ite, mul_one, mul_zero, ite_add_ite, add_zero]
    rw [Finset.sum_ite_eq]
    simp [Complex.re_add_im]
  rw [hx]
  refine Submodule.sum_mem _ fun j _ => Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span ⟨_, exch_single r j⟩
  · exact Submodule.subset_span ⟨_, knock_exch_single r j⟩

/-- 6. The ledger form of the occupant's score is the score itself. -/
theorem the_ledger_form_is_the_score (x y : Fin n → ℂ) :
    ledgerForm score (LinearEquiv.refl ℝ (Fin n → ℂ)) x y = score x y := by
  simp only [ledgerForm, LinearEquiv.refl_apply, score_eq]
  rw [Finset.sum_congr rfl fun i _ => term_symm (y i) (x i)]; ring

/-- 7. Read at the unit, the score has no orientation part. -/
theorem the_orientation_form_at_the_unit_is_nought (x y : Fin n → ℂ) :
    orientationForm score (LinearEquiv.refl ℝ (Fin n → ℂ)) x y = 0 := by
  simp only [orientationForm, LinearEquiv.refl_apply, score_eq]
  rw [Finset.sum_congr rfl fun i _ => term_symm (y i) (x i)]; ring

/-- The run of knocks along a list is the diagonal with `i` to the number of times each ring is knocked. -/
theorem ract_knocks (l : List (Fin n)) :
    ract (l.map RMove.knock) = diagonal fun a => I ^ l.count a := by
  induction l with
  | nil => simp [ract]
  | cons k l ih =>
    simp only [List.map_cons, ract, rmat, ih, D, diagonal_mul_diagonal, List.count_cons]
    congr 1; funext a
    by_cases h : a = k
    · subst h; simp [pow_succ, mul_comm]
    · simp [h, Ne.symm h]

/-- 8. The common knock, the run that knocks every ring once, is multiplication by `i`. -/
theorem the_common_knock_is_i (n : ℕ) : commonKnock n = I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [commonKnock, ract_knocks, smul_one_eq_diagonal]
  congr 1; funext a
  rw [List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange a), pow_one]

/-- 9. The reading across the common knock is the score with the preparation knocked. -/
theorem the_reading_across_the_knock_is_the_score_of_the_knocked_preparation (e p : Fin n → ℂ) :
    acrossKnock e p = score e (commonKnock n *ᵥ p) := by
  simp [acrossKnock, score, twoEnded]

/-- 10. The reading across the common knock is alternating. -/
theorem acrossKnock_eq (e p : Fin n → ℂ) : acrossKnock e p = - ∑ i, (star (e i) * p i).im := by
  simp [acrossKnock, the_common_knock_is_i, twoEnded, smul_mulVec, dotProduct, Complex.re_sum]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem the_reading_across_the_knock_is_alternating (e p : Fin n → ℂ) :
    acrossKnock e p = - acrossKnock p e := by
  rw [acrossKnock_eq, acrossKnock_eq, neg_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_im]; ring

/-- 11. The two readings assemble the hermitian product: e-star times p is the score minus `i` times the
reading across the common knock. -/
theorem the_hermitian_product_is_the_score_and_the_reading_across_the_knock (e p : Fin n → ℂ) :
    star e ⬝ᵥ p = (score e p : ℂ) - I * acrossKnock e p := by
  simp only [acrossKnock, score, the_common_knock_is_i, twoEnded, LinearMap.coe_mk, AddHom.coe_mk, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- 12. Every run keeps both readings. -/
theorem every_run_keeps_the_score (w : List (RMove n)) (e p : Fin n → ℂ) :
    score (ract w *ᵥ e) (ract w *ᵥ p) = score e p := by
  simp only [score, twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec]
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ract_unitary, one_mulVec]

theorem every_run_keeps_the_reading_across_the_knock (w : List (RMove n)) (e p : Fin n → ℂ) :
    acrossKnock (ract w *ᵥ e) (ract w *ᵥ p) = acrossKnock e p := by
  rw [the_reading_across_the_knock_is_the_score_of_the_knocked_preparation,
    the_reading_across_the_knock_is_the_score_of_the_knocked_preparation, the_common_knock_is_i,
    smul_mulVec, one_mulVec, smul_mulVec, one_mulVec, ← mulVec_smul, every_run_keeps_the_score]

/-- 13. The diagonal of the score is the state at the number reading the unit, K2's certain effect. -/
theorem the_diagonal_is_the_states_reading_of_the_unit (x : Fin n → ℂ) : score x x = state x 1 := rfl

/-- **K1's end on n rings.** On the numbers of the occupant's n rings, read on the raw form: the score of a test on
a preparation, read at the unit, meets K1's three hypotheses in Paper 5's form (bilinear and nondegenerate;
with the identity as the boundary-role exchange, a faithful nonnegative diagonal; and it linearizes the
occupant's score of a completed word, whose classes, the numbers runs make from one ring, span the space). With
the reading across the common knock, which is alternating, it assembles the hermitian product. -/
theorem the_K1_end_on_n_rings (r : Fin n) :
    IsBilinear (score (n := n)) ∧ IsNondegenerate (score (n := n)) ∧
    FaithfulNonnegDiagonal (score (n := n)) (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
    Linearizes (wordScore r) (runClass r) (runClass r) (score (n := n)) ∧
    Submodule.span ℝ (Set.range (runClass r)) = ⊤ ∧
    (∀ e p : Fin n → ℂ, acrossKnock e p = - acrossKnock p e) ∧
    (∀ e p : Fin n → ℂ, star e ⬝ᵥ p = (score e p : ℂ) - I * acrossKnock e p) :=
  ⟨the_score_is_bilinear, the_score_is_nondegenerate, the_diagonal_is_faithful_and_nonnegative,
    the_score_of_a_completed_word_is_the_pairing_of_its_classes r, the_classes_runs_make_from_one_ring_span r,
    the_reading_across_the_knock_is_alternating, the_hermitian_product_is_the_score_and_the_reading_across_the_knock⟩

end APFSib.K1OnNRings
