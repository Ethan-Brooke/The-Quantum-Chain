/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K1s_end_on_tallies_the_score_read_from_tallies_numbers_meets_K1s_three_hypotheses_and_linearizes_the_occupants_score_of_a_completed_word_no_twoEnded_or_state
title: K1's end on tallies: the score read from tallies' numbers meets K1's three hypotheses and linearizes the
 occupant's score of a completed word, with no twoEnded or state
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: MSG builder 341 (12:12), on the author's word of 12:10; the author to Sib, 12:13: "you have work from
 builder". Asked: K1's end restated on tallies, the last step to 11 under R 184. Used: this packet's tallies
 theorems (the adjoint of a run's map is its walk back; the Gaussian-integer cast respects the mirror) and the
 bridge to Sib 399; the master's numN_parts and a_knocked_tallys_number_is_i_times.
status: PROVED (standard axioms).
statement: in words. Numbers on n rings, the real span of tallies' numbers.
 1. At Gaussian-integer numbers, the score is K2's restated score at the unit.
 2. The score is real-bilinear (K1's clause 2) and nondegenerate on both sides.
 3. With the identity as the boundary-role exchange, its diagonal is nonnegative and nought only at nought (K1's
    clause 3).
 4. The occupant's score of a completed word, read on tallies, is the pairing of the two runs' classes (K1's
    clause 1, Linearizes).
 5. The classes runs make from one ring's unit number span the real space: one exchange gives ring j's unit, a
    knock after it gives i on ring j.
 6. The reading across the common knock is alternating, and with the score it assembles the hermitian product.
 7. The tallies' numbers are, ring by ring, exactly the multiples of 1 + i (the step MSG sib 413 left untyped).
 8. On tallies' numbers, the reading across the common knock is the score with the second tally knocked.
 9. the_K1_end_on_tallies collects 1 to 6.
note: What it shows. K1's end, as row 905 states it on n rings, holds read on tallies, and neither statement nor
 proof uses the master's twoEnded, state or scores; the classes are Gaussian-integer numbers and the occupant's word
 score is read with readZ. The end does not need item 7: it reads Gaussian-integer numbers through scoreZ, as
 reading A (R 184) reads them. Item 7 says which of those numbers are tallies' numbers, for reading them through
 Sib 399's product. It does not show that K1's reading is the physical one, or that record 165 leaves (the count
 walk's and the author's question).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K1OnTalliesTheScoreOnTheRealSpanOfTalliesNumbersTheReadingAcrossTheKnockTheClassesRunsMakeFromOneRingAndTheWordScoreReadOnTallies
import Theorems.Thm_APFSib_K2_on_tallies_over_the_gaussian_integers_K2s_ends_restated_without_the_masters_two_ended_score_state_or_scores_runs_told_apart_the_order_and_the_soundness_read_on_tallies
import Theorems.Thm_APFSib_K2_on_tallies_the_score_K2_reads_is_the_hermitian_product_of_tallies_that_K1s_table_on_records_and_the_knock_build_in_Sib_399

set_option autoImplicit false

namespace APFSib.K1OnTallies

open APFOccupant.RingWordsSpread APFOccupant.AnyRings APFSib.K2Readout APFSib.K2OnTallies APFPaper5.K1 Matrix Complex

variable {n : ℕ}

theorem toC_star (z : GaussianInt) : GaussianInt.toComplex (star z) = star (GaussianInt.toComplex z) :=
  toComplex_semiconj z

/-- The score on the real span, at Gaussian-integer numbers, is K2's restated score at the unit. -/
theorem the_score_on_gaussian_numbers_is_K2s_restated_score (x y : Fin n → GaussianInt) :
    scoreT (fun i => GaussianInt.toComplex (y i)) (fun i => GaussianInt.toComplex (x i)) = (scoreZ x y 1 : ℝ) := by
  have h : ((scoreZ x y 1 : ℤ) : ℝ) = (GaussianInt.toComplex (star y ⬝ᵥ x)).re := by
    rw [← GaussianInt.intCast_re]; simp [scoreZ]
  rw [h, scoreT, dotProduct, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, map_mul, toC_star]

theorem term_symm (a b : ℂ) : (star a * b).re = (star b * a).re := by
  simp [Complex.mul_re]; ring

theorem scoreT_self (x : Fin n → ℂ) : scoreT x x = ∑ i, Complex.normSq (x i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re, Complex.normSq_apply]

/-- 1. K1's clause 2 on tallies: the score is real-bilinear. -/
theorem the_score_on_tallies_is_bilinear : IsBilinear (scoreT (n := n)) := by
  refine ⟨fun e e' p => ?_, fun r e p => ?_, fun e p p' => ?_, fun r e p => ?_⟩
  · simp only [scoreT, Pi.add_apply, star_add, add_mul, Complex.add_re, Finset.sum_add_distrib]
  · simp only [scoreT, Pi.smul_apply, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
      mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum]
  · simp only [scoreT, Pi.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib]
  · simp only [scoreT, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, Complex.re_ofReal_mul]

theorem scoreT_self_eq_zero (x : Fin n → ℂ) (h : scoreT x x = 0) : x = 0 := by
  rw [scoreT_self] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (x i)).1 h
  funext i; exact Complex.normSq_eq_zero.1 (h' i (Finset.mem_univ i))

/-- 2. The score on tallies is nondegenerate on both sides. -/
theorem the_score_on_tallies_is_nondegenerate : IsNondegenerate (scoreT (n := n)) :=
  ⟨fun e h => scoreT_self_eq_zero e (h e), fun p h => scoreT_self_eq_zero p (h p)⟩

/-- 3. K1's clause 3 on tallies, with the identity as the boundary-role exchange. -/
theorem the_diagonal_on_tallies_is_faithful_and_nonnegative :
    FaithfulNonnegDiagonal (scoreT (n := n)) (LinearEquiv.refl ℝ (Fin n → ℂ)) := by
  refine ⟨fun x => ?_, fun x h => scoreT_self_eq_zero x h⟩
  simp only [LinearEquiv.refl_apply, scoreT_self]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)

/-- 4. K1's clause 1 on tallies: the occupant's score of a completed word, read on tallies, is the pairing of the two
runs' classes. -/
theorem the_score_of_a_completed_word_on_tallies_is_the_pairing_of_its_classes (r : Fin n) :
    Linearizes (fun v w => (wordScoreZ r v w : ℝ)) (classT r) (classT r) (scoreT (n := n)) := by
  intro v w
  show scoreT (fun i => GaussianInt.toComplex (classZ r v i)) (fun i => GaussianInt.toComplex (classZ r w i)) = _
  rw [the_score_on_gaussian_numbers_is_K2s_restated_score]
  congr 1
  simp only [scoreZ, wordScoreZ, readZ, one_mulVec, classZ]
  rw [← the_adjoint_of_a_runs_map_is_its_walk_back, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

theorem classZ_exch (r j : Fin n) : classZ r [RMove.exch (Equiv.swap r j)] = Pi.single j 1 := by
  funext a
  simp only [classZ, ractZ, rmatZ, Matrix.mul_one, mulVec, dotProduct, of_apply, Pi.single_apply]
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

theorem classZ_knock_exch (r j : Fin n) :
    classZ r [RMove.knock j, RMove.exch (Equiv.swap r j)] = Pi.single j ⟨0, 1⟩ := by
  have h := classZ_exch r j
  simp only [classZ, ractZ, Matrix.mul_one] at h ⊢
  rw [← mulVec_mulVec, h]
  funext a
  simp only [rmatZ, mulVec_diagonal, Pi.single_apply, Function.update_apply]
  split_ifs <;> simp_all

/-- 5. The classes runs make from one ring's unit number span the real space. -/
theorem the_classes_on_tallies_span (r : Fin n) : Submodule.span ℝ (Set.range (classT r)) = ⊤ := by
  have e1 : ∀ j, classT r [RMove.exch (Equiv.swap r j)] = (Pi.single j (1 : ℂ) : Fin n → ℂ) := by
    intro j; funext a; simp only [classT, classZ_exch, Pi.single_apply]; split_ifs <;> simp
  have eI : ∀ j, classT r [RMove.knock j, RMove.exch (Equiv.swap r j)] = (Pi.single j I : Fin n → ℂ) := by
    intro j; funext a; simp only [classT, classZ_knock_exch, Pi.single_apply]
    split_ifs
    · apply Complex.ext <;> simp
    · simp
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
  · exact Submodule.subset_span ⟨_, e1 j⟩
  · exact Submodule.subset_span ⟨_, eI j⟩

theorem acrossKnockT_eq (e p : Fin n → ℂ) : acrossKnockT e p = - ∑ i, (star (e i) * p i).im := by
  simp only [acrossKnockT, scoreT]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.mul_re, Complex.I_re, Complex.I_im]; ring

/-- 6. The reading across the common knock is alternating. -/
theorem the_reading_across_the_knock_on_tallies_is_alternating (e p : Fin n → ℂ) :
    acrossKnockT e p = - acrossKnockT p e := by
  rw [acrossKnockT_eq, acrossKnockT_eq, neg_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_im]; ring

/-- 7. The two readings assemble the hermitian product. -/
theorem the_hermitian_product_on_tallies (e p : Fin n → ℂ) :
    star e ⬝ᵥ p = (scoreT e p : ℂ) - I * acrossKnockT e p := by
  rw [acrossKnockT_eq, scoreT]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_neg, mul_neg, sub_neg_eq_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply Complex.ext <;> simp

/-- **The tallies' numbers are, ring by ring, the multiples of 1 + i.** (The step MSG sib 413 left untyped.) -/
theorem the_tallies_numbers_are_the_multiples_of_one_plus_i (z : Fin n → GaussianInt) :
    (∃ t : WayN n → ℤ, numN t = z) ↔ ∀ k, (⟨1, 1⟩ : GaussianInt) ∣ z k := by
  constructor
  · rintro ⟨t, rfl⟩ k
    obtain ⟨p1, p2⟩ := numN_parts t k
    refine ⟨⟨t (k, false, false) - t (k, true, true), t (k, true, false) - t (k, false, true)⟩, ?_⟩
    apply Zsqrtd.ext
    · rw [p1]; simp; ring
    · rw [p2]; simp; ring
  · intro h
    choose w hw using h
    refine ⟨fun v => if v.2 = (false, false) then (w v.1).re else if v.2 = (true, false) then (w v.1).im else 0,
      funext fun k => ?_⟩
    obtain ⟨p1, p2⟩ := numN_parts (fun v => if v.2 = (false, false) then (w v.1).re
      else if v.2 = (true, false) then (w v.1).im else 0) k
    rw [hw k]
    apply Zsqrtd.ext
    · rw [p1]; simp; ring
    · rw [p2]; simp; ring

/-- On tallies' numbers, the reading across the common knock is the score with the second tally knocked. -/
theorem the_reading_across_the_knock_on_tallies_is_the_score_with_a_tally_knocked (t t' : WayN n → ℤ) :
    acrossKnockT (fun i => GaussianInt.toComplex (numN t i)) (fun i => GaussianInt.toComplex (numN t' i)) =
      scoreT (fun i => GaussianInt.toComplex (numN t i)) (fun i => GaussianInt.toComplex (numN (knockedN t') i)) := by
  rw [acrossKnockT, a_knocked_tallys_number_is_i_times]
  congr 1
  funext i
  rw [map_mul]
  congr 1
  rw [GaussianInt.toComplex_def']
  simp

/-- **K1's end on tallies.** On the real span of the numbers on n rings, the score read from tallies' numbers meets
K1's three hypotheses in Paper 5's form: bilinear and nondegenerate; with the identity as the boundary-role exchange, a
faithful nonnegative diagonal; and it linearizes the occupant's score of a completed word read on tallies, whose
classes span the space. With the reading across the common knock, which is alternating, it assembles the hermitian
product. At Gaussian-integer numbers it is K2's restated score. Neither statement nor proof uses the master's
twoEnded, state or scores. -/
theorem the_K1_end_on_tallies (r : Fin n) :
    IsBilinear (scoreT (n := n)) ∧ IsNondegenerate (scoreT (n := n)) ∧
    FaithfulNonnegDiagonal (scoreT (n := n)) (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
    Linearizes (fun v w => (wordScoreZ r v w : ℝ)) (classT r) (classT r) (scoreT (n := n)) ∧
    Submodule.span ℝ (Set.range (classT r)) = ⊤ ∧
    (∀ e p : Fin n → ℂ, acrossKnockT e p = - acrossKnockT p e) ∧
    (∀ e p : Fin n → ℂ, star e ⬝ᵥ p = (scoreT e p : ℂ) - I * acrossKnockT e p) ∧
    (∀ x y : Fin n → GaussianInt, scoreT (fun i => GaussianInt.toComplex (y i))
      (fun i => GaussianInt.toComplex (x i)) = (scoreZ x y 1 : ℝ)) :=
  ⟨the_score_on_tallies_is_bilinear, the_score_on_tallies_is_nondegenerate,
    the_diagonal_on_tallies_is_faithful_and_nonnegative,
    the_score_of_a_completed_word_on_tallies_is_the_pairing_of_its_classes r, the_classes_on_tallies_span r,
    the_reading_across_the_knock_on_tallies_is_alternating, the_hermitian_product_on_tallies,
    the_score_on_gaussian_numbers_is_K2s_restated_score⟩

end APFSib.K1OnTallies
