/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper5_K1_rank_three
title: A mark strictly between two exclusive marks is not a combination of them, and in the three-direction mark space a turn rotates their difference
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33:40-52 (finite score rank; the symmetric part of the score as a ledger form)
 and 3037-3040 (K1); Def_APFPaper5_K1_OrderedScore (IsBilinear). The adopted continuity hypothesis.
consumes_inputs: none as a hypothesis. CONDITIONAL on a bilinear score B on a real space of combinations.
statement: (no_mark_between_in_rank_two) if a + b = 1 and a * a + b * b = 1 then a is 0 or 1.
 (no_mark_between_in_span) let p and p' be exclusive marks of unit self-score. If q is a combination of p and
 p' with unit self-score whose scores against p and p' add to 1, then its score against p is 0 or 1. So a
 mark strictly between needs a third direction.
 (turn_number_in_mark_space) let e, z, w be mutually exclusive directions of self-score 2, with e the total of
 two exclusive marks and z their difference. Let T be additive, homogeneous, score-preserving, fix e, and
 send z to alpha • e + x • z + y • w. Then alpha = 0, x * x + y * y = 1, the score between the mark
 (e + z) / 2 and its turn is (1 + x) / 2, and the score between the opposite mark and that turn is
 (1 - x) / 2.
not_claimed: that the score on combinations is bilinear, or that its diagonal is nonnegative; that the mark
 space has exactly three directions; that a turn fixes the total; that a turn acts additively.
-/
import Definitions.Def_APFPaper5_K1_OrderedScore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace APFPaper5.K1

theorem no_mark_between_in_rank_two (a b : ℝ) (hsum : a + b = 1) (hunit : a * a + b * b = 1) :
    a = 0 ∨ a = 1 := by
  have hb : b = 1 - a := by linarith
  rw [hb] at hunit
  have h : a * (a - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem no_mark_between_in_span (B : V → V → ℝ) (hB : IsBilinear B) (p p' q : V) (a b : ℝ)
    (hpp : B p p = 1) (hp'p' : B p' p' = 1) (hpp' : B p p' = 0) (hp'p : B p' p = 0)
    (hq : q = a • p + b • p') (hqq : B q q = 1) (hnorm : B p q + B p' q = 1) :
    B p q = 0 ∨ B p q = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  have hpq : B p q = a := by
    rw [hq]
    simp only [h3, h4, hpp, hpp']
    ring
  have hp'q : B p' q = b := by
    rw [hq]
    simp only [h3, h4, hp'p, hp'p']
    ring
  have hexp : B q q = a * a + b * b := by
    rw [hq]
    simp only [h1, h2, h3, h4, hpp, hp'p', hpp', hp'p]
    ring
  rw [hexp] at hqq
  rw [hpq, hp'q] at hnorm
  rw [hpq]
  exact no_mark_between_in_rank_two a b hnorm hqq

theorem turn_number_in_mark_space (B : V → V → ℝ) (hB : IsBilinear B) (e z w : V) (T : V → V)
    (alpha x y : ℝ)
    (hee : B e e = 2) (hzz : B z z = 2) (hww : B w w = 2)
    (hez : B e z = 0) (hze : B z e = 0) (hew : B e w = 0) (hwe : B w e = 0)
    (hzw : B z w = 0) (hwz : B w z = 0)
    (hTadd : ∀ a b : V, T (a + b) = T a + T b)
    (hTsmul : ∀ (r : ℝ) (a : V), T (r • a) = r • T a)
    (hiso : ∀ a b : V, B (T a) (T b) = B a b) (hTe : T e = e)
    (hTz : T z = alpha • e + x • z + y • w) :
    alpha = 0 ∧ x * x + y * y = 1 ∧
      B ((1 / 2 : ℝ) • (e + z)) (T ((1 / 2 : ℝ) • (e + z))) = (1 + x) / 2 ∧
      B ((1 / 2 : ℝ) • (e + (-1 : ℝ) • z)) (T ((1 / 2 : ℝ) • (e + z))) = (1 - x) / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  have hα : alpha = 0 := by
    have h := hiso z e
    rw [hTe, hTz] at h
    simp only [h1, h2, hee, hze, hwe] at h
    linarith
  have hunit : x * x + y * y = 1 := by
    have h := hiso z z
    rw [hTz, hα, zero_smul, zero_add] at h
    simp only [h1, h2, h3, h4, hzz, hww, hzw, hwz] at h
    linarith
  have hTp : T ((1 / 2 : ℝ) • (e + z)) = (1 / 2 : ℝ) • (e + (x • z + y • w)) := by
    rw [hTsmul, hTadd, hTe, hTz, hα, zero_smul, zero_add]
  refine ⟨hα, hunit, ?_, ?_⟩
  · rw [hTp]
    simp only [h1, h2, h3, h4, hee, hzz, hez, hze, hew, hzw]
    ring
  · rw [hTp]
    simp only [h1, h2, h3, h4, hee, hzz, hez, hze, hew, hzw]
    ring

end APFPaper5.K1
