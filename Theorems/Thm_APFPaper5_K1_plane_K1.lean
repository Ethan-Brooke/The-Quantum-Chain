/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper5_K1_plane_K1
title: In the plane of two marks, K1's typed conditions hold for the cross form of a cost that turns leave unchanged, that adds across exclusive directions, and that is positive on the unit mark
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: as Thm_APFPaper5_K1_plane_cost_quadratic and Def_APFPaper5_K1_CrossForm; Paper 5 Supplement
 v7.33:3037-3040 (K1); Def_APFPaper5_K1_OrderedScore.
consumes_inputs: none as a hypothesis. CONDITIONAL on hturn, horth, hnn and hc (the unit mark has positive
 cost), with the open pure-mathematics hypothesis hroot. Only hnn comes from the ledger by definition.
statement: (crossForm_eq) for a squared-length cost the cross form is q 1 0 times the sum of products of
 coefficients. (plane_cost_satisfies_K1) so it is bilinear with a faithful nonnegative diagonal, for the
 identity role exchange. (plane_K1_of_clauses) the same conclusion directly from the three clauses.
not_claimed: K1. This is a plane with two exclusive marks and the identity role exchange. The construction of
 the plane from ledger words, the action of turns on it, and any interface with more marks are not here.
-/
import Definitions.Def_APFPaper5_K1_CrossForm
import Definitions.Def_APFPaper5_K1_OrderedScore
import Theorems.Thm_APFPaper5_K1_plane_cost_quadratic
import Mathlib.Algebra.Module.Pi

set_option autoImplicit false
namespace APFPaper5.K1

theorem crossForm_eq (q : ℝ → ℝ → ℝ) (hq : ∀ x y : ℝ, q x y = q 1 0 * (x * x + y * y))
    (x y : Bool → ℝ) :
    crossForm q x y = q 1 0 * (x true * y true + x false * y false) := by
  unfold crossForm
  rw [hq (x true + y true) (x false + y false), hq (x true) (x false), hq (y true) (y false)]
  ring

theorem plane_cost_satisfies_K1 (q : ℝ → ℝ → ℝ)
    (hq : ∀ x y : ℝ, q x y = q 1 0 * (x * x + y * y)) (hc : 0 < q 1 0) :
    IsBilinear (VP := Bool → ℝ) (VE := Bool → ℝ) (crossForm q) ∧
      FaithfulNonnegDiagonal (crossForm q) (LinearEquiv.refl ℝ (Bool → ℝ)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e e' p
    simp only [crossForm_eq q hq, Pi.add_apply]
    ring
  · intro r e p
    simp only [crossForm_eq q hq, Pi.smul_apply, smul_eq_mul]
    ring
  · intro e p p'
    simp only [crossForm_eq q hq, Pi.add_apply]
    ring
  · intro r e p
    simp only [crossForm_eq q hq, Pi.smul_apply, smul_eq_mul]
    ring
  · intro x
    rw [LinearEquiv.refl_apply, crossForm_eq q hq]
    exact mul_nonneg hc.le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  · intro x hx
    rw [LinearEquiv.refl_apply, crossForm_eq q hq] at hx
    have hsum : x true * x true + x false * x false = 0 := by
      rcases mul_eq_zero.mp hx with h | h
      · exact absurd h (ne_of_gt hc)
      · exact h
    have h1 : x true * x true = 0 := by
      linarith [mul_self_nonneg (x true), mul_self_nonneg (x false)]
    have h2 : x false * x false = 0 := by
      linarith [mul_self_nonneg (x true), mul_self_nonneg (x false)]
    funext b
    cases b
    · exact mul_self_eq_zero.mp h2
    · exact mul_self_eq_zero.mp h1

theorem plane_K1_of_clauses (q : ℝ → ℝ → ℝ)
    (hturn : ∀ a b x y : ℝ, a * a + b * b = 1 → q (a * x - b * y) (b * x + a * y) = q x y)
    (horth : ∀ x1 y1 x2 y2 : ℝ, x1 * x2 + y1 * y2 = 0 →
      q (x1 + x2) (y1 + y2) = q x1 y1 + q x2 y2)
    (hnn : ∀ x y : ℝ, 0 ≤ q x y)
    (hroot : ∀ t : ℝ, 0 ≤ t → ∃ r : ℝ, 0 ≤ r ∧ r * r = t)
    (hc : 0 < q 1 0) :
    IsBilinear (VP := Bool → ℝ) (VE := Bool → ℝ) (crossForm q) ∧
      FaithfulNonnegDiagonal (crossForm q) (LinearEquiv.refl ℝ (Bool → ℝ)) :=
  plane_cost_satisfies_K1 q (plane_cost_quadratic q hturn horth hnn hroot) hc

end APFPaper5.K1
