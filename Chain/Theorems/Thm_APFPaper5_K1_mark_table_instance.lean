/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper5_K1_mark_table_instance
title: Interchangeable marks satisfy the typed K1 hypotheses
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33:3037-3041 (K1); the typed hypotheses of Def_APFPaper5_K1_OrderedScore.
consumes_inputs: none. CONDITIONAL on a supplied table. This is an instance: it shows the typed K1
 hypotheses can hold together. It derives nothing about a physical score.
statement: (tableForm_isBilinear) the form of any real table on finitely many marks is bilinear.
 (interchangeable_marks_satisfy_K1) if every mark scores 1 against itself and every two different marks
 score the same c with 0 <= c < 1, then on coefficient vectors the form is bilinear and, with the identity
 as role exchange, has a nonnegative diagonal that vanishes only at zero.
-/
import Definitions.Def_APFPaper5_K1_OrderedScore
import Theorems.Thm_APFPaper5_K1_mark_table
import Mathlib.Algebra.Module.Pi

set_option autoImplicit false
namespace APFPaper5.K1

universe u
variable {ι : Type u} [Fintype ι]

theorem tableForm_isBilinear (G : ι → ι → ℝ) :
    IsBilinear (VP := ι → ℝ) (VE := ι → ℝ) (tableForm G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e e' p; unfold tableForm
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · intro r e p; unfold tableForm
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  · intro e p p'; unfold tableForm
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro r e p; unfold tableForm
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem interchangeable_marks_satisfy_K1 [DecidableEq ι] (G : ι → ι → ℝ) (c : ℝ)
    (hG : Interchangeable G c) (h0 : 0 ≤ c) (h1 : c < 1) :
    IsBilinear (VP := ι → ℝ) (VE := ι → ℝ) (tableForm G) ∧
      FaithfulNonnegDiagonal (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) :=
  ⟨tableForm_isBilinear G,
    fun x => (interchangeable_posDef G c hG h0 h1 x).1,
    fun x hx => (interchangeable_posDef G c hG h0 h1 x).2 hx⟩

end APFPaper5.K1
