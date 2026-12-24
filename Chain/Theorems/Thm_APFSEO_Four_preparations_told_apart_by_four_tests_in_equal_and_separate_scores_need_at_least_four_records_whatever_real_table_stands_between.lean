/-
name: APFSEO_Four_preparations_told_apart_by_four_tests_in_equal_and_separate_scores_need_at_least_four_records_whatever_real_table_stands_between
title: Four preparations told apart by four tests in equal and separate scores need at least four records, whatever real table stands between
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 at_least_four, table_bound: with real weights on each side, and with any real table on the records.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_FourTestsThatScoreFourPreparationsApart

set_option autoImplicit false

namespace ProbeBound

theorem at_least_four {W : Type*} [Fintype W] (x y : Fin 4 → W → ℝ)
    (s : ℝ) (hs : s ≠ 0)
    (h : Separated (fun i j => ∑ a, x i a * y j a) s) :
    4 ≤ Fintype.card W := by
  let A : Matrix (Fin 4) W ℝ := Matrix.of x
  let B : Matrix W (Fin 4) ℝ := Matrix.of fun a j => y j a * s⁻¹
  have e : A * B = 1 := by
    ext i j
    simp only [Matrix.mul_apply,A,B,Matrix.of_apply, ← mul_assoc, ← Finset.sum_mul]
    have t : (∑ a, x i a * y j a) = if i = j then s else 0 := h i j
    rw [t,Matrix.one_apply]
    split <;> simp [hs]
  have b := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [e,Matrix.rank_one,Fintype.card_fin] at b
  exact b

/-- Even allowing independent choices of four tests and four preparations
    and a completely arbitrary real table on the keys. -/
theorem table_bound {W : Type*} [Fintype W] (G : W → W → ℝ)
    (x y : Fin 4 → W → ℝ) (s : ℝ) (hs : s ≠ 0)
    (h : Separated (fun i j => ∑ a, ∑ b, x i a * G a b * y j b) s) :
    4 ≤ Fintype.card W := by
  apply at_least_four x (fun j a => ∑ b, G a b * y j b) s hs
  intro i j
  simpa only [Finset.mul_sum,mul_assoc] using h i j

end ProbeBound
