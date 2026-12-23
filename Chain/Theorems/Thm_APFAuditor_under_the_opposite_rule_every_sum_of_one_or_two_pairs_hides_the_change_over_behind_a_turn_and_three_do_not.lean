/-
name: APFAuditor_under_the_opposite_rule_every_sum_of_one_or_two_pairs_hides_the_change_over_behind_a_turn_and_three_do_not
title: Under the opposite rule every sum of one or two pairs hides the change-over behind a turn, and three do not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. With the two changed over, a sum of one or two unit pairs under the opposite rule is itself again after some turn.
 2. For three distinct pairs that fails.
 3. A crossing by a unit tally multiplies by a number of size two, so it has no return of its own in four.
note: So three terms are the fewest that decide, if a turn of the whole may be chosen afresh. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_UnitWaysAsNumbersAndAComparisonUpToATurn
import Theorems.Thm_APFAuditor_a_sum_of_three_pairs_of_actual_tallies_unchanged_with_the_two_changed_over_gives_the_same_way_round_and_the_two_groupings_equal
import Theorems.Thm_APFAuditor_if_each_place_with_some_fixed_partner_comes_back_at_four_and_not_at_two_the_rule_is_the_product_and_any_grouping_is_one
import Definitions.Def_APFAuditor_TwoUnitTalliesOneKnockApartAndTheSumOfThreePairsWithTheTwoChangedOver
import Definitions.Def_APFAuditor_ARunThatComesBackAtFourAndNotAtTwoAndAReadingThatFollowsTheRing

set_option autoImplicit false

namespace Auditor256

open APFSib.Liar APFSib.TwoLiars Auditor251

open Builder.OneUnitAcross595

private theorem info (v w : Bool × Bool) :
    ∃ r : Fin 4, (star (phase r))^4 = 1 ∧ star (phase r)*phase r = 1 ∧
      m v w = 2 * phase r ∧ m w v = 2 * star (phase r) := by
  obtain ⟨v₀,v₁⟩ := v
  obtain ⟨w₀,w₁⟩ := w
  unfold m way
  simp only [num_eq]
  revert v₀ v₁ w₀ w₁
  decide

/-- For the reflected rule a fresh common turn hides the transpose of
   every one-term or two-term positive sum of individual way pairs. -/
theorem short (v w s t : Bool × Bool) :
    UpToTurn (m v w) (m w v) ∧ UpToTurn (m v w + m s t) (m w v + m t s) := by
  obtain ⟨r,hr,er,l,r'⟩ := info v w
  obtain ⟨q,hq,eq,h,k⟩ := info s t
  constructor
  · refine ⟨star (phase r)*star (phase r),by rw [mul_pow,hr,one_mul],?_⟩
    rw [l,r']
    linear_combination -2 * star (phase r) * er
  · refine ⟨star (phase r)*star (phase q),by rw [mul_pow,hr,hq,one_mul],?_⟩
    rw [l,r',h,k]
    linear_combination -2 * star (phase q) * er - 2 * star (phase r) * eq

/-- At three distinct pair entries the ambiguity ends. -/
theorem sharp :
    forthBack a a + forthBack b b + forthBack a b = star p * 2 ∧
    forthBack a a + forthBack b b + forthBack b a = p * 2 ∧
    ¬ UpToTurn (star p * 2) (p * 2) := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨u,hu,e⟩
  have h := mirror_is_not_undone (fun _ : Fin 1 => 2) (Equiv.refl _) u hu (fun _ => e) 0
  exact (by decide : (2 : G) ≠ 0) h

/-- Two occurrences of the *actual* unit crossing multiply by ±2i.
    No return in four at nonzero amplitude. -/
theorem noExactCycle (v : Bool × Bool) :
    (way v)^4 = -4 ∧ ¬ Auditor255.Four (fun x => way v*x) := by
  have h : (way v)^4 = -4 := by
    obtain ⟨x,y⟩ := v
    unfold way
    rw [num_eq]
    revert x y
    decide
  refine ⟨h,?_⟩
  rintro ⟨x,e,d⟩
  have q : (way v)^4 * x = x := by
    calc (way v)^4 * x = way v * (way v * (way v * (way v*x))) := by ring
         _ = x := e
  rw [h] at q
  have e' : (5 : G) * x = 0 := by linear_combination -q
  have x0 := (mul_eq_zero.mp e').resolve_left (by decide)
  exact d (by simp [x0])

/-- The failure already occurs on one actual tally, with a fresh
    permitted overall turn hiding every one-term exchange. -/
theorem ordinaryUnit :
    L forthBack a = ⟨2,-2⟩ ∧ R forthBack a = ⟨2,2⟩ ∧ L forthBack a ≠ R forthBack a := by
  decide

end Auditor256
