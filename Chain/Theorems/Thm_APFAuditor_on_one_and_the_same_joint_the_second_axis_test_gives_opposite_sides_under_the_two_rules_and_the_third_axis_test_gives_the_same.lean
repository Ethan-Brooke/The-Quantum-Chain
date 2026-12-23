/-
name: APFAuditor_on_one_and_the_same_joint_the_second_axis_test_gives_opposite_sides_under_the_two_rules_and_the_third_axis_test_gives_the_same
title: On one and the same joint the second axis test gives opposite sides under the two rules, and the third axis test gives the same
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (264 and 265), Closet branches auditor/264-56ee33d1 and auditor/265-6885e33d, 21 December 2026; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. On the second axis the opposite rule exchanges the two columns of the product rule's joint; on the third it turns them.
 2. So a side on the second axis under the one rule is the other side under the other, and on the third axis the side is the same.
 3. On a joint not nought with a definite second side, exactly one of the two rules gives that side.
note: The joint is held fixed and only the relay changes. A second reading in place is not required by any sentence on file. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheTwoColumnsOfAJointExchangedOrTurned
import Theorems.Thm_APFAuditor_for_a_joint_not_nought_the_third_axis_side_is_settled_by_the_first_two_and_a_single_product_cannot_have_a_definite_side_on_both_the_first_two_axes
import Definitions.Def_APFAuditor_AJointWhoseTwoDiagonalsHaveEqualProductsOfSizes

set_option autoImplicit false

namespace Auditor265

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.TheTieAlongTheAxes

open Builder.ThreeSides600

/-- Keep the *same joint* and change only the in-place relay rule. -/
theorem second (J : Joint2) : nextOpp J =
    (exchangeColumns (nextJ J).1, exchangeColumns (nextJ J).2) := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [exchangeColumns, nextJ, APFPaper6.MarkWorld.relay, nextOpp, actFirst, actSecond, opOn, nadd, cmul] <;> ring

theorem third (J : Joint2) : nextOpp (nextOpp J) =
    (phaseColumns (nextJ (nextJ J)).1, phaseColumns (nextJ (nextJ J)).2) := by
  rw [second, second]
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [exchangeColumns, phaseColumns, nextJ, APFPaper6.MarkWorld.relay] <;> ring

theorem side_test (J : Joint2) (s : Bool) :
    (wholly s (nextOpp J) ↔ wholly (!s) (nextJ J)) ∧
    (wholly s (nextOpp (nextOpp J)) ↔ wholly s (nextJ (nextJ J))) := by
  rw [third, second]
  cases s <;> simp [wholly, gainPair, exchangeColumns, phaseColumns, zeroJ] <;> tauto

theorem this_joint (J : Joint2) (h : J ≠ zeroJ) (s : Bool) (a : wholly s (nextJ J)) :
    wholly (!s) (nextOpp J) ∧ ¬ wholly s (nextOpp J) := by
  constructor
  · rw [(side_test J (!s)).1, Bool.not_not]; exact a
  · intro b
    have e := unique_side (next_live J h).1 a ((side_test J s).1.mp b)
    cases s <;> contradiction

end Auditor265
