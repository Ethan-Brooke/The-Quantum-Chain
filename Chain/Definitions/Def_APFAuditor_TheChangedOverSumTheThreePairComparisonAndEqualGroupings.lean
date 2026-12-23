/-
name: APFAuditor_TheChangedOverSumTheThreePairComparisonAndEqualGroupings
title: The changed-over sum, the three-pair comparison, and equal groupings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. SibTest, Distinct: the two comparisons. Repeats: the two groupings of one number are equal on every ring.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AResultOffTheStartingLine
import Definitions.Def_APFSib_ThreeWaysHeldTogetherWithTheFirstOrTheSecondAQuarterTurnOn
import Theorems.Thm_APFAuditor_if_a_repeated_unit_result_leaves_its_starting_line_in_both_groupings_the_rule_is_the_product
import Theorems.Thm_APFSib_one_held_sum_unchanged_with_the_two_changed_over_is_exactly_what_the_same_way_round_needs

set_option autoImplicit false

namespace Auditor257

open APFSib.Liar APFSib.Joining APFSib.TwoLiars APFSib.ChangedOver

open Auditor251 Auditor256

variable {n : ℕ} (B : Law n) (t : TurnsHeldRings B)

def SibTest (D : Law n) := SameHeld (firstOn D a) (secondOn D a)

def Distinct (D : Law n) := SameHeld (leftSum D) (rightSum D)

def Repeats (D : Law n) (x : GaussianInt) :=
  ∀ k, L (ring D k) x = R (ring D k) x

end Auditor257
