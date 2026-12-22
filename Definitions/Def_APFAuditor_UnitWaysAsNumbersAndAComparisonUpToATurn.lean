/-
name: APFAuditor_UnitWaysAsNumbersAndAComparisonUpToATurn
title: Unit ways as numbers, and a comparison up to a turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. way, phase: the four unit tallies as numbers, and the four turns. m: a pair of ways under the opposite rule.
 2. UpToTurn: equal after some turn of the whole.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TwoUnitTalliesOneKnockApartAndTheSumOfThreePairsWithTheTwoChangedOver
import Definitions.Def_APFAuditor_ARunThatComesBackAtFourAndNotAtTwoAndAReadingThatFollowsTheRing
import Theorems.Thm_APFAuditor_a_sum_of_three_pairs_of_actual_tallies_unchanged_with_the_two_changed_over_gives_the_same_way_round_and_the_two_groupings_equal
import Theorems.Thm_APFAuditor_if_each_place_with_some_fixed_partner_comes_back_at_four_and_not_at_two_the_rule_is_the_product_and_any_grouping_is_one

set_option autoImplicit false

namespace Auditor256

open APFSib.Liar APFSib.TwoLiars Auditor251

open Builder.OneUnitAcross595

def way (v : Bool × Bool) := num (unit v.1 v.2)

def phase (r : Fin 4) : G := ![1,i,-1,-i] r

def m (v w : Bool × Bool) := forthBack (way v) (way w)

def UpToTurn (x y : G) : Prop := ∃ u : G, u^4 = 1 ∧ y = u*x

end Auditor256
