/-
name: APFAuditor_TwoUnitTalliesOneKnockApartAndTheSumOfThreePairsWithTheTwoChangedOver
title: Two unit tallies one knock apart, and the sum of three pairs with the two changed over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Law: a rule for two on n rings that adds. a, b, d: 1 + i, its knock, and two of the first with one of the second.
 2. leftSum, rightSum: the sum of three pairs, and with the two changed over. SwapCheck: either comparison holds.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_OneHeldRingsTallyItsMirrorAndAPairingReadAcrossALink
import Theorems.Thm_APFSib_on_the_same_conditions_the_two_groupings_of_one_unit_change_alike_and_the_hand_is_left_open
import Theorems.Thm_APFBuilder_with_P6_one_unit_held_fixed_on_links_multiplies_again_and_again_any_grouping_is_one_run_and_what_is_missing_at_one_place_is_as_strong_as_the_product

set_option autoImplicit false

namespace Auditor256

open APFSib.Liar APFSib.Joining APFSib.TwoLiars Auditor251

open Builder.OneUnitAcross595

abbrev G := GaussianInt

abbrev Law (n : ℕ) := GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)

variable {n : ℕ}

def a : G := ⟨1,1⟩

def b : G := ⟨-1,1⟩

def d : G := ⟨1,3⟩

def leftSum (B : Law n) := B a a + B b b + B a b

def rightSum (B : Law n) := B a a + B b b + B b a

def SwapCheck (B : Law n) := SameHeld (B a d) (B d a) ∨ SameHeld (leftSum B) (rightSum B)

end Auditor256
