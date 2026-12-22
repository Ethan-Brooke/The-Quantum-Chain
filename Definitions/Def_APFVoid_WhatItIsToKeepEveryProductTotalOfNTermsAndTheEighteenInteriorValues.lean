/-
name: APFVoid_WhatItIsToKeepEveryProductTotalOfNTermsAndTheEighteenInteriorValues
title: What it is to keep every product total of n terms, and the eighteen interior values
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original joint can keep of finite sums, Closet c1c7d4b32, void/joint-finish-316-363, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 separates: histories with every later run alike have one product total. bits: the eighteen interior values of a room.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_FourSignPairsTheListOfNPairsAtEachPairOfNumbersAndTheTwoDiagonalCoordinatesOfATotal
import Definitions.Def_APFVoid_WhenTwoHistoriesHaveEveryLaterRunAlike
import Definitions.Def_APFSeeker_S320_TheEightRawJointsPackedInTwoHeldRingsAndTheFifthPreparation
import Theorems.Thm_APFVoid_lists_of_n_held_sign_pairs_reach_at_least_n_plus_one_squared_different_product_totals
import Theorems.Thm_APFVoid_from_both_original_launches_and_all_sixteen_settings_exchange_is_unseen_until_a_first_knock_and_then_the_kept_sign_sees_it_in_eight
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them

set_option autoImplicit false

namespace Astra.JointTotals316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local)

open Seeker.Odds313 (Pattern patternOf)

open Astra.ExchangeMates316 (futures rawSum)

open Astra.ExchangeMates316.Families (product)

open Astra.Apparatus316 (coarseRoom coarseWord)

variable {C : NNReal} {hr : Respects C} {x : Room}

/-- What exact recovery needs of the complete paid futures at the delivery cut.
    Either full terminal profile may be queried with any native word. -/
def separates (C : NNReal) (x : Room) (n : ℕ) (words : Index n → Local) :=
  ∀ p q, futures C x (words p) (words q) → product (rawSum (lists n p)) = product (rawSum (lists n q))

def bits (s : Room) : Fin 18 → Bool := fun j => value (s.2.2 j)

end Astra.JointTotals316
