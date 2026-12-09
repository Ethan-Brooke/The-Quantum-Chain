/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFB07Target_the_bill_of_the_records_kept_is_the_sum_over_the_distinctions_they_belong_to
title: The bill of the records kept, epsilon for each, is the sum over the distinctions they belong to of epsilon times that distinction's records; with one record each it is epsilon for each distinction
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. B06's seventh sentence as proposed (epsilon for each record a process keeps). The author's
 ruling of 2026-11-17, "every record a protocol keeps is a tested distinction's and used for it". Paper 0 v6.2.56
 (pinned), line 3457, the sum of epsilon(d) over G. The audit report of 2026-11-28 (the price). The author, 2026-11-28
 17:51 Pacific, "I agree, proceed as advised" (Fix 4 of the proposal).
status: PROVED of SUPPLIED data. Which distinction a record belongs to is supplied as a map; a joint record belongs to
 the held relation, by the ruling of 2026-11-17 as this seat reads it. The family is then the distinctions the kept
 records belong to, relations included.
statement: in words.
 1. epsilon times the number of records kept is the sum, over the distinctions the records belong to, of epsilon
    times the number of kept records that belong to that distinction.
 2. Where each of those distinctions has one record kept, the bill is the sum of epsilon over the distinctions,
    which is Paper 0's sum with each distinction costing epsilon.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace APFB07Target

/-- 1. The bill as a sum over the distinctions the records belong to. -/
theorem bill_is_the_sum_over_owners {Rec Dist : Type} [DecidableEq Dist] (ownerOf : Rec → Dist)
    (K : Finset Rec) (ε : ℝ) :
    ε * (K.card : ℝ) =
      ∑ d ∈ K.image ownerOf, ε * ((K.filter (fun r => ownerOf r = d)).card : ℝ) := by
  rw [Finset.card_eq_sum_card_image ownerOf K, Nat.cast_sum, Finset.mul_sum]

/-- 2. With one record each, epsilon for each distinction. -/
theorem bill_with_one_record_each {Rec Dist : Type} [DecidableEq Dist] (ownerOf : Rec → Dist)
    (K : Finset Rec) (ε : ℝ)
    (h1 : ∀ e ∈ K.image ownerOf, (K.filter (fun r => ownerOf r = e)).card = 1) :
    ε * (K.card : ℝ) = ∑ _d ∈ K.image ownerOf, ε := by
  rw [bill_is_the_sum_over_owners ownerOf K ε]
  exact Finset.sum_congr rfl fun e he => by rw [h1 e he, Nat.cast_one, mul_one]

end APFB07Target
