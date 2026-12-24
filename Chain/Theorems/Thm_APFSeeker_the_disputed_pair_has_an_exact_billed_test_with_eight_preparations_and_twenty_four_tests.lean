/-
name: APFSeeker_the_disputed_pair_has_an_exact_billed_test_with_eight_preparations_and_twenty_four_tests
title: The disputed pair has an exact billed test with eight preparations and twenty four tests
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: From two literal repeated settings the recovered pair is exact. The signal pays 636 units over 192 launches and the reference pays 260 over 260.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S370_TwoFiniteTablesForTheDisputedPair
import Theorems.Thm_APFSeeker_duplication_at_both_arbitrary_ends_follows_from_the_closure_of_attained_comparisons

set_option autoImplicit false

namespace Seeker.Bill370
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

variable {n : ℕ}

theorem block_sum (a b : ℕ) :
    famNum (block a b) = ![(a:ℂ) - b, (a:ℂ) + b] := by
  simp only [famNum, block, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate]
  ext i
  all_goals fin_cases i <;>
    simp [Pi.add_apply, phases, plain, switched, ph, nsmul_eq_mul, sub_eq_add_neg]

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)
variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

theorem gross_total (P E : List (Outs n)) :
    gross m δ C P E = readings m δ C P E [] + E.length * (P.length * ((δ : ℝ) * n)) := by
  have row (e : Outs n) :
      (P.map fun p => paidMax m δ C p [] e).sum =
      (P.map fun p => paidMax m δ C p [] e - (δ : ℝ) * n).sum + P.length * ((δ : ℝ)*n) := by
    induction P with
    | nil => simp
    | cons p P ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [ih]
      ring
  induction E with
  | nil => simp [gross,readings]
  | cons e E ih =>
    change (P.map fun p => paidMax m δ C p [] e).sum + gross m δ C P E = _
    rw [row e,ih]
    simp only [readings,List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    ring

include hC hd

theorem endpoints (j : Rd 2) :
    point m δ C j firstBatch = firstEnd ∧ point m δ C j secondBatch = secondEnd := by
  rw [at_price m δ C hC hd,at_price m δ C hC hd]
  simp only [firstBatch,secondBatch,block_sum]
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [firstEnd, secondEnd, Complex.ext_iff]

theorem receipts (j : Rd 2) :
    referenceBill m δ C j firstBatch secondBatch = 260 * (δ : ℝ) ∧
    readings m δ C firstBatch.1 secondBatch.1 [] = 252 * (δ : ℝ) ∧
    gross m δ C firstBatch.1 secondBatch.1 = 636 * (δ : ℝ) := by
  have hr : referenceBill m δ C j firstBatch secondBatch = 260 * (δ : ℝ) := by
    rw [meter m δ C hC]
    change (δ : ℝ) * ((10:ℕ):ℝ) * ((26:ℕ):ℝ) = _
    push_cast
    ring
  have h := normalized m δ C hC hd j [] firstBatch secondBatch
  rw [compareAt, (endpoints m δ C hC hd j).1, (endpoints m δ C hC hd j).2,
    div_eq_iff (meter_pos m δ C hC hd j firstBatch secondBatch).ne', hr] at h
  have t : tally [] firstEnd secondEnd = 63/65 := by
    norm_num [tally, ract, signs, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fintype.sum_bool, firstEnd,secondEnd]
  rw [t] at h
  refine ⟨hr, by rw [h]; ring, ?_⟩
  rw [gross_total,h]
  norm_num [firstBatch,secondBatch,block]
  ring

end Seeker.Bill370
