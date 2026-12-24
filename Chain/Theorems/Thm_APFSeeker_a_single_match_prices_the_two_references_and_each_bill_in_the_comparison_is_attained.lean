/-
name: APFSeeker_a_single_match_prices_the_two_references_and_each_bill_in_the_comparison_is_attained
title: A single match prices the two references and each bill in the comparison is attained
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: One agreement costs one unit. The two independent reference lists have a measured price, and each contributing experiment executes.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S370_ReadingsWithTwoReferenceFamilies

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

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)
variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)
include hC

theorem tap (j : Rd n) :
    paidMax m δ C (high n) [] (oneMatch j) = (δ : ℝ) := by
  rw [paid_eq m δ C hC, calibration_eq]
  change (δ : ℝ) * (alike (oneMatch j) (high n) : ℝ) = _
  have h : (Finset.univ.filter fun i => oneMatch j i = high n i) = {j} := by
    ext i
    simp [oneMatch, high]
  simp [alike, h]

theorem meter (j : Rd n) (p e : Batch n) :
    referenceBill m δ C j p e = (δ : ℝ) * p.2.val * e.2.val := by
  simp [referenceBill, List.map_replicate, List.sum_replicate, nsmul_eq_mul, tap m δ C hC]
  ring

theorem charged (j : Rd n) (p e : Batch n) :
    referenceBill m δ C j p e = (δ : ℝ) * p.2.val * e.2.val ∧
    ∀ (u v : Outs n) (w : List (RMove n)),
      ∃ z, Executes (stepM m) (offered u w v (lastSet w v u)) (seatM m n) z ∧
      z.2 = lastSet w v u ∧
      CtM m δ C n (seatM m n) ⟨n, offered u w v (lastSet w v u)⟩ ∧
      paidMax m δ C u w v =
        (calibration δ n (resource n ⟨n, offered u w v (lastSet w v u)⟩) : ℝ) ∧
      paidMax m δ C u w v ≤ (C n : ℝ) :=
  ⟨meter m δ C hC j p e, fun u v w => pays m δ C hC u v w⟩

include hd

theorem meter_pos (j : Rd n) (p e : Batch n) :
    0 < referenceBill m δ C j p e := by
  rw [meter m δ C hC]
  exact mul_pos (mul_pos (by exact_mod_cast hd) (by exact_mod_cast p.2.property))
    (by exact_mod_cast e.2.property)

theorem at_price (j : Rd n) (p : Batch n) :
    point m δ C j p = ((p.2.val : ℝ)⁻¹) • famNum p.1 := by
  rw [point, price_to_number m δ C hC hd]

end Seeker.Bill370
