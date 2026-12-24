/-
name: APFSeeker_one_fixed_reference_separates_the_two_assignments_before_doubling_the_signals
title: One fixed reference separates the two assignments before doubling the signals
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: A finite pricing control on the disputed unit pair. Repeat both signals at a fixed reference, then repeat both references as well.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_alternative_fails_a_finite_precision_comparison_despite_agreeing_on_all_unscaled_lists
import Theorems.Thm_APFSeeker_the_disputed_pair_has_an_exact_billed_test_with_eight_preparations_and_twenty_four_tests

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
include hC hd

theorem read_pair (j : Rd 2) :
    compareAt m δ C j [] firstBatch secondBatch = 63/65 := by
  obtain ⟨hr,hs,_⟩ := receipts m δ C hC hd j
  rw [compareAt,div_eq_iff (meter_pos m δ C hC hd j firstBatch secondBatch).ne',hr,hs]
  ring

theorem scaled_pair (j : Rd 2) :
    let p := again firstBatch
    let e := again secondBatch
    point m δ C j p = (2:ℝ) • firstEnd ∧ point m δ C j e = (2:ℝ) • secondEnd ∧
    referenceBill m δ C j p e = 260 * (δ:ℝ) ∧
    gross m δ C p.1 e.1 = 2544 * (δ:ℝ) ∧
    compareAt m δ C j [] p e = 252/65 := by
  obtain ⟨hx,hy⟩ := endpoints m δ C hC hd j
  obtain ⟨hr,hs,_⟩ := receipts m δ C hC hd j
  dsimp only
  rw [twice_point m δ C hC hd,twice_point m δ C hC hd,hx,hy,
    twice_compare,read_pair m δ C hC hd j]
  refine ⟨rfl,rfl,hr,?_,by norm_num⟩
  rw [gross_total]
  change readings m δ C (firstBatch.1 ++ firstBatch.1) (secondBatch.1 ++ secondBatch.1) [] +
    _ = _
  rw [twice_table,hs]
  norm_num [again,firstBatch,secondBatch,block]
  ring

theorem same_scale (j : Rd n) (w : List (RMove n)) (p e : Batch n) :
    let p' : Batch n := (p.1 ++ p.1, ⟨2*p.2.val, Nat.mul_pos (by decide) p.2.property⟩)
    let e' : Batch n := (e.1 ++ e.1, ⟨2*e.2.val, Nat.mul_pos (by decide) e.2.property⟩)
    point m δ C j p' = point m δ C j p ∧ point m δ C j e' = point m δ C j e ∧
    referenceBill m δ C j p' e' = 4 * referenceBill m δ C j p e ∧
    compareAt m δ C j w p' e' = compareAt m δ C j w p e := by
  intro p' e'
  have dp (z : Batch n) :
      point m δ C j (z.1 ++ z.1, ⟨2*z.2.val, Nat.mul_pos (by decide) z.2.property⟩) =
        point m δ C j z := by
    rw [at_price m δ C hC hd,at_price m δ C hC hd]
    change (((2 * z.2.val : ℕ) : ℝ)⁻¹) • famNum (z.1 ++ z.1) = _
    rw [show famNum (z.1 ++ z.1) = (2:ℝ) • famNum z.1 by simp [famNum,two_smul],
      smul_smul, Nat.cast_mul,Nat.cast_ofNat, _root_.mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), mul_one]
  have hp : point m δ C j p' = point m δ C j p := dp p
  have he : point m δ C j e' = point m δ C j e := dp e
  refine ⟨hp,he,?_,?_⟩
  · rw [meter m δ C hC,meter m δ C hC]
    change (δ : ℝ) * ((2*p.2.val : ℕ):ℝ) * ((2*e.2.val : ℕ):ℝ) = _
    push_cast
    ring
  · rw [normalized m δ C hC hd,normalized m δ C hC hd,hp,he]

theorem finite_separator (j : Rd 2) :
    compareAt m δ C j [] firstBatch secondBatch = twoEnded firstEnd secondEnd 1 ∧
    compareAt m δ C j [] firstBatch secondBatch < rival firstEnd secondEnd 1 ∧
    compareAt m δ C j [] (again firstBatch) (again secondBatch) =
      rival ((2:ℝ) • firstEnd) ((2:ℝ) • secondEnd) 1 := by
  have gx : gap firstEnd = 288/625 := by
    norm_num [gap, Fin.sum_univ_two, firstEnd, Complex.normSq_apply, max_def]
  have gy : gap secondEnd = 7200/28561 := by
    norm_num [gap, Fin.sum_univ_two, secondEnd, Complex.normSq_apply, max_def]
  have gx2 : gap ((2:ℝ) • firstEnd) = 0 := by
    norm_num [gap, Fin.sum_univ_two, firstEnd, Complex.normSq_apply, max_def]
  have xy : twoEnded firstEnd secondEnd 1 = 63/65 := by
    norm_num [twoEnded, dotProduct, Fin.sum_univ_two, firstEnd, secondEnd, Complex.ext_iff]
  have rv (a b : Fin 2 → ℂ) : rival a b 1 = factor a b * twoEnded a b 1 := rfl
  rw [twice_compare, read_pair m δ C hC hd, rv, rv, twice_left, twice_right, xy,
    factor, factor, gx, gy, gx2]
  norm_num

end Seeker.Bill370
