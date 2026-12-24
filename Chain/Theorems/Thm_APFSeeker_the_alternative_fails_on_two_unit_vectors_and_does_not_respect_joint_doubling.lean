/-
name: APFSeeker_the_alternative_fails_on_two_unit_vectors_and_does_not_respect_joint_doubling
title: The alternative fails on two unit vectors, and does not respect joint doubling
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 369, 23 December 2026, P11. Master 891c06447d0d, BASIS 71, and Seeker 367. Closet seeker/369, message 369; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: Two unit vectors on two rings separate the two readings with the identity inserted. Doubling both arguments does not quadruple the alternative.
note: Bears on P11, which stays counted. Rebuilt held rings. Each billed comparison uses its own launch with the preparation included.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S369_AnAlternativeContinuousReading

set_option autoImplicit false

namespace Seeker.Bill369
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

/-- Calibration at the diagonal and even on normalized pairs are distinct demands. -/
theorem on_units :
    ∃ x y : Fin 2 → ℂ, star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧
      rival x y 1 ≠ twoEnded x y 1 ∧
      rival ((2:ℝ) • x) ((2:ℝ) • y) 1 ≠ 4 * rival x y 1 := by
  let x : Fin 2 → ℂ := ![⟨3/5,0⟩,⟨4/5,0⟩]
  let y : Fin 2 → ℂ := ![⟨5/13,0⟩,⟨12/13,0⟩]
  have nx : star x ⬝ᵥ x = 1 := by
    norm_num [dotProduct, Fin.sum_univ_two, x, Complex.ext_iff]
  have ny : star y ⬝ᵥ y = 1 := by
    norm_num [dotProduct, Fin.sum_univ_two, y, Complex.ext_iff]
  have gx : gap x = 288/625 := by
    norm_num [gap, Fin.sum_univ_two, x, Complex.normSq_apply, max_def]
  have gy : gap y = 7200/28561 := by
    norm_num [gap, Fin.sum_univ_two, y, Complex.normSq_apply, max_def]
  have gx2 : gap ((2:ℝ) • x) = 0 := by
    norm_num [gap, Fin.sum_univ_two, x, Complex.normSq_apply, max_def]
  have xy : twoEnded x y 1 = 63/65 := by
    norm_num [twoEnded, dotProduct, Fin.sum_univ_two, x, y, Complex.ext_iff]
  have rv (a b : Fin 2 → ℂ) : rival a b 1 = factor a b * twoEnded a b 1 := rfl
  refine ⟨x,y,nx,ny,?_,?_⟩
  · rw [rv, xy, factor, gx, gy]
    norm_num
  · rw [rv, rv, twice_left, twice_right, xy, factor, factor, gx2, gx, gy]
    norm_num

end Seeker.Bill369
