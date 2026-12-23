/-
name: APFSeeker_S369_AnAlternativeContinuousReading
title: An alternative continuous reading
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 369, 23 December 2026, P11. Master 891c06447d0d, BASIS 71, and Seeker 367. Closet seeker/369, message 369; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: definitions only.
statement: A continuous distortion built from coordinate sizes for testing the need for joint scaling.
note: Bears on P11, which stays counted. Rebuilt held rings. Each billed comparison uses its own launch with the preparation included.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_finite_families_decide_the_order_and_bounds_of_every_matrix_on_the_listed_rings

set_option autoImplicit false

namespace Seeker.Bill369
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

/-- Vanishes at every list of Gaussian integers. -/
noncomputable def gap (x : Fin n → ℂ) : ℝ :=
  ∑ i, max 0 (Complex.normSq (x i) * (1 - Complex.normSq (x i)))

noncomputable def factor (x y : Fin n → ℂ) : ℝ :=
  1 + gap x * gap y * (gap x - gap y)^2

/-- A mathematical competitor, with no proposed realization as an instrument. -/
noncomputable def rival (x y : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ :=
  factor x y • twoEnded x y

end Seeker.Bill369
