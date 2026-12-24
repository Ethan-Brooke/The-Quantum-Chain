/-
name: APFSeeker_S369_RealAccountsOfBilledRuns
title: Real accounts of billed runs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 369, 23 December 2026, P11. Master 891c06447d0d, BASIS 71, and Seeker 367. Closet seeker/369, message 369; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: definitions only.
statement: A weighted tally of actual centered comparison prices. Weights are mathematical coefficients, with no physical scaling operation.
note: Bears on P11, which stays counted. Rebuilt held rings. Each billed comparison uses its own launch with the preparation included.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_from_the_same_seat_the_prices_recover_the_numbers_and_fix_the_reading_on_all_three_arguments

set_option autoImplicit false

namespace Seeker.Bill369
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

/-- Formal accounting coefficients for separately launched words. -/
noncomputable def accountMap (L : List (ℝ × List (RMove n))) : Matrix (Fin n) (Fin n) ℂ :=
  (L.map fun a => a.1 • ract a.2).sum

/-- Each pair and each inserted word has its own preparation and charged draw. -/
noncomputable def readings (m : Made) (δ : NNReal) (C : ℕ → NNReal)
    (P E : List (Outs n)) (w : List (RMove n)) : ℝ :=
  (E.map fun e => (P.map fun p => paidMax m δ C p w e - (δ : ℝ) * n).sum).sum

/-- A calculation on the readings. The signed coefficients are outside the price. -/
noncomputable def account (m : Made) (δ : NNReal) (C : ℕ → NNReal)
    (L : List (ℝ × List (RMove n))) (P E : List (Outs n)) : ℝ :=
  (L.map fun a => a.1 * readings m δ C P E a.2).sum

end Seeker.Bill369
