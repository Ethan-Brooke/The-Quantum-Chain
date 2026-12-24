/-
name: APFSeeker_S370_BothEndsFromOneSeatByFiniteRunAccounts
title: Both ends from one seat by finite run accounts
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: definitions only.
statement: Describe each end by a finite real account of runs from a single setting. The price to evaluate is always an account at that setting.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_two_signed_output_totals_suffice_to_compute_the_whole_comparison_after_any_run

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

abbrev Ledger (n : ℕ) := List (ℝ × List (RMove n))

/-- Fix the same all-marked setting on every actual comparison. -/
noncomputable def basePoint (n : ℕ) : Fin n → ℂ := famNum [high n]

/-- The three lists carry real arithmetic coefficients. They describe
the two ends and the whole formal process between the fixed settings. -/
def fromOne (m : Made) (δ : NNReal) (C : ℕ → NNReal)
    (X : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) (s : ℝ) : Prop :=
  ∃ P E L : Ledger n,
    accountMap P *ᵥ basePoint n = x ∧ accountMap E *ᵥ basePoint n = y ∧
    accountMap L = (accountMap E)ᴴ * X * accountMap P ∧
    account m δ C L [high n] [high n] = (δ:ℝ) * s

/-- Real account of an end, computed by putting its entries in one column. -/
noncomputable def col (j : Rd n) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => if k = j.1 then -x i else 0

end Seeker.Bill370
