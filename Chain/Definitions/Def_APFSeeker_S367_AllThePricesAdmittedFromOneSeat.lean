/-
name: APFSeeker_S367_AllThePricesAdmittedFromOneSeat
title: All the prices admitted from one seat
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 367, 23 December 2026, Ethan's P11 assignment. Master 76b141c58995, BASIS 71. Closet seeker/367-p11-bills-20261223, message 367; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: definitions only.
statement: A comparison from the seat is specified by its actual words and their calibration. Only admission and charge enter the observed table.
note: Bears on P11, which stays counted. Rebuilt held-ring world. No assumption of a physical selector of the greatest draw.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S367_ComparisonsOnEmptyRecordsAndTheFixedListOfTests

set_option autoImplicit false

namespace Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

/-- Inputs here are just settings of the controls. Let a complete word include the preparation. -/
noncomputable def offered (p : Outs n) (w : List (RMove n)) (e : Outs n) (R : Finset (Rd n)) : Word Fr n n :=
  testWord ([fromSeat p] ++ path w e) R

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)

/-- A set of prices of admitted words. There is no call to a state reader here. -/
def offers (p : Outs n) (w : List (RMove n)) (e : Outs n) : Set ℝ :=
  {b | ∃ R : Finset (Rd n), CtM m δ C n (seatM m n) ⟨n, offered p w e R⟩ ∧
    b = (calibration δ n (resource n ⟨n, offered p w e R⟩) : ℝ)}

/-- The maximum over a menu of alternatives. An attained price need not come
with an autonomous procedure for choosing a maximizing word. -/
noncomputable def paidMax (p : Outs n) (w : List (RMove n)) (e : Outs n) : ℝ :=
  sSup (offers m δ C p w e)

noncomputable def fromBills (j : Rd n) (P : List (Outs n)) : Fin n → ℂ :=
  asNumber (reconstruct δ j fun i =>
    (P.map fun p => paidMax m δ C p [] (panel j i) - (δ : ℝ) * n).sum)

end Seeker.Bill367
