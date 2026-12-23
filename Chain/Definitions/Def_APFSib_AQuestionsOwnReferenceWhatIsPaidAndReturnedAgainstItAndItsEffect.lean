/-
name: APFSib_AQuestionsOwnReferenceWhatIsPaidAndReturnedAgainstItAndItsEffect
title: A question's own reference, what is paid and returned against it, and its effect
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet 5f45e4a27, 22 December 2026, on the author's word to her of 10:03, "Yes", to working on K2's main weak spot, and on Auditor 281;
 research, not reviewed by the Auditor, carried under record 196.
status: definitions only.
statement: in words.
 1. reference: L runs that do nothing. effectAt: the effect of a family against L.
 2. paidAt, shareAt: what the family and the reference are scored together, and that over the reference scored with itself.
 3. billOf: the bill of one completed run from one reading, through a run, to its own test.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheLoopThroughAPreparationAndBackAndTheFixedComparisonOfTwoMakings
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_one_loop_from_the_seat_with_one_close_reads_every_runs_effect_at_every_single_preparations_state

set_option autoImplicit false

namespace APFSib.K2FixedClose

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

/-- The reference of a question: `L` runs that do nothing, side by side. -/
def reference (n L : ℕ) : List (List (RMove n)) := List.replicate L []

/-- The effect of a question: the family `S`, asked against `L`. -/
noncomputable def effectAt (L : ℕ) (S : List (List (RMove n))) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℝ) • 1 + (1 / (4 * L) : ℝ) • (runNum S + (runNum S)ᴴ)

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- What a family of preparations pays to the question: the completed score of `S` drawn beside the `L` runs that do nothing. -/
noncomputable def paidAt (L : ℕ) (P : List (Outs n)) (S : List (List (RMove n))) : ℝ := runScore eps T P (reference n L ++ S) P

/-- **What the question returns:** what is paid, over what is paid when `S` too is `L` runs that do nothing. The number `L`
is the question's own. It is not read off the listing of `S`. -/
noncomputable def shareAt (L : ℕ) (P : List (Outs n)) (S : List (List (RMove n))) : ℝ :=
  paidAt eps T L P S / paidAt eps T L P (reference n L)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

/-- What the completed run of `w` between a preparation and its own test pays. -/
noncomputable def billOf (e : NNReal) (T : Outs n → List (Hold n)) (p : Outs n) (w : List (RMove n)) : ℝ :=
  calibration e n (resource n ⟨n, testWord (holdsOf w ++ T p) (marked (doneTo (holdsOf w ++ T p) p))⟩)

end APFSib.K2FixedClose
