/-
name: APFBuilder_TheBillOfOneCompletedRunFromOneReadingThroughARunToTheTestOfAnother
title: The bill of one completed run, from one reading, through a run, to the test of another
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 22 December 2026, on Auditor 281; the clauses that are not on readout are Sib's (row 4141); research,
 carried under record 196.
status: definitions only.
statement: in words.
 1. paid: from a state that reads p, do the run w, run the test of q, and draw what then reads marked; what that pays.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_its_clauses_together_in_one_statement_and_all_that_it_takes_is_met_together

set_option autoImplicit false

namespace APFBuilder.K2OneRun

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

/-- The bill of one completed run: from a state that reads `p`, the run `w`, the test of `q`, and drawing what then reads marked. -/
noncomputable def paid (e : NNReal) (T : Outs n → List (Hold n)) (w : List (RMove n)) (q p : Outs n) : ℝ :=
  (calibration e n (resource n ⟨n, testWord (holdsOf w ++ T q) (marked (doneTo (holdsOf w ++ T q) p))⟩) : ℝ)

end APFBuilder.K2OneRun
