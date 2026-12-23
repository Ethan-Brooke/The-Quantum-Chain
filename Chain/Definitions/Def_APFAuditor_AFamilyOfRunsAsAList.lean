/-
name: APFAuditor_AFamilyOfRunsAsAList
title: A family of runs, as a list
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 281, Closet branch commit 64bb1c77e, 22 December 2026, in answer to Sib 660 and MSG builder 617; research, carried under record 196.
status: definitions only.
statement: in words.
 1. Family: a list of runs.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_its_clauses_together_in_one_statement_and_all_that_it_takes_is_met_together

set_option autoImplicit false

namespace APFAuditor.Return281

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open scoped ComplexOrder

open APFSib.K2OnTheOccupant

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

abbrev Family (n : ℕ) := List (List (RMove n))

end APFAuditor.Return281
