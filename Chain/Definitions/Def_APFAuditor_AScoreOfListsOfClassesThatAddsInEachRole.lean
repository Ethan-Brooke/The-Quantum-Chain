/-
name: APFAuditor_AScoreOfListsOfClassesThatAddsInEachRole
title: A score of lists of classes that adds in each role
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 278, Closet auditor/278-db1621ef, 22 December 2026, on MSG builder 612; research, carried under record 196.
status: definitions only.
statement: in words.
 1. collection: what the records see of all the members of one list and of all the members of the other, multiplied and added over the records.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_the_completed_score_on_any_kept_records_at_one_positive_cost_meets_K1_as_Paper_5_asks_it_with_nothing_asked_of_holds_or_of_which_readings_are_met

set_option autoImplicit false

namespace APFAuditor.Paid278

open APFBuilder.K1Closed

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFAuditor.Home275

section Operation

variable {Q : Type*} {n : ℕ}

section Families

variable {W : Type*} [Fintype W]

noncomputable def collection (eps : ℝ) (v : Q → W → ℝ) (L R : List Q) : ℝ :=
  ∑ a, eps * ((L.map v).sum a * (R.map v).sum a)

end Families

end Operation

end APFAuditor.Paid278
