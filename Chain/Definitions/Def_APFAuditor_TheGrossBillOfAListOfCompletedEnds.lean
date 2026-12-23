/-
name: APFAuditor_TheGrossBillOfAListOfCompletedEnds
title: The gross bill of a list of completed ends
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 293, two controls on what completed readings tell, Closet 3f276ad79, auditor/293/check, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 gross: eps for each marked output of each end, added, over fresh launches.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFBuilder_TheCompletedEndsThatAnEventLeavesOnAStateTheWholeItIsMeasuredAgainstAndWhatItIsForANumberToBeAFactOfTheTrial
import Theorems.Thm_APFBuilder_a_question_asked_after_a_change_and_the_two_run_together_are_one_trial_run_for_run_with_the_same_ends_the_same_bills_and_the_same_whole

set_option autoImplicit false

namespace APFAuditor.Reference293

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant APFBuilder.OneTrial

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps)
  (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

noncomputable def gross (zs : List (Outs n)) : ℝ :=
  (zs.map fun z => eps * (marked z).card).sum

end APFAuditor.Reference293
