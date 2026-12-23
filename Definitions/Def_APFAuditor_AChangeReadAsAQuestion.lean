/-
name: APFAuditor_AChangeReadAsAQuestion
title: A change read as a question
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 292, checks on the closing theorem and on equal shares, Closet 994fea0da, auditor/292/check, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 test: the question that a change is, when only its return is read.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_TheStateThatAChangeMakes
import Definitions.Def_APFSib_AChangeAndThenAQuestionAsOneQuestionAndWhatIsAskedOfChancesThatAreFactsOfTheBills
import Theorems.Thm_APFAuditor_on_two_axes_pooled_a_question_of_share_one_half_may_have_the_number_one_or_nought_under_the_four_conditions_of_chances
import Theorems.Thm_APFSib_any_state_of_the_fragment_is_made_afresh_from_any_other_by_one_change_of_the_fragment
import Theorems.Thm_APFSib_the_share_of_a_question_after_a_change_is_the_share_of_the_change_and_the_question_run_together
import Theorems.Thm_APFSib_from_two_conditions_on_chances_one_of_bills_and_one_of_runs_questions_with_equal_shares_have_equal_chances_and_with_sums_of_one_the_chances_are_the_shares

set_option autoImplicit false

namespace APFAuditor.Reset292

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant APFAuditor.Mix292

variable (eps : ℝ) (heps : 0 < eps) (T : Outs 2 → List (Hold 2)) (hT : ∀ o, Tests (T o) o)

def test (p : Change eps T) : Question eps T :=
  ⟨p.N,p.L,p.E,p.hN,p.hL,fun F => (p.all F).le⟩

end APFAuditor.Reset292
