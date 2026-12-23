/-
name: APFSib_HowOftenAnAnswerOfMarksComes
title: How often an answer of marks comes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 howOften: the comings of an answer in one round, over the length of the round.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_LawsOfForm_Modulator
import Definitions.Def_APFSib_MarksThatRunByThemselvesTheirAnswersAndTheModulatorKnockedByALoopOfFiveCrosses
import Definitions.Def_APFSib_WhatIsAskedOfChancesAndOfLikelierWithNoRunInPlaceOfNought
import Theorems.Thm_APFSib_finitely_many_marks_come_round_the_modulator_in_a_loop_of_five_crosses_after_twenty_steps_and_a_completed_runs_bill_over_the_whole_is_how_often_two_readings_are_alike
import Theorems.Thm_APFSib_from_an_answer_to_which_no_run_leads_has_nought_with_the_other_conditions_an_answer_of_share_nought_has_nought

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

namespace Marks

variable {k : ℕ} (m : Marks k)

/-- How often an answer comes: its comings in one round, over the length of the round. -/
noncomputable def howOften (o : Fin k) : ℝ := ((comings m.comes o (m.come_round.choose + m.come_round.choose_spec.choose) - comings m.comes o m.come_round.choose : ℕ) : ℝ) / m.come_round.choose_spec.choose

end Marks

end APFSib.ClosingOnTheOccupant
