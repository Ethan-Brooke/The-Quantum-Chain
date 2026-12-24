/-
name: APFSib_AStepThatGoesByWhatIsReadAndWhatIsKept
title: A step that goes by what is read and what is kept
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the kept record tested (Closet sib/Research/The_kept_record_tested_2026-12-23), 23 December 2026, 19:20. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: GoesByWhatIsRead. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_The_closing_theorem_and_K4_and_K5_hold_for_any_step_of_the_rebuilt_occupant_that_does_the_plain_things_K4_with_what_is_drawn_staying_while_other_marks_are_drawn

set_option autoImplicit false

namespace APFSib.AnyStep

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant

variable {M : Made}

/-- **It goes by what is read and what is kept,** and by nothing else of how the rings are made. -/
def GoesByWhatIsRead (s : Steps M) : Prop := ∀ {g h : ℕ} (f : Fr g h) (x x' : StM M g) (y : StM M h),
  readAgainst (M.outs g x.1) = readAgainst (M.outs g x'.1) → x.2 = x'.2 → s.R g h f x y →
    ∃ y', s.R g h f x' y' ∧ readAgainst (M.outs h y.1) = readAgainst (M.outs h y'.1) ∧ y.2 = y'.2

end APFSib.AnyStep
