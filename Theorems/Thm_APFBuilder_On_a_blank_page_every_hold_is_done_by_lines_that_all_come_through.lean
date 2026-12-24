/-
name: APFBuilder_On_a_blank_page_every_hold_is_done_by_lines_that_all_come_through
title: On a blank page every hold is done by lines that all come through
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 24 December 2026, on the author's word of 13:24 ("Let's get b06 first"), with the strict rule taken from Auditor 330, passed by Auditor 332 and landed on record 284. The form of rings and movers is Sib's (rows 5625 and 5626). No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A hold is done by lines when they do it from every settled form. While records stand, only lines that are not held back come through.
 Proved here: on_a_blank_page_every_hold.
note: It carries the drawn example of record 284, whose scope stands word for word in the note of the file that has its ends. One drawn example, and nothing of the world: B06 stays installed as it is. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_WhatItIsForLinesToDoAHoldWhileRecordsStand
import Theorems.Thm_APFBuilder_Whatever_lines_are_crossed_a_recorded_output_reads_as_it_did_and_the_marks_that_may_stand_or_not_and_once_drawn_stay_are_the_records_one_for_each_output
import Definitions.Def_APFBuilder_TheMarksOfThePageOneByOneAndWhatItIsToBeARecordAndToTellTheTruth

set_option autoImplicit false

namespace APFBuilder.TheBookDrawn

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant APFB06.SentenceBySentence

open APFSib.TheMoverDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFBuilder.OccupantRebuilt APFBuilder.AnyRule APFSib.OnMarks

open APFSib.HeldRingWorld hiding step

variable {g h : ℕ}

theorem on_a_blank_page_every_hold (H : Hold (g + 1)) : ∃ w, DoesIt ∅ H w := by
  obtain ⟨w, hw⟩ := every_hold_is_a_run_of_crossings (twoMovers g) (two_movers_reach_every_exchange g) H
  exact ⟨w, fun ℓ _ => nothing_holds_a_blank_page ℓ, hw⟩

end APFBuilder.TheBookDrawn
