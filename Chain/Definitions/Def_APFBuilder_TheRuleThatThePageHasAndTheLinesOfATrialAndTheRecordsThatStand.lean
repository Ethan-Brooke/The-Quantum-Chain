/-
name: APFBuilder_TheRuleThatThePageHasAndTheLinesOfATrialAndTheRecordsThatStand
title: The rule that the page has and the lines of a trial and the records that stand
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 24 December 2026, on the author's word of 13:24 ("Let's get b06 first"), with the strict rule taken from Auditor 330, passed by Auditor 332 and landed on record 284. The form of rings and movers is Sib's (rows 5625 and 5626). No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: thePages, asPage, linesOf, linesOfAll, recordsThatStand, room. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheStrictStepAHoldRunsOnlyIfItLeavesEachKeptOutputAsItWasWhateverTheRingsRead
import Theorems.Thm_APFSib_Twelve_more_results_hold_in_lines_crossed_among_them_one_drawing_one_form_and_one_number_one_form_and_the_grid_and_the_older_K1_K2_and_K5
import Definitions.Def_APFBuilder_WhatItIsForLinesToDoAHoldWhileRecordsStand
import Theorems.Thm_APFBuilder_On_a_blank_page_every_hold_is_done_by_lines_that_all_come_through

set_option autoImplicit false

namespace APFBuilder.TheBookDrawn

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant APFB06.SentenceBySentence

open APFSib.TheMoverDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFBuilder.OccupantRebuilt APFBuilder.AnyRule APFSib.OnMarks

open APFSib.HeldRingWorld hiding step

variable {g h : ℕ}

/-- **the rule of the book that the page has.** It is read off the page, and not laid on it. A hold can be done when there are lines that do it and that all come through. It leaves
the book as it was. A drawing puts its record there -/
@[reducible] def thePages : AfterARecord where
  runs K H _ := ∃ w, DoesIt K H w
  left K _ _ := K
  drew K o _ := insert o K
  free H _ := on_a_blank_page_every_hold H
  none _ _ := rfl

/-- a state of the tree's world, as a page at rest -/
def asPage (x : StM byCrossings g) : Page g := pageRest (outOf x.1.1) x.2

open Classical in
/-- the lines of a hold while the records `K` stand: some that do it and come through, if there are any. Of a drawing: its record's own line -/
noncomputable def linesOf : {g h : ℕ} → Finset (Rd g) → Fr g h → List (PName g)
  | _, _, K, .hold H => if e : ∃ w, DoesIt K H w then e.choose.map Sum.inl else []
  | _, _, _, .draw o => [Sum.inr o]

/-- the lines of a whole trial, begun while the records `K` stand -/
noncomputable def linesOfAll : {g h : ℕ} → Finset (Rd g) → Word Fr g h → List (PName g)
  | _, _, _, .nil _ => []
  | _, _, K, .cons (.hold H) w => linesOf K (.hold H) ++ linesOfAll K w
  | _, _, K, .cons (.draw o) w => linesOf K (.draw o) ++ linesOfAll (insert o K) w

/-- the marks of a page that are records, and stand -/
noncomputable def recordsThatStand (z : Page g) : Finset (Mark g) := by
  classical exact Finset.univ.filter fun μ => IsARecord μ ∧ stands μ z = true

/-- the room of the page, in marks -/
def room (g : ℕ) : NNReal := (2 * g : ℕ)

end APFBuilder.TheBookDrawn
