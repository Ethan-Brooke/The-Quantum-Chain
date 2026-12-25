/-
name: APFBuilder_WhatItIsForLinesToDoAHoldWhileRecordsStand
title: What it is for lines to do a hold while records stand
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 24 December 2026, on the author's word of 13:24 ("Let's get b06 first"), with the strict rule taken from Auditor 330, passed by Auditor 332 and landed on record 284. The form of rings and movers is Sib's (rows 5625 and 5626). No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: DoesIt. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheMarksOfThePageOneByOneAndWhatItIsToBeARecordAndToTellTheTruth
import Theorems.Thm_APFBuilder_Whatever_lines_are_crossed_a_recorded_output_reads_as_it_did_and_the_marks_that_may_stand_or_not_and_once_drawn_stay_are_the_records_one_for_each_output

set_option autoImplicit false

namespace APFBuilder.TheBookDrawn

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant APFB06.SentenceBySentence

open APFSib.TheMoverDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFBuilder.OccupantRebuilt APFBuilder.AnyRule APFSib.OnMarks

open APFSib.HeldRingWorld hiding step

variable {g h : ℕ}

/-- the crossings `w` do the hold `H`, and none of them is held back while the records `K` stand -/
def DoesIt (K : Finset (Rd g)) (H : Hold (g + 1)) (w : List (Name (g + 1) 2)) : Prop :=
  (∀ ℓ ∈ w, held K ℓ = false) ∧ ∀ x, Settled (twoMovers g) x → reads (run (twoMovers g) w x) = H.act (reads x)

end APFBuilder.TheBookDrawn
