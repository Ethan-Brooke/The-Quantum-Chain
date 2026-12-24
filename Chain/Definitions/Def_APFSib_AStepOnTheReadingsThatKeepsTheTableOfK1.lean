/-
name: APFSib_AStepOnTheReadingsThatKeepsTheTableOfK1
title: A step on the readings that keeps the table of K1
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the case tied together (Closet sib/Research/The_case_tied_together_2026-12-23), 23 December 2026, 18:35. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: KeepsK1sTable. Said of completed scores.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheMirrorOnOneRing
import Theorems.Thm_APFSib_The_holds_of_n_held_rings_are_exactly_the_steps_that_change_no_bill_of_two_readings_or_of_one_with_the_other_knocked_and_the_mirror_changes_only_the_second
import Theorems.Thm_APFSib_The_two_ended_score_is_what_completed_runs_pay_and_the_only_additive_reading_of_matrices_that_says_so_and_the_words_of_K2_and_K3_and_K5_that_carry_it_are_bills

set_option autoImplicit false

namespace APFSib.SaidInBills

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K2OnTheOccupant APFSib.K1OnNRings APFSib.K1FromTheTable Matrix

open APFSib.HoldFromTheBill hiding score alike

open APFSib.RingsFromTheKnock

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

/-- A step keeps K1's table when it changes no entry of it. -/
def KeepsK1sTable (f : Outs n → Outs n) : Prop := ∀ o p, runScore eps T [f o] [[]] [f p] = runScore eps T [o] [[]] [p]

end APFSib.SaidInBills
