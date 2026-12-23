/-
name: APFSib_TheFourthPowerMadeToSumToOne
title: The fourth power, made to sum to one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the final pieces, Closet 81a62968e, 22 December 2026, on the author's word to him of 20:09, "Derive the final pieces"; research, carried under record 196.
 Definitions are placed apart from theorems. One bound letter is renamed, as the gate asks. No statement is changed.
status: definitions only.
statement: in words.
 fourth: the square of an answer's share over the sum of such squares.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_FiveLinesOnHowOftenAnAnswerComesFourOfOneTrialAndOneThatSetsTwoTrialsSideBySide
import Theorems.Thm_APFSib_five_lines_on_how_often_an_answer_comes_each_set_beside_an_installed_sentence_give_the_trace_rule_where_two_idle_members_can_be_held_beside

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {k j n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- The fourth power, made to sum to one. -/
noncomputable def fourth (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (o : Fin k) : ℝ := M.of eps (T g) P o ^ 2 / ∑ o', M.of eps (T g) P o' ^ 2

end APFSib.ClosingOnTheOccupant
