/-
name: APFBuilder_AFormWithEveryDataRingKnockedTwiceAndAFamilyTestedByOneFormAndThreePagesOfTwoDataRings
title: A form with every data ring knocked twice and a family tested by one form and three pages of two data rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 25 December 2026, for the seven cases that fail in the book The Quantum Chain, stated as the pull-back seat asked (25 December, 18:07). Carried on the author's word of 25 December, 18:25 ("Yes"), given for when the Auditor had passed it. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: opp, billed, scored, like, quarterOn, opposite. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_Twelve_more_results_hold_in_lines_crossed_among_them_one_drawing_one_form_and_one_number_one_form_and_the_grid_and_the_older_K1_K2_and_K5

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant APFMark.Inside APFBuilder.FamiliesAsForms APFBuilder.Derived662 APFBuilder.Derived661

open scoped ComplexOrder

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

/-- a form with every data ring knocked twice -/
def opp (x : Settled' n) : Settled' n := crossed ((knock n).andThen (knock n)).lines x

/-- a family tested by one form: its marks, and its score -/
noncomputable def billed (eps : ℝ) (T : Outs n → DataRun n) (e : Settled' n) (P : Fam n) : ℝ := (P.map fun x => bill eps (crossed (T (data e)).lines x)).sum

noncomputable def scored (eps : ℝ) (T : Outs n → DataRun n) (e : Settled' n) (P : Fam n) : ℝ := (P.map fun x => net eps (crossed (T (data e)).lines x)).sum

/-- the chapter's three pages, two data rings each: the second ring like the first, a quarter turn on from it, and opposite to it. Their numbers are (1, 1), (1, i) and (1, -1) -/
def like : Settled' 2 := restOf fun _ => false

def quarterOn : Settled' 2 := restOf fun p => decide (p = (1, false))

def opposite : Settled' 2 := restOf fun p => decide (p.1 = 1)

end APFSib.Lines
