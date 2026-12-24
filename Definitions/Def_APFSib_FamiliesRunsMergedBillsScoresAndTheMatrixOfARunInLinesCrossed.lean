/-
name: APFSib_FamiliesRunsMergedBillsScoresAndTheMatrixOfARunInLinesCrossed
title: Families runs merged bills scores and the matrix of a run in lines crossed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Fam, count, number, after, through, marks, bill, net, score, Same, restOf, alone, does, num. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_FamiliesDrawingsNumbersSharesAndThePartsOfTheFieldsEndAndTheCirclesEndWithRunsOfCrossings
import Theorems.Thm_APFSib_Fourteen_results_said_of_runs_of_crossings_on_the_drawn_form_among_them_that_a_familys_number_is_its_members_numbers_added_up

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant

variable {n : ℕ}

/-- a family: a list of settled forms -/
abbrev Fam (n : ℕ) : Type := List (Settled' n)

/-- how often an output stands marked in a family, less how often it does not -/
def count (P : Fam n) (i : Rd n) : ℤ := (P.map fun x => if data x i = true then 1 else -1).sum

/-- a family's number -/
noncomputable def number (P : Fam n) : Fin n → ℂ := famNum (P.map data)

/-- runs merged, done to a family -/
def after (S : List (DataRun n)) (P : Fam n) : Fam n := S.flatMap fun u => P.map (crossed u.lines)

/-- first `Uo`, then `S`, then `V`, each merged -/
def through (V S Uo : List (DataRun n)) : List (DataRun n) := V.flatMap fun v => S.flatMap fun w => Uo.map fun u => (u.andThen w).andThen v

/-- the outputs of the data that stand marked -/
def marks (x : Settled' n) : Finset (Rd n) := Finset.univ.filter fun i => data x i = true

/-- the bill for drawing what stands marked: `ε` for each -/
def bill (eps : ℝ) (x : Settled' n) : ℝ := eps * (marks x).card

/-- a bill, less half of the full bill -/
noncomputable def net (eps : ℝ) (x : Settled' n) : ℝ := bill eps x - eps * (2 * n) / 2

/-- **The score** of a test family `E` on a family `P` with the runs `S` between: cross a run, cross the test for `e`, count the marks; add up over all members -/
noncomputable def score (eps : ℝ) (T : Outs n → DataRun n) (E : Fam n) (S : List (DataRun n)) (P : Fam n) : ℝ :=
  (E.flatMap fun e => S.flatMap fun u => P.map fun x => net eps (crossed (T (data e)).lines (crossed u.lines x))).sum

/-- runs merged that nothing tells apart, whatever is done before, whatever is done after, and whatever is asked -/
def Same (eps : ℝ) (T : Outs n → DataRun n) (S S' : List (DataRun n)) : Prop :=
  ∀ (V Uo : List (DataRun n)) (E P : Fam n), score eps T E (through V S Uo) P = score eps T E (through V S' Uo) P

/-- the form at rest whose data read `o`, the reference unmarked -/
def restOf (o : Outs n) : Settled' n :=
  ⟨TheMoverDrawn.rest (TheMoverDrawn.twoMovers n) (Fin.cases (false, false) fun r => (o (r, false), o (r, true))), TheMoverDrawn.a_rest_is_settled _ _⟩

/-- two settled forms that together leave a count at ring `r` alone -/
def alone (r : Fin n) : Fam n := [restOf fun _ => true, restOf fun p => decide (p.1 = r)]

/-- **What a run does,** as a matrix: its column at `r` is read off the two forms of `alone r` after the run -/
noncomputable def does (u : DataRun n) : Matrix (Fin n) (Fin n) ℂ := of fun a r => -(1 / 2) * number (after [u] (alone r)) a

/-- what runs merged do -/
noncomputable def num (S : List (DataRun n)) : Matrix (Fin n) (Fin n) ℂ := (S.map does).sum

variable {eps : ℝ} {T : Outs n → DataRun n}

end APFSib.Lines
