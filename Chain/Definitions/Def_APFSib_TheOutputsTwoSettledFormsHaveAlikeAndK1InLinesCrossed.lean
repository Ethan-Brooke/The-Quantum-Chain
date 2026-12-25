/-
name: APFSib_TheOutputsTwoSettledFormsHaveAlikeAndK1InLinesCrossed
title: The outputs two settled forms have alike and K1 in lines crossed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: alikeAt, pairScore, K1. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_on_every_occupant_of_B06_in_held_rings_K1s_classes_are_the_original_objects_and_each_score_is_the_bill_of_a_protocol_that_draws_what_two_objects_have_alike
import Definitions.Def_APFSib_TrialsMadeOfWholeRunsAndDrawingsAndARuleOfTheBookAskedOnceForEach
import Theorems.Thm_APFSib_By_any_rule_that_puts_nothing_on_an_empty_book_runs_and_then_drawing_what_stands_marked_goes_and_is_billed_a_price_for_each_mark_once

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant APFBuilder.K1Families APFBuilder.K1Bound

open scoped ComplexOrder

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

/-- the outputs that two settled forms have alike -/
def alikeAt (x y : Settled' n) : Finset (Rd n) := Finset.univ.filter fun i => data x i = data y i

/-- **the comparison of two settled forms:** `ε` for each output they have alike, less half of the full bill -/
noncomputable def pairScore (eps : ℝ) (x y : Settled' n) : ℝ := eps * (alikeAt x y).card - eps * (2 * n) / 2

/-- **K1, in lines crossed.** `C` is the room there is. -/
structure K1 (eps C : ℝ) (T : Outs n → DataRun n) : Prop where
  /-- the comparison is linear in each, faithful and never less than nought on itself, with the two roles exchanged by one map, as Paper 5 asks -/
  as_Paper_5_asks : K1Holds (pairScore eps (n := n))
  /-- two forms are one completed preparation, and one completed test, exactly when their data read alike -/
  told_by_the_data : ∀ x y : Settled' n, (prepClass (pairScore eps) x = prepClass (pairScore eps) y ↔ data x = data y) ∧
    (testClass (pairScore eps) x = testClass (pairScore eps) y ↔ data x = data y)
  /-- and the data can read anything -/
  every_reading : ∀ o : Outs n, ∃ x : Settled' n, data x = o
  /-- the comparison is run: cross the test for `e` from `x`, and as many outputs stand marked as `e` and `x` have alike -/
  is_run : ∀ e x : Settled' n, (marks (crossed (T (data e)).lines x)).card = (alikeAt e x).card ∧ score eps T [e] [nothing] [x] = pairScore eps e x
  /-- a full bill is drawn, no bill is more, and there is room for it -/
  bills : 0 < eps ∧ (∃ x : Settled' n, bill eps x = eps * (2 * n)) ∧ ∀ x : Settled' n, bill eps x ≤ eps * (2 * n) ∧ bill eps x ≤ C
  /-- and by any rule of the book it is a trial: do the test's run, and draw what stands marked. It goes, it draws as many outputs as `e` and `x` have alike, and the comparison is
  its bill less half of the full bill. Whatever acts follow, there is room for the bill of it all -/
  is_a_trial : ∀ (ρ : Rule n) (e x : Settled' n), (∃ K, Goes ρ (trial [T (data e)] x) (x, ∅) (crossed (T (data e)).lines x, K)) ∧ (drawnIn (trial [T (data e)] x)).card = (alikeAt e x).card ∧
    pairScore eps e x = billOf eps (trial [T (data e)] x) - eps * (2 * n) / 2 ∧ ∀ w, billOf eps (trial [T (data e)] x ++ w) ≤ C
  /-- the whole drawing: from some form every output is drawn in one trial, for the full bill, and nothing after it adds to the bill -/
  whole : ∀ ρ : Rule n, ∃ x : Settled' n, (∀ o, data x o = true) ∧ (∃ K, Goes ρ (trial [] x) (x, ∅) (x, K)) ∧ drawnIn (trial [] x) = Finset.univ ∧ billOf eps (trial [] x) = eps * (2 * n) ∧
    ∀ w, billOf eps (trial [] x ++ w) = eps * (2 * n)
  /-- the comparison of families that adds up their members' is half `ε` times the net counts, output by output -/
  families : ∀ E P : Fam n, sumScore (pairScore eps) E P = ∑ i, eps / 2 * ((count E i : ℝ) * (count P i : ℝ))
  /-- it is what is paid with nothing crossed between -/
  families_are_run : ∀ E P : Fam n, score eps T E [nothing] P = sumScore (pairScore eps) E P
  /-- it too is as Paper 5 asks, and its classes are the net counts -/
  families_as_Paper_5_asks : K1Holds (sumScore (pairScore eps (n := n)))
  families_told : ∀ P P' : Fam n, (prepClass (sumScore (pairScore eps)) P = prepClass (sumScore (pairScore eps)) P' ↔ ∀ i, count P i = count P' i) ∧
    (testClass (sumScore (pairScore eps)) P = testClass (sumScore (pairScore eps)) P' ↔ ∀ i, count P i = count P' i)

end APFSib.Lines
