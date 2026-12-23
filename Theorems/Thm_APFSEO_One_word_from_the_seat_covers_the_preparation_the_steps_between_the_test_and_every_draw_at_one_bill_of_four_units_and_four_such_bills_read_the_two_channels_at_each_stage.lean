/-
name: APFSEO_One_word_from_the_seat_covers_the_preparation_the_steps_between_the_test_and_every_draw_at_one_bill_of_four_units_and_four_such_bills_read_the_two_channels_at_each_stage
title: One word from the seat covers the preparation the steps between the test and every draw at one bill of four units, and four such bills read the two channels at each stage
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. whole_menu, same_bill, launch: the whole trial at one budget.
 2. full_readout, full_experiment: the two runs read so.
 3. receipt: the sizes of the greatest draws, twenty in all.
note: The reference ring is supplied. An APF SEO side study. It asks for no change of count. The weights are squared sizes, and no chance is read from them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheReadingMadeOfWholeWordsFromTheSeat
import Theorems.Thm_APFSEO_Two_runs_from_one_middle_state_on_held_rings_one_with_a_crossing_put_in_end_in_different_channels_as_read_by_whole_trials_with_their_own_bills
import Definitions.Def_APFSEO_TheGreatestDrawOfATrialAndTheReadingMadeOfFourBills

set_option autoImplicit false

namespace RingExperiment

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open MobiusStudy TwoRingStudy Complex

/-- One original word includes preparation, interventions, test alignment and
    drawings. Every admissible draw is covered at the single launch budget. -/
theorem whole_menu (m : Made) (eps : NNReal) (l : List (Hold 2)) (e : TwoRingStudy.Raw) :
    let moves := l ++ [toSeat e]
    let S := greatest e (output l)
    (∀ R, CtM m eps (cap eps) 2 (seatM m 2) ⟨2,testWord moves R⟩ ↔ R ⊆ S) ∧
    CtM m eps (cap eps) 2 (seatM m 2) ⟨2,testWord moves S⟩ ∧
    calibration eps 2 (resource 2 ⟨2,testWord moves S⟩) = eps * S.card ∧
    calibration eps 2 (resource 2 ⟨2,testWord moves S⟩) ≤ cap eps 2 := by
  intro moves S
  have eq : marked (doneTo moves (readAgainst (m.outs 2 (seatM m 2).1))) = S := by
    rw [show readAgainst (m.outs 2 (seatM m 2).1) = initial from funext fun o => seatM_reads m 2 o]
    simp only [S,greatest,moves,output,doneTo,List.foldl_append]
  have menu := APFAuditor.Fixed279.exactMenu m eps (cap eps) (fun _ => le_rfl)
    moves (seatM m 2) rfl
  rw [eq] at menu
  have paid := (menu S).mpr (Finset.Subset.refl S)
  exact ⟨menu,paid,by rw [bill,testWord_draws],paid.2⟩

theorem same_bill (eps : NNReal) (e : TwoRingStudy.Raw) (l : List (Hold 2)) :
    wholeScore eps e l = centered eps e (output l) := by
  rw [wholeScore,bill,testWord_draws,draw_count,centered_count,cap]
  push_cast
  ring

theorem launch (p : TwoRingStudy.Raw) : output [fromSeat p] = p :=
  every_reading_is_reached_from_the_seat p

/-- Four launch bills with a fixed calibration on the in-phase reference. -/
theorem full_readout (eps : NNReal) (hp : 0 < eps) (l : List (Hold 2)) :
    result eps l = readPair (output l) := by
  rw [← calibrate eps hp]
  simp only [result,channels,fromScores,same_bill,launch]

theorem full_experiment (eps : NNReal) (hp : 0 < eps) :
    result eps [fromSeat same] = ket0 ∧
    Balanced (result eps [fromSeat same,turn]) ∧
    Balanced (result eps [fromSeat same,turn,cross]) ∧
    result eps [fromSeat same,turn,turn] = ket1 ∧
    result eps [fromSeat same,turn,cross,turn] = (-I) • ket0 := by
  simp only [full_readout eps hp]
  have bal := balanced_and_interfering second_ok second_passes
  have h := launch same
  change readPair (output [fromSeat same]) = ket0 ∧
    Balanced (readPair (second (output [fromSeat same]))) ∧
    Balanced (readPair (invert (second (output [fromSeat same])))) ∧
    readPair (second (second (output [fromSeat same]))) = ket1 ∧
    readPair (second (invert (second (output [fromSeat same])))) = (-I) • ket0
  rw [h]
  exact ⟨endpoints.1,bal.1,bal.2.2.1,second_interferes.2⟩

/-- Each entry is a distinct maximal draw, in reference order A, B, C, D. -/
theorem receipt :
    counts [fromSeat same] = ![4,2,2,2] ∧
    counts [fromSeat same,turn] = ![3,3,3,1] ∧
    counts [fromSeat same,turn,turn] = ![2,4,2,2] ∧
    counts [fromSeat same,turn,cross] = ![1,3,1,1] ∧
    counts [fromSeat same,turn,cross,turn] = ![2,2,0,2] := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    rw [counts,draw_count] <;> decide

end RingExperiment
