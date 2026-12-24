/-
name: APFSEO_The_moves_of_that_trial_are_run_on_two_data_rings_by_wires_of_the_original_two_modulators_one_list_for_each_word_the_same_for_every_memory
title: The moves of that trial are run on two data rings by wires of the original two modulators, one list for each word, the same for every memory
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. path_by_wires, path_reads, still, lift_data: the wires and what they do.
 2. seated_wires, actual_start: from a memory that is really there.
note: It says how the marks are drawn, and nothing of which words the original rules allow. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoDataRingsPutBackIntoTheMemoryOfTwoModulators
import Theorems.Thm_APFSEO_One_word_from_the_seat_covers_the_preparation_the_steps_between_the_test_and_every_draw_at_one_bill_of_four_units_and_four_such_bills_read_the_two_channels_at_each_stage
import Definitions.Def_APFSEO_TheReadingMadeOfWholeWordsFromTheSeat

set_option autoImplicit false

namespace RingExperiment

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open MobiusStudy TwoRingStudy Complex

open APFMark.Inside APFMark.Wired

theorem all_pairs (x : ofMarks.X 1) : DrawnAs (pack x) x := by
  have f : firstOf (pack x) = (x 0).1 := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · fin_cases i
      rfl
    · fin_cases j <;> rfl
  have s : secondOf (pack x) = (x 1).1 := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · fin_cases i
      rfl
    · fin_cases j <;> rfl
  refine ⟨by rw [f]; exact (x 0).2,by rw [s]; exact (x 1).2,funext fun r => ?_⟩
  fin_cases r
  · exact Subtype.ext f
  · exact Subtype.ext s

theorem lift_data (h : Hold 2) (x : ofMarks.X 2) :
    dataPair (ofMarks.act 2 (lift h) x) = ofMarks.act 1 h (dataPair x) := by
  funext i
  rfl

theorem still (l : List (Hold 2)) (x : ofMarks.X 2) : path l x 0 = x 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih =>
    change path l (ofMarks.act 2 (lift h) x) 0 = _
    rw [ih]
    rfl

/-- All the data moves, including alignment for a test, use a single list
    per chosen word, the same for every starting memory. This is an equality
    of drawn actions and makes no claim about an external admission rule. -/
theorem path_by_wires (l : List (Hold 2)) :
    ∃ L : List (Wire twoModulators.dims), ∀ z (x : ofMarks.X 2),
      DrawnAs z (dataPair x) →
        DrawnAs (runAll L z) (dataPair (path l x)) ∧ path l x 0 = x 0 := by
  induction l with
  | nil => exact ⟨[],fun _ _ h => ⟨h,rfl⟩⟩
  | cons h l ih =>
    obtain ⟨M,hm⟩ := every_hold_is_run_by_the_original_wires h
    obtain ⟨L,hl⟩ := ih
    refine ⟨M ++ L,fun z x hx => ⟨?_,still _ _⟩⟩
    have he : DrawnAs (runAll M z) (dataPair (ofMarks.act 2 (lift h) x)) := by
      rw [lift_data]
      exact hm z _ hx
    have e : runAll (M ++ L) z = runAll L (runAll M z) := List.foldl_append
    rw [e]
    exact (hl _ _ he).1

/-- Read against the same fixed reference after any word of holds. -/
theorem path_reads (l : List (Hold 2)) (x : ofMarks.X 2) :
    readAgainst (ofMarks.outs 2 (path l x)) =
      doneTo l (readAgainst (ofMarks.outs 2 x)) := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih =>
    change readAgainst (ofMarks.outs 2 (path l (ofMarks.act 2 (lift h) x))) = _
    rw [ih,ofMarks.acts,a_lifted_hold_acts_on_the_readings]
    rfl

theorem seated_wires (l : List (Hold 2)) :
    ∃ L : List (Wire twoModulators.dims), ∀ x : ofMarks.X 2,
      readAgainst (ofMarks.outs 2 x) = initial →
        DrawnAs (runAll L (pack (dataPair x))) (dataPair (path l x)) ∧
        path l x 0 = x 0 ∧ readAgainst (ofMarks.outs 2 (path l x)) = output l := by
  obtain ⟨L,hl⟩ := path_by_wires l
  refine ⟨L,fun x hx => ?_⟩
  obtain ⟨run,ref⟩ := hl _ x (all_pairs _)
  exact ⟨run,ref,by rw [path_reads,hx];rfl⟩

/-- In particular the input for this assertion exists for every word. -/
theorem actual_start (l : List (Hold 2)) :
    let x := (seatM ofMarks 2).1
    ∃ L : List (Wire twoModulators.dims),
      DrawnAs (pack (dataPair x)) (dataPair x) ∧
      DrawnAs (runAll L (pack (dataPair x))) (dataPair (path l x)) ∧
      path l x 0 = x 0 ∧ readAgainst (ofMarks.outs 2 (path l x)) = output l := by
  intro x
  obtain ⟨L,h⟩ := seated_wires l
  exact ⟨L,all_pairs _,h x (funext fun o => seatM_reads ofMarks 2 o)⟩

end RingExperiment
