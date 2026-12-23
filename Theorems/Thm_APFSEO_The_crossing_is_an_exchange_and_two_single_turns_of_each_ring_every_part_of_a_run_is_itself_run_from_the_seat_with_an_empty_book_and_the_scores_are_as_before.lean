/-
name: APFSEO_The_crossing_is_an_exchange_and_two_single_turns_of_each_ring_every_part_of_a_run_is_itself_run_from_the_seat_with_an_empty_book_and_the_scores_are_as_before
title: The crossing is an exchange and two single turns of each ring, every part of a run is itself run from the seat with an empty book, and the scores are as before
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. crossing_raw, turn_is_one_knock, same_after_crossing: the crossing taken apart.
 2. every_prefix: each cut is a state that is really reached.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheCrossingAsFiveOrdinaryHolds
import Theorems.Thm_APFSEO_The_moves_of_that_trial_are_run_on_two_data_rings_by_wires_of_the_original_two_modulators_one_list_for_each_word_the_same_for_every_memory
import Definitions.Def_APFSEO_TwoDataRingsPutBackIntoTheMemoryOfTwoModulators

set_option autoImplicit false

namespace RingExperiment

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open MobiusStudy TwoRingStudy Complex

theorem crossing_raw (o : TwoRingStudy.Raw) : doneTo crossingWord o = invert o := by
  funext ⟨i,b⟩
  fin_cases i <;> cases b <;>
    simp [doneTo,crossingWord,exchangeHold,oneKnock,Hold.act,mono,invert]

theorem turn_is_one_knock : turn = oneKnock 1 := rfl

/-- The same observations after both implementations for any continuation
    consisting of holds followed by any selected greatest-draw test. -/
theorem same_after_crossing (eps : NNReal) (l r : List (Hold 2)) (e : TwoRingStudy.Raw) :
    wholeScore eps e (l ++ crossingWord ++ r) =
      wholeScore eps e (l ++ [cross] ++ r) := by
  have acts (u v : List (Hold 2)) (o : TwoRingStudy.Raw) :
      doneTo (u ++ v) o = doneTo v (doneTo u o) := List.foldl_append
  rw [same_bill,same_bill,output,output,acts,acts l crossingWord,acts,acts l [cross],crossing_raw]
  rfl

/-- Every finite prefix actually runs from the common start with empty book,
    even when the crossing is decomposed. No topology on paths is posited. -/
theorem every_prefix (m : Made) (eps : NNReal) (l : List (Hold 2)) (n : ℕ) :
    ∃ x, Runs m eps (l.take n) (seatM m 2) x ∧
      obs m x = output (l.take n) ∧
      ∀ k, keptByFragments (Rec := APFSib.HeldRingWorld.Rec) APFSib.HeldRingWorld.keptFrag
        k (after (l.take n) (Word.nil 2)) = ∅ := by
  obtain ⟨x,h⟩ := run m eps (l.take n) (seatM m 2) rfl
  refine ⟨x,h,?_,fun k => empty_at_every_index k _⟩
  rw [h.2.2.2.1,show obs m (seatM m 2) = initial from funext fun o => seatM_reads m 2 o]
  rfl

end RingExperiment
