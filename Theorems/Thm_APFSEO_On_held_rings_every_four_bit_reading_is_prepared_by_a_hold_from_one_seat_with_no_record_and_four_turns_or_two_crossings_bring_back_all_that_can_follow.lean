/-
name: APFSEO_On_held_rings_every_four_bit_reading_is_prepared_by_a_hold_from_one_seat_with_no_record_and_four_turns_or_two_crossings_bring_back_all_that_can_follow
title: On held rings every four bit reading is prepared by a hold from one seat with no record, and four turns or two crossings bring back all that can follow
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. run, prepare, no_kept_key: hold words run from an empty book and keep it empty.
 2. preserves: comparisons are as before.
 3. restore, return_words: the return is in every paid future.
note: The reference ring is supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheSecondRingsTurnAndTheCrossingAsHoldsOfThreeRings
import Theorems.Thm_APFSEO_On_two_rings_read_by_sum_and_difference_the_second_rings_quarter_turn_is_a_half_step_of_the_exchange_though_no_hold_taken_twice_exchanges_the_two_phases_themselves
import Definitions.Def_APFSEO_TwoHeldRingsReadByHalfTheirSumAndHalfTheirDifference

set_option autoImplicit false

namespace RingExperiment

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open MobiusStudy TwoRingStudy Complex

theorem turn_action (o : TwoRingStudy.Raw) : turn.act o = second o := rfl

theorem cross_action (o : TwoRingStudy.Raw) : cross.act o = invert o := rfl

theorem no_kept_key (l : List (Hold 2)) : resource 2 ⟨2,after l (Word.nil 2)⟩ = ∅ := by
  change keptByFragments (Rec := APFSib.HeldRingWorld.Rec)
    APFSib.HeldRingWorld.keptFrag 2 (after l (Word.nil 2)) = ∅
  induction l with
  | nil => rfl
  | cons a l ih =>
    simpa [after,keptByFragments,APFSib.HeldRingWorld.keptFrag] using ih

theorem run (m : Made) (eps : NNReal) (l : List (Hold 2)) (x : StM m 2) (hx : x.2 = ∅) :
    ∃ y, Runs m eps l x y := by
  obtain ⟨y,hy,eq,act⟩ := holds_run m l x hx
  have d : drawn (after l (Word.nil 2)) = ∅ := after_draws _ _
  exact ⟨y,act _ y rfl,hx,hy,eq,d,no_kept_key l,by rw [bill,d]; simp⟩

/-- Every desired reading is prepared by a hold from the same seat. -/
theorem prepare (m : Made) (eps : NNReal) (p : TwoRingStudy.Raw) :
    ∃ x, Runs m eps [fromSeat p] (seatM m 2) x ∧ obs m x = p := by
  obtain ⟨x,h⟩ := run m eps [fromSeat p] (seatM m 2) rfl
  refine ⟨x,h,?_⟩
  rw [h.2.2.2.1]
  change (fromSeat p).act (obs m (seatM m 2)) = p
  rw [show obs m (seatM m 2) = fun _ => true from funext fun o => seatM_reads m 2 o]
  exact every_reading_is_reached_from_the_seat p

theorem preserves (eps : NNReal) (l : List (Hold 2)) (a b : TwoRingStudy.Raw) :
    (eps : ℝ) * APFSib.K1OnNRings.score (phases (doneTo l a)) (phases (doneTo l b)) =
    (eps : ℝ) * APFSib.K1OnNRings.score (phases a) (phases b) := by
  rw [the_score_counts_what_is_read_alike,the_score_counts_what_is_read_alike,
      holds_keep_what_is_alike]

/-- The actual return words restore the original continuation class. -/
theorem restore (m : Made) (eps : NNReal) (C : ℕ → NNReal) (x : StM m 2) (hx : x.2 = ∅)
    (l : List (Hold 2)) (back : ∀ o : TwoRingStudy.Raw, doneTo l o = o) :
    ∃ y, Runs m eps l x y ∧
      APFB01.physicalClass (CtM m eps C 2) y = APFB01.physicalClass (CtM m eps C 2) x := by
  obtain ⟨y,h⟩ := run m eps l x hx
  exact ⟨y,h,what_reads_alike_is_one_object m eps C y x h.2.2.1 hx
    (h.2.2.2.1.trans (back _))⟩

theorem return_words (m : Made) (eps : NNReal) (C : ℕ → NNReal)
    (x : StM m 2) (hx : x.2 = ∅) :
    (∃ y, Runs m eps [turn,turn,turn,turn] x y ∧
      APFB01.physicalClass (CtM m eps C 2) y = APFB01.physicalClass (CtM m eps C 2) x) ∧
    (∃ y, Runs m eps [cross,cross] x y ∧
      APFB01.physicalClass (CtM m eps C 2) y = APFB01.physicalClass (CtM m eps C 2) x) :=
  ⟨restore m eps C x hx _ second_inverse,restore m eps C x hx _ invert_inverse⟩

end RingExperiment
