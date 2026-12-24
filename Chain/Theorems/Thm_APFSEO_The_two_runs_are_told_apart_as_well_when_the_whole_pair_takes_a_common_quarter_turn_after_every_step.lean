/-
name: APFSEO_The_two_runs_are_told_apart_as_well_when_the_whole_pair_takes_a_common_quarter_turn_after_every_step
title: The two runs are told apart as well when the whole pair takes a common quarter turn after every step
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "A reference carried by the raw form" (Closet apf-seo/mobius-raw-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. rotating_reading, rotating_offers: with the common turn put after each step.
 2. phases_at_four, both_balanced, two_ring_experiment: the stages and the two offers.
 3. reads_pair, wire_list, two_memory: the holds as wires on two modulators.
note: An APF SEO side study. It asks for no change of count. The weights are squared sizes, and no chance is read from them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_EveryStepFollowedByACommonQuarterTurnOfThePair
import Theorems.Thm_APFSEO_On_two_raw_rings_with_no_third_for_reference_one_draw_at_one_unit_tells_the_run_with_the_crossing_from_the_run_without_and_a_common_turn_never_shows_in_what_is_allowed
import Definitions.Def_APFSEO_OneDrawOfANamedRelativeMarkAndTheStagesOfTwoRuns

set_option autoImplicit false

namespace RawRotation

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment MobiusStudy TwoRingStudy Complex

theorem rotating_reading (l : List (Hold 2)) (o : PairState) :
    relative (doneTo (rotating l) o) = relative (doneTo l o) := by
  induction l generalizing o with
  | nil => rfl
  | cons h l ih =>
    change relative (doneTo (rotating l) ((commonHold 2).act (h.act o))) =
      relative (doneTo l (h.act o))
    rw [ih,the_common_hold_is_the_common_knock]
    exact after_any_word l (h.act o) 1

theorem rotating_offers (m : Made) (eps : NNReal) (x : StM m 1) (hx : x.2 = ∅)
    (l : List (Hold 2)) (b : Bool) :
    admits m eps x (rotating l) b ↔ admits m eps x l b := by
  rw [admits_iff m eps x hx,admits_iff m eps x hx,rotating_reading]

theorem phases_at_four :
    representative agree = ket0 ∧ representative opposed = ket1 ∧
    representative plusQ = ((1+I)/2,(1-I)/2) ∧
    representative minusQ = ((1-I)/2,(1+I)/2) := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply Prod.ext <;>
    simp [representative,decode,ket0,ket1,phases,plusQ,minusQ,agree,opposed,cknock,ph,sub_eq_add_neg]

theorem both_balanced : Balanced (representative plusQ) ∧ Balanced (representative minusQ) := by
  obtain ⟨_,_,a,b⟩ := phases_at_four
  rw [a,b]
  norm_num [Balanced,Complex.normSq_apply]

/-- Same launch and alignment in both branches. The observer can ask the
    same singleton question of either. Each allowed offer records one mark.
    The two branches permit opposite marks at the aligned end. -/
theorem two_ring_experiment (m : Made) (eps : NNReal) :
    representative (atEnd m (rotating stage0)) = ket0 ∧
    Balanced (representative (atEnd m (rotating stage1))) ∧
    Balanced (representative (atEnd m (rotating crossed1))) ∧
    representative (atEnd m (rotating plain2)) = ket1 ∧
    representative (atEnd m (rotating crossed2)) = ket0 ∧
    (∀ b, admits m eps (seatM m 1) (rotating (plain2 ++ [turn])) b ↔ b = true) ∧
    (∀ b, admits m eps (seatM m 1) (rotating (crossed2 ++ [turn])) b ↔ b = false) := by
  have rot (l : List (Hold 2)) : atEnd m (rotating l) = atEnd m l := rotating_reading _ _
  obtain ⟨a,b,c,d,e,_,_⟩ := route m
  rw [rot,rot,rot,rot,rot,a,b,c,d,e]
  exact ⟨phases_at_four.1,both_balanced.1,both_balanced.2,phases_at_four.2.1,
    phases_at_four.1,fun j => (rotating_offers m eps _ rfl _ j).trans ((separate m eps).1 j),
    fun j => (rotating_offers m eps _ rfl _ j).trans ((separate m eps).2 j)⟩

open APFMark.Inside APFMark.Wired

theorem reads_pair (l : List (Hold 2)) (x : ofMarks.X 1) :
    ofMarks.outs 1 (pairRun l x) = doneTo l (ofMarks.outs 1 x) := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih =>
    change ofMarks.outs 1 (pairRun l (ofMarks.act 1 h x)) = _
    rw [ih,ofMarks.acts]
    rfl

theorem wire_list (l : List (Hold 2)) : IsRunByWires (pairRun l) := by
  induction l with
  | nil => exact doing_nothing_is_run_by_wires
  | cons h l ih =>
    exact run_by_wires_one_after_the_other (ofMarks.act 1 h) (pairRun l) (every_hold_is_run_by_the_original_wires h) ih

/-- The actual two-modulator memory suffices to represent the hold action,
    including the common turn after each step. Admission of the original
    wires is a separate question from the rebuilt world's stepM. -/
theorem two_memory (l : List (Hold 2)) :
    let x := (seatM ofMarks 1).1
    ∃ L : List (Wire twoModulators.dims),
      DrawnAs (pack x) x ∧ DrawnAs (runAll L (pack x)) (pairRun (rotating l) x) ∧
      relative (ofMarks.outs 1 (pairRun (rotating l) x)) = atEnd ofMarks l := by
  intro x
  obtain ⟨L,h⟩ := wire_list (rotating l)
  refine ⟨L,all_pairs _,h _ _ (all_pairs _),?_⟩
  rw [reads_pair,rotating_reading]
  rfl

end RawRotation
