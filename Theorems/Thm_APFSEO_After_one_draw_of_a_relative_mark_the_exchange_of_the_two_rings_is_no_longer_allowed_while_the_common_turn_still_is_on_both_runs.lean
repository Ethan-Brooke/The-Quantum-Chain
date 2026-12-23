/-
name: APFSEO_After_one_draw_of_a_relative_mark_the_exchange_of_the_two_rings_is_no_longer_allowed_while_the_common_turn_still_is_on_both_runs
title: After one draw of a relative mark the exchange of the two rings is no longer allowed while the common turn still is, on both runs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. guard_iff, common_free, exchange_iff: a hold is allowed when it leaves the recorded relative marks as they are.
 2. one_draw, both_routes, offer_endpoint, exchange_rel: at the end of either run.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhenAHoldOfThePairIsAllowedAfterADraw
import Theorems.Thm_APFSEO_The_two_runs_are_told_apart_as_well_when_the_whole_pair_takes_a_common_quarter_turn_after_every_step
import Definitions.Def_APFSEO_EveryStepFollowedByACommonQuarterTurnOfThePair

set_option autoImplicit false

namespace WireCheck

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment RawRotation

theorem exchange_rel (o : PairState) :
    relative (exchangeHold.act o) = mirror (relative o) := by
  have e : cross.act o = cknock (cknock (exchangeHold.act o)) := by
    funext ⟨i,b⟩
    fin_cases i <;> cases b <;> simp [RingExperiment.cross,exchangeHold,Hold.act,mono,cknock]
  rw [← cross_relative,e]
  exact (co_rotate (exchangeHold.act o) 2).symm

theorem guard_iff (m : Made) (h : Hold 2) (x : StM m 1) :
    allowed m h x ↔ ∀ p ∈ x.2,
      relative (h.act (m.outs 1 x.1)) p = relative (m.outs 1 x.1) p := by
  constructor
  · rintro ⟨y,rfl,H⟩ p hp
    rw [← m.acts]
    exact H p hp
  · intro H
    refine ⟨_,rfl,fun p hp => ?_⟩
    change relative (m.outs 1 (m.act 1 h x.1)) p = _
    rw [m.acts]
    exact H p hp

theorem common_free (m : Made) (x : StM m 1) : allowed m (commonHold 2) x := by
  rw [guard_iff,the_common_hold_is_the_common_knock]
  exact fun p _ => congrFun (co_rotate _ 1) p

theorem exchange_iff (m : Made) (x : StM m 1) :
    allowed m exchangeHold x ↔ x.2 = ∅ ∨
      relative (m.outs 1 x.1) (0,false) = relative (m.outs 1 x.1) (0,true) := by
  rw [guard_iff,exchange_rel]
  constructor
  · intro h
    by_cases e : x.2 = ∅
    · exact Or.inl e
    obtain ⟨⟨i,b⟩,hi⟩ := Finset.nonempty_iff_ne_empty.mpr e
    have f := h (i,b) hi
    right
    fin_cases i
    cases b
    · exact f.symm
    · exact f
  · rintro (h|h) ⟨i,b⟩ hp
    · simp [h] at hp
    · fin_cases i
      cases b
      · exact h.symm
      · exact h

theorem offer_endpoint (m : Made) (l : List (Hold 2)) (b : Bool) (x y : StM m 1) :
    Executes (stepM m) (offer l b) x y →
    m.outs 1 y.1 = doneTo l (m.outs 1 x.1) := by
  induction l generalizing x with
  | nil =>
    rintro ⟨z,⟨rfl,_⟩,h⟩
    have e : (x.1,insert (0,b) x.2) = y := h
    rw [← e]
    rfl
  | cons k l ih =>
    rintro ⟨z,⟨rfl,_⟩,h⟩
    rw [ih _ h]
    change doneTo l (m.outs 1 (m.act 1 k x.1)) = _
    rw [m.acts]
    rfl

theorem one_draw (m : Made) (l : List (Hold 2)) (b : Bool)
    (h : atEnd m l (0,b) = true) (d : atEnd m l (0,false) ≠ atEnd m l (0,true)) :
    blocked m l b := by
  refine ⟨exists_offer m l b _ rfl h,fun y hy => ?_⟩
  have e := (run_offer m l b _ rfl y hy).2
  refine ⟨e,common_free m y,?_⟩
  rw [exchange_iff,e,offer_endpoint m l b _ y hy]
  exact fun a => a.elim (by simp) d

theorem both_routes (m : Made) :
    blocked m (rotating (plain2 ++ [turn])) true ∧
    blocked m (rotating (crossed2 ++ [turn])) false := by
  obtain ⟨_,_,_,_,_,a,b⟩ := route m
  have rot (l : List (Hold 2)) : atEnd m (rotating l) = atEnd m l := rotating_reading _ _
  constructor
  · apply one_draw <;> rw [rot,a] <;> decide
  · apply one_draw <;> rw [rot,b] <;> decide

end WireCheck
