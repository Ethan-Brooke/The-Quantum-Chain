/-
APF Foundation Ledger — private research, Seeker 251
name: APFSeeker_the_control_after_one_knock_negates_just_the_second_output_on_every_held_heading
title: A controlled local wire after one turn mirrors the two-sided reading at every held heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 and Ancestry250.
statement: A controlled local wire after one turn mirrors the two-sided reading at every held heading. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_control_wire_uses_the_two_actual_outputs_and_leaves_the_first_ring_untouched
import Theorems.Thm_APFSeeker_the_two_knocks_preserve_the_entire_first_modulator_and_reverse_the_second
import Theorems.Thm_APFSeeker_two_rounds_turn_both_outputs_and_a_single_side_crossing_fails_the_common_turn

set_option autoImplicit false

namespace Seeker.Side251

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
open Seeker.Ancestry250
open APFOccupant.RingWordsSpread (RMove)
open APFSib.K2OnTallies (sMove sRun)
open APFOccupant APFSib.FormInSteps
theorem response (s : Room) (h : stable s) :
    paidRun controlWord s (controlled s) ∧ stable (controlled s) ∧
    firstOf (controlled s).2 = firstOf s.2 ∧
    reading (controlled s) 0 = reading s 0 ∧
    reading (controlled s) 1 = mirror (reading s 1) ∧
    reading (controlled s) 1 ≠ reading (delayed s) 1 := by
  let r := after 1 s
  have hr : stable r := heldAfter 1 _ h
  obtain ⟨u,c⟩ := wireRun localChoice r
  have p : paidRun controlWord s (controlled s) := combine (hitOne 1 s) ⟨u,c,rfl⟩
  obtain ⟨l,b⟩ := chooseLocally r
  have a : firstOf (controlled s).2 = firstOf s.2 := l.trans (literal s)
  have zero : context89 (controlled s).2 0 = context89 s.2 0 := congrArg readsCell a
  have one : context89 (controlled s).2 1 =
      if equalBits r then context89 r.2 1 else context89 (delayed r).2 1 := b
  have ok : stable (controlled s) := by
    intro j
    fin_cases j
    · change APFPaper5.K1.SideAndRing.held (context89 (controlled s).2 0)
      rw [zero]
      exact h 0
    · change APFPaper5.K1.SideAndRing.held (context89 (controlled s).2 1)
      rw [one]
      split
      · exact hr 1
      · exact (independent r hr).2.1 1
  have t : reading r 1 = J (reading s 1) := actualTurn 1 _ (h 1)
  have k : reading (controlled s) 1 = mirror (reading s 1) := by
    have g : reading (controlled s) 1 =
        if equalBits r then reading r 1 else reading (delayed r) 1 := by
      cases e : equalBits r <;> simp only [e,Bool.false_eq_true,if_false,if_true] at one ⊢ <;>
        exact congrArg readD one
    rw [g,(independent r hr).2.2.2.2.1,equalBits,t]
    exact (show ∀ d : D, (if (J d).1 == (J d).2 then J d else rev (J d)) = mirror d by
      decide +kernel) _
  refine ⟨p,ok,a,congrArg readD zero,k,?_⟩
  rw [k,(independent s h).2.2.2.2.1]
  exact (show ∀ d : D, mirror d ≠ rev d by decide +kernel) _

end Seeker.Side251
