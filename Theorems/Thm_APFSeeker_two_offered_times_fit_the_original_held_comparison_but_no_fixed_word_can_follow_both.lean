/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_two_offered_times_fit_the_original_held_comparison_but_no_fixed_word_can_follow_both
title: Each held comparison has an admitted matching time while no single fixed word loads the corresponding sign in both cases
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: Each held comparison has an admitted matching time while no single fixed word loads the corresponding sign in both cases. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_heading_supplies_a_common_source_template_and_the_second_ring_only_labels_the_matching_time

set_option autoImplicit false

namespace Seeker.Arrival255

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
open Seeker.Side251 (reading rawPair nativeRound)
open APFMark.Inside (modulator knockIn cellIn ringWireIn feedBack)
open APFMark.Wired (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part)
open Seeker.Reference252 (saved localRing contactReadings named252)
open APFMark.Inside (knockFirstWire knockSecondWire)
open Seeker.Origins253
open APFOne.FieldContinuation (answer terminal)
open APFSib.Counting
open APFPaper6.TwoWaysGrid (zeroJ tickFirst tickSecond swapJ)
open Seeker.FieldLap130 (afterLap)
open Seeker.Source241 (written)
open Seeker.Raw243 (resetRun)
open Seeker.Match128 (six)
open Seeker.Run128 (sixRun)
open APFOne.TurnWriter (writer)

theorem offered (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    ∃ (w : W) (s : Room), (w = .nil gTwo ∨ w = delay) ∧
      earlierSign s.1.2 = tag (entrance m true) ∧
      Agree (0,0) site bottom (startRow s) ∧ high s ∧
      delivered C hr (src m) w s (cutAt m (tag (entrance m true))) := by
  obtain ⟨e,f⟩ := twoTimes C hc hr m
  obtain ⟨a,b,_⟩ := matchTimes C hc hr m
  obtain ⟨_,_,p,q,r,t⟩ := twoSigns m
  cases h : tag (entrance m true) with
  | true => exact ⟨.nil _,src m,Or.inl rfl,p,r,a.mpr h,e⟩
  | false => exact ⟨delay,later (src m),Or.inr rfl,q,t,b.mpr h,f⟩

theorem noFixedLoader (d : D) :
    ¬ ∃ w : W, ∀ e : D, ∃ s : Room,
      Executes step w (src (canonical97 d e)) s ∧
      earlierSign s.1.2 = tag (entrance (canonical97 d e) true) := by
  rintro ⟨w,t⟩
  obtain ⟨s,a,h⟩ := t d
  obtain ⟨z,b,k⟩ := t (rev d)
  have eq := (First224.separate w a b).2 (oneHeading d d (rev d))
  have r := h.symm.trans ((congrArg earlierSign eq).trans k)
  have tagAt (e : D) : tag (entrance (canonical97 d e) true) = (d.1 == e.1) :=
    Timing247.canonicalTag _ _ _
  rw [tagAt d,tagAt (rev d)] at r
  exact (show ∀ v : D, (v.1 == v.1) ≠ (v.1 == (rev v).1) by decide) d r

end Seeker.Arrival255
