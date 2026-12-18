/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_two_loading_times_can_deliver_either_sign_on_one_source_without_changing_a_mark
title: One source supports opposite signs at two physical cuts with the complete original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: One source supports opposite signs at two physical cuts with the complete original service. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_two_remote_rows_supply_an_arbitrary_second_home_slice_after_three_ticks
import Theorems.Thm_APFSeeker_the_unprojected_cut_executes_the_actual_closing_word_at_the_original_price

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

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    Contact249.full C hr (cutAt m i) (packetAt (gainFor m i) i) := by
  have nz : gainFor m i ≠ (0,0) := by
    unfold gainFor
    exact Contact249.nonzero _
  exact Contact249.fullTrial C hc hr _ nz _ _

theorem sameBook (m : Memory) (i j : Bool) :
    (cutAt m i).1.1 = (cutAt m j).1.1 := by
  unfold cutAt startAtGain source
  rfl

theorem sameMarks (m : Memory) (i j : Bool) : (cutAt m i).2 = (cutAt m j).2 := by
  unfold cutAt startAtGain source
  rfl

theorem scheduled (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : Room} {p q : Joint2} (a : Contact249.full C hr x p)
    (b : Contact249.full C hr y q) (k : x.1.1 = y.1.1) (e : x.2 = y.2) :
    delivered C hr (together x y) (.nil _) (together x y) x ∧
    delivered C hr (together x y) delay (later (together x y)) y := by
  obtain ⟨u,v,g⟩ := atThree x y k e
  exact ⟨complete C hc hr (w := .nil _) (x := together x y) (s := together x y) rfl rfl
    (atOnce x y) a,complete C hc hr u v g b⟩

theorem twoTimes (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    delivered C hr (src m) (.nil _) (src m) (cutAt m true) ∧
    delivered C hr (src m) delay (later (src m)) (cutAt m false) :=
  scheduled C hc hr (original C hc hr m true) (original C hc hr m false)
    (sameBook m true false) (sameMarks m true false)

theorem lateSlice (m : Memory) : agreesHere (later (src m)) (cutAt m false) :=
  (atThree _ _ (sameBook m true false) (sameMarks m true false)).2.2

theorem earlySlice (m : Memory) : agreesHere (src m) (cutAt m true) :=
  atOnce _ (cutAt m false)

theorem twoSigns (m : Memory) :
    (src m).2 = m ∧ (later (src m)).2 = m ∧ earlierSign (src m).1.2 = true ∧
    earlierSign (later (src m)).1.2 = false ∧
    Agree (0,0) site bottom (startRow (src m)) ∧
    Agree (0,0) site bottom (startRow (later (src m))) := by
  have p := comparisonAtCut (earlySlice m)
  have q := comparisonAtCut (lateSlice m)
  exact ⟨rfl,rfl,p.2.1,q.2.1,p.1,q.1⟩

end Seeker.Arrival255
