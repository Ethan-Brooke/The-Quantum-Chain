/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_the_early_and_late_trials_share_the_lower_comparison_and_disagree_at_the_upper_one
title: One starting room permits both upper answers after identical lower readings and full service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: One starting room permits both upper answers after identical lower readings and full service. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_two_loading_times_can_deliver_either_sign_on_one_source_without_changing_a_mark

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

theorem orderOfMatch (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {s : Room} {m : Memory} {i : Bool} (p : agreesHere s (cutAt m i)) :
    high s ↔ tag (entrance m true) = i := by
  have q : reachable C hr (cutAt m i) m i :=
    ⟨.nil gTwo,priced C hc hr (w := .nil gTwo) (x := cutAt m i) rfl⟩
  obtain ⟨e,k⟩ := residue q
  rw [e] at k
  exact (comparisonAtCut p).2.2.trans k

theorem matchTimes (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    (high (src m) ↔ tag (entrance m true) = true) ∧
    (high (later (src m)) ↔ tag (entrance m true) = false) ∧
    (high (src m) ↔ ¬ high (later (src m))) := by
  have a := orderOfMatch C hc hr (earlySlice m)
  have b := orderOfMatch C hc hr (lateSlice m)
  exact ⟨a,b,a.trans ((show ∀ i : Bool, i = true ↔ ¬ i = false by decide) _
    |>.trans (not_congr b.symm))⟩

theorem fixedSamples {s t : Room} (e : s.2 = t.2) :
    (startRow s).2 = (startRow t).2 ∧ Contact249.table s = Contact249.table t ∧
    (endRow s).2 = (endRow t).2 := by
  have a := (First224.separate lower (east s).1.1 (east t).1.1).1 e
  have b := (First224.separate _ (middle s).1.1 (middle t).1.1).1 a
  have c := (First224.separate _ (samples s).1.1 (samples t).1.1).1 b
  exact ⟨a,by unfold Contact249.table; rw [b,c],
    (First224.separate _ (west s).1.1 (west t).1.1).1 c⟩

theorem lowerIdentity {s t : Room} (p : Agree (0,0) site bottom (startRow s))
    (q : Agree (0,0) site bottom (startRow t)) (e : s.2 = t.2) :
    ((startRow s).1.2 site bottom).1 = ((startRow t).1.2 site bottom).1 := by
  unfold Agree at p q
  rw [p,q,(fixedSamples e).1]

end Seeker.Arrival255
