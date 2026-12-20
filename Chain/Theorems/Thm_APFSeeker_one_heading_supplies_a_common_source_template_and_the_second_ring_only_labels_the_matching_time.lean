/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_one_heading_supplies_a_common_source_template_and_the_second_ring_only_labels_the_matching_time
title: One initial heading specifies the entire field and the held comparison labels the matching offer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: One initial heading specifies the entire field and the held comparison labels the matching offer. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_remaining_inverse_axes_preserve_the_fixed_spatial_sign_pattern
import Theorems.Thm_APFSeeker_three_ticks_are_sharp_and_the_whole_late_field_is_never_the_isolated_target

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

open APFOne.CornerScalar (num)

theorem oneRow (m : Memory) :
    let h := output (headRead (entrance m true))
    let z : Num4 := ⟨h.1,h.2,-h.1,-h.2⟩
    let r := fun q => (inlet (z,z) site q).1
    (src m).1.2 = loadField (fun q => (r q,r q))
      (fun q => (num (-q.x,0) (r q),num (q.x,0) (r q))) := by
  intro h z r
  have row (q : V3) : ((cutAt m true).1.2 site q).1 = r q := by
    change (inlet (packetAt (gainFor m true) true) site q).1 = _
    rw [(coefficients m).1]
  have a : (cutAt m true).1.2 site = fun q => (r q,r q) := by
    funext q
    exact Prod.ext (row q) ((pattern m q).1.trans (row q))
  have b : (cutAt m false).1.2 site = fun q => (num (-q.x,0) (r q),num (q.x,0) (r q)) := by
    funext q
    exact Prod.ext ((pattern m q).2.1.trans (congrArg (num (-q.x,0)) (row q)))
      ((pattern m q).2.2.trans (congrArg (num (q.x,0)) (row q)))
  exact congrArg₂ loadField a b

theorem oneHeading (d e f : D) :
    (src (canonical97 d e)).1.2 = (src (canonical97 d f)).1.2 := by
  have k (r : D) : headRead (entrance (canonical97 d r) true) = J d :=
    Contact249.shown _ _ _
  rw [oneRow,oneRow,k e,k f]

theorem timeForHeld (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (d e : D) :
    let x := src (canonical97 d e)
    (high x ↔ d.1 = e.1) ∧ (high (later x) ↔ d.1 ≠ e.1) := by
  intro x
  have k : tag (entrance (canonical97 d e) true) = (d.1 == e.1) :=
    Timing247.canonicalTag _ _ _
  obtain ⟨a,b,_⟩ := matchTimes C hc hr (canonical97 d e)
  rw [k] at a b
  exact ⟨a.trans (by simp), b.trans (by simp)⟩

end Seeker.Arrival255
