/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_the_actual_held_inputs_meet_either_or_both_pointwise_comparisons
title: On the original held inputs each agreement can be tested independently
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: On the original held inputs each agreement can be tested independently. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_two_pointwise_agreements_with_one_orientation_force_the_correct_sampling_time
import Theorems.Thm_APFSeeker_the_service_after_both_presentations_keeps_the_entire_three_address_bill

set_option autoImplicit false

namespace Seeker.Contact249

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

open Seeker.RingTest (state stateFacts)

theorem shown (p : Joint2) (x y : D) :
    headRead (source (canonical97 x y) p) = J x := by
  let s := source (canonical97 x y) p
  have a : Return.L s = state x := (Held094.decode94 (state x) (state y)).1
  obtain ⟨_,_,_,l,_⟩ := Return.pairRun Return.order s
  have k : Return.L (Return.settled s) = state x :=
    l.trans ((congrArg (GateOrder.run Return.order) a).trans (onHeld _ _ (stateFacts x).1))
  refine (headCurrent s).trans (congrArg J ?_)
  change readD (Return.L (Return.settled s)) = x
  rw [k]
  exact (stateFacts x).2.1

theorem chosen (p : Joint2) (x : D) (b : Bool) :
    let s := source (canonical97 (reverseD x) (aim (reverseD x) b)) p
    headRead s = x ∧ tag s = b := by
  intro s
  constructor
  · refine (shown p _ _).trans ?_
    exact (show ∀ d : D, J (reverseD d) = d by decide) x
  · refine (canonicalTag p _ _).trans ?_
    exact (show ∀ (d : D) (e : Bool), (d.1 == (aim d e).1) = e by decide) _ b

theorem named249 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (g : ℤ × ℤ) (nz : g ≠ (0,0)) (x : D) (b i : Bool) :
    let s := startAtGain g (canonical97 (reverseD x) (aim (reverseD x) b)) i
    full C hr s (packetAt g i) ∧
    (Agree (0,0) site bottom (startRow s) ↔ g = output (if i then rev x else x)) ∧
    (Agree (0,0) site topCorner (endRow s) ↔ g = output (rev (aim x b))) ∧
    (fitsInput (table s) i ↔ b = i) := by
  intro s
  obtain ⟨a,d⟩ := contacts g (canonical97 (reverseD x) (aim (reverseD x) b)) i
  have k := timing s i
  obtain ⟨r,t⟩ : headRead s = x ∧ tag s = b := chosen (packetAt g i) x b
  refine ⟨fullTrial C hc hr g nz _ i,?_⟩
  change (Agree (0,0) site bottom (startRow s) ↔
    g = output (if i then rev (headRead s) else headRead s)) at a
  change (Agree (0,0) site topCorner (endRow s) ↔
    g = output (rev (aim (headRead s) (tag s)))) at d
  rw [r] at a
  rw [r,t] at d
  rw [t] at k
  exact ⟨a,d,k⟩

end Seeker.Contact249
