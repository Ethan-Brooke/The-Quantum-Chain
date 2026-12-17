/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_either_match_alone_can_hold_at_the_wrong_timing_on_a_full_serving_trial
title: Every pattern of the two comparisons occurs in complete admitted service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: Every pattern of the two comparisons occurs in complete admitted service. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_actual_held_inputs_meet_either_or_both_pointwise_comparisons
import Theorems.Thm_APFSeeker_the_first_comparison_fixes_a_unique_gain_and_the_second_decides_the_timing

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

theorem fourPatterns (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (x : D) (i lo hi : Bool) :
    ∃ (b : Bool) (g : ℤ × ℤ),
      let s := startAtGain g (canonical97 (reverseD x) (aim (reverseD x) b)) i
      g ≠ (0,0) ∧ full C hr s (packetAt g i) ∧
      (Agree (0,0) site bottom (startRow s) ↔ lo = true) ∧
      (Agree (0,0) site topCorner (endRow s) ↔ hi = true) ∧
      (fitsInput (table s) i ↔ lo = hi) := by
  let b := if lo = hi then i else !i
  let g := if lo then output (if i then rev x else x) else
    output (rev (if i then rev x else x))
  have check : ∀ (x : D) (i lo hi : Bool),
      let b := if lo = hi then i else !i
      let g := if lo then output (if i then rev x else x) else
        output (rev (if i then rev x else x))
      g ≠ (0,0) ∧ (g = output (if i then rev x else x) ↔ lo = true) ∧
      (g = output (rev (aim x b)) ↔ hi = true) ∧ (b = i ↔ lo = hi) := by
    decide +kernel
  obtain ⟨nz,r,t,f⟩ := check x i lo hi
  obtain ⟨p,u,v,w⟩ := named249 C hc hr g nz x b i
  exact ⟨b,g,nz,p,u.trans r,v.trans t,w.trans f⟩

end Seeker.Contact249
