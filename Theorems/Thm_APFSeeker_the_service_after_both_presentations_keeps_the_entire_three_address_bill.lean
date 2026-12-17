/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_the_service_after_both_presentations_keeps_the_entire_three_address_bill
title: Both physical presentations and samples precede the original writer on every nonzero amplitude
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: Both physical presentations and samples precede the original writer on every nonzero amplitude. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_other_corner_is_presented_after_the_two_samples_on_the_same_trial
import Theorems.Thm_APFSeeker_the_two_opposite_field_rows_read_the_sign_with_one_common_gain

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

theorem fullTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (g : ℤ × ℤ)
    (nz : g ≠ (0,0)) (m : Memory) (i : Bool) :
    full C hr (startAtGain g m i) (packetAt g i) := by
  obtain ⟨own,pr,word,_⟩ := named247 C hc hr m i
  let s := startAtGain g m i
  have z := path s
  have grid : (endRow s).1.2 = inlet (packetAt g i) := congrArg Prod.snd z.2.2
  have book : ∀ r, (endRow s).1.1 r = false := by
    intro r
    rw [z.2.2]
    rfl
  exact ⟨own,pr,word,(east s).1,(east s).2.1,(middle s).1,(middle s).2.1,
    (samples s).1,(samples s).2.1,(west s).1,(west s).2.1,
    closeNow C hc hr (packetAt g i) (good g i nz) route z.1 z.2.1 book grid⟩

end Seeker.Contact249
