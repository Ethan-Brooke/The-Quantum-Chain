/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_two_pointwise_agreements_with_one_orientation_force_the_correct_sampling_time
title: The two actual row equalities fix precisely the required relative sign on the sampled product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: The two actual row equalities fix precisely the required relative sign on the sampled product. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_common_row_match_holds_exactly_at_a_diagonal_gain
import Theorems.Thm_APFSeeker_the_other_corner_is_presented_after_the_two_samples_on_the_same_trial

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

theorem contacts (g : ℤ × ℤ) (m : Memory) (i : Bool) :
    let s := startAtGain g m i
    (Agree (0,0) site bottom (startRow s) ↔
      g = output (if i then rev (headRead s) else headRead s)) ∧
    (Agree (0,0) site topCorner (endRow s) ↔
      g = output (rev (aim (headRead s) (tag s)))) := by
  intro s
  obtain ⟨p,_,_,_,_,_,_,h⟩ := east s
  have lo : (startRow s).1.2 = inlet (packetAt g i) := congrArg Prod.snd p.2.2
  have hi : (endRow s).1.2 = inlet (packetAt g i) := congrArg Prod.snd (path s).2.2
  constructor
  · change ((startRow s).1.2 site bottom).1 = native (startRow s).2 ↔ _
    rw [lo,h]
    exact lowerIff g i _
  · change ((endRow s).1.2 site topCorner).1 = native (endRow s).2 ↔ _
    rw [hi,(west s).2.2]
    exact upperIff g i _

theorem timing (s : Room) (i : Bool) : fitsInput (table s) i ↔ tag s = i := by
  rw [(samples s).2.2,switchRule]

theorem matchRule (g : ℤ × ℤ) (m : Memory) (i : Bool) :
    let s := startAtGain g m i
    (bothRows s ↔ Agree (0,0) site bottom (startRow s) ∧ fitsInput (table s) i) ∧
    (bothRows s ↔ Agree (0,0) site topCorner (endRow s) ∧ fitsInput (table s) i) := by
  intro s
  obtain ⟨a,b⟩ := contacts g m i
  have k := compatibility i (tag s) (headRead s)
  unfold bothRows
  rw [a,b,timing,← k]
  constructor
  · exact ⟨fun ⟨p,q⟩ => ⟨p,p.symm.trans q⟩,fun ⟨p,q⟩ => ⟨p,p.trans q⟩⟩
  · exact ⟨fun ⟨p,q⟩ => ⟨q,p.symm.trans q⟩,fun ⟨p,q⟩ => ⟨p.trans q.symm,p⟩⟩

end Seeker.Contact249
