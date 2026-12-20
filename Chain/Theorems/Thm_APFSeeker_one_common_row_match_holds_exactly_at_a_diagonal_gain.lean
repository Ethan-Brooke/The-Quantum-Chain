/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_one_common_row_match_holds_exactly_at_a_diagonal_gain
title: A literal match at one corner fixes the two parts of the common amplitude
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: A literal match at one corner fixes the two parts of the common amplitude. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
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

theorem lowerIff (g : ℤ × ℤ) (i : Bool) (x : D) :
    (inlet (packetAt g i) site bottom).1 = headings x (reverseD x) ↔
    g = output (if i then rev x else x) := by
  rcases g with ⟨a,b⟩
  rw [(rows a b i).1]
  rcases x with ⟨p,q⟩
  cases i <;> cases p <;> cases q <;>
    simp [headings,reverseD,rev,output,signZ,Num4.ext_iff] <;> omega

theorem upperIff (g : ℤ × ℤ) (i : Bool) (x : D) :
    (inlet (packetAt g i) site topCorner).1 = headings x (J x) ↔
    g = output (rev x) := by
  rcases g with ⟨a,b⟩
  rw [(rows a b i).2]
  rcases x with ⟨p,q⟩
  cases p <;> cases q <;>
    simp [headings,J,rev,output,signZ,Num4.ext_iff] <;> omega

theorem compatibility : ∀ (i b : Bool) (x : D),
    output (if i then rev x else x) = output (rev (aim x b)) ↔ b = i := by
  decide +kernel

theorem noEarlierAgreement {x : Room} {m : Memory} {i : Bool}
    (w : W) (a : Executes step w x (entrance m i)) :
    ¬ Agree (0,0) site bottom x := by
  have h := (Origin248.trace w a (fun _ => rfl) (Origin248.inletExposed i)).1.1
  intro bad
  unfold Agree at bad
  rw [bad] at h
  have signs : ∀ a b : Bool, ¬ Source241.unitPhase (signZ a) (signZ b) := by
    unfold Source241.unitPhase
    decide +kernel
  exact signs _ _ h

end Seeker.Contact249
