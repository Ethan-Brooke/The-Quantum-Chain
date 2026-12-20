/-
APF Foundation Ledger — private research, Seeker 253
name: APFSeeker_TheEarlierFieldAndTheValuesOfTheTwentyIncomingCells
title: The eight incoming packets, uniform words and a preparation by one native wire
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 and Reference252.
statement: The eight incoming packets, uniform words and a preparation by one native wire. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_fixed_original_word_serves_the_two_signs_with_the_same_internal_history

set_option autoImplicit false

namespace Seeker.Origins253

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

abbrev Slot := Fin 2 ⊕ Fin 18
abbrev Bits := Slot → Bool

def bits (m : Memory) : Bits
  | .inl i => value (m.1 i)
  | .inr j => value (m.2 j)

def slotExpr : Slot → Expr
  | .inl i => .var i.val
  | .inr j => .var (2 + j.val)

def reflects {g : Ctx} (x y : St g) : Prop :=
  (∀ i, value (x.2.1 i) = value (y.2.1 i)) ∧ ∀ j, value (x.2.2 j) = value (y.2.2 j)

def bitRead (m : Memory) (e : Expr) := value (drawCell twoModulators.dims m e)

abbrev Label := D × Bool

def feed (p : Label) : JField :=
  inlet (packetAt (output (if p.2 then rev p.1 else p.1)) p.2)

def target (p : Label) : Memory := canonical97 (reverseD p.1) (aim (reverseD p.1) p.2)

def possible (x : Room) : Prop :=
  (∀ r, x.1.1 r = false) ∧ ∃ p, x.1.2 = feed p

def singleValued (P : Room → Prop) : Prop :=
  ∀ x y, P x → P y → bits x.2 = bits y.2 → x.1.2 = y.1.2

def signDetermined (P : Room → Prop) : Prop :=
  ∀ x y, P x → P y → bits x.2 = bits y.2 → earlierSign x.1.2 = earlierSign y.1.2

def lowerRun (C : NNReal) (hr : Respects C) (x : Room) (w : W) : Prop :=
  ∃ m i, leg C hr x w m i

def bothRun (C : NNReal) (hr : Respects C) (x : Room) (w : W) : Prop :=
  ∃ m i, leg C hr x w m i ∧
    saved (localRing (cutAt m i)) = earlierSign x.1.2 ∧ high (cutAt m i)

def fitsAll (C : NNReal) (hr : Respects C) (P : Room → Prop) (w : W) : Prop :=
  ∀ x, P x → bothRun C hr x w

end Seeker.Origins253
