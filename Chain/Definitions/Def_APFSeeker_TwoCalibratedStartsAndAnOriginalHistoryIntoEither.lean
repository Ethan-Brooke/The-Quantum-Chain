/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_TwoCalibratedStartsAndAnOriginalHistoryIntoEither
title: The two calibrated inputs of pass 249 and the whole service from an earlier room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: The two calibrated inputs of pass 249 and the whole service from an earlier room. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_either_match_alone_can_hold_at_the_wrong_timing_on_a_full_serving_trial
import Theorems.Thm_APFSeeker_a_blank_contact_history_carries_the_old_task_and_bill_from_each_earlier_cut
import Theorems.Thm_APFSeeker_no_native_word_detects_the_second_match_even_when_the_first_is_literally_identical

set_option autoImplicit false

namespace Seeker.Ancestry250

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
/-- Fix the common amplitude by the lower row alone. -/
def gainFor (m : Memory) (i : Bool) : ℤ × ℤ :=
  let x := headRead (entrance m i)
  output (if i then rev x else x)

def cutAt (m : Memory) (i : Bool) : Room := startAtGain (gainFor m i) m i

def high (s : Room) : Prop := Agree (0,0) site topCorner (endRow s)

def leg (C : NNReal) (hr : Respects C) (x : Room) (w : W) (m : Memory) (i : Bool) : Prop :=
  let s := cutAt m i
  let p := packetAt (gainFor m i) i
  Executes step w x s ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧
  Agree (0,0) site bottom (startRow s) ∧ full C hr s p ∧
  InClass C gTwo x ⟨gTwo,w.append service⟩ ∧
  history C hr x (w.append service) (ready (launch p)) keys 3

def reachable (C : NNReal) (hr : Respects C) (x : Room) (m : Memory) (i : Bool) : Prop :=
  ∃ w, leg C hr x w m i

def inOrbit (x : Room) (m : Memory) (i : Bool) : Prop :=
  (∀ r, x.1.1 r = false) ∧
  ∃ n : ℕ, (turnField^[n]) x.1.2 = inlet (packetAt (gainFor m i) i)

/-- Reproduce a specified raw memory by the same literal construction as Raw243.reset. -/
def draw (m : Memory) : Wire twoModulators.dims :=
  (fun i => embed (m.1 i),fun j => embed (m.2 j))

def prepare (n : ℕ) (m : Memory) : W := (turns n).append (useWire (draw m))

def otherTwice : W := (nativeWord 1).append (nativeWord 1)
def delayed (z : Room) : Room := after 1 (after 1 z)
def copiedStart (s : Room) : Room := captured s
def choosePair (b : Bool) : W := if b then onset else onset.append otherTwice
def pairRoom (s : Room) (b : Bool) : Room := if b then copiedStart s else delayed (copiedStart s)

end Seeker.Ancestry250
