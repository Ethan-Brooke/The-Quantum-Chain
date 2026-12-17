/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_TwoPointwiseComparisonsBeforeTheSameWriter
title: Two opposite field corners and one fixed mark word before the original B06 write
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: Two opposite field corners and one fixed mark word before the original B06 write. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_native_hops_carry_the_alternating_sign_across_the_four_output_positions
import Theorems.Thm_APFSeeker_a_common_amplitude_or_an_unrestricted_remainder_does_not_make_the_corner_sign_observable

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

def topCorner : V3 := ⟨1,1,1⟩

def packetAt (g : ℤ × ℤ) (i : Bool) := CornerScalar.joint g (factors i i)

def startAtGain (g : ℤ × ℤ) (m : Memory) (i : Bool) : Room :=
  source m (packetAt g i)

def output (x : D) : ℤ × ℤ := (signZ x.1,signZ x.2)

def reverseD (x : D) : D := (x.2,!x.1)

def startRow (s : Room) : Room := after 0 (captured s)
def joined (s : Room) : Room := after 1 (startRow s)
def selectedRow (s : Room) : Room := changed takeWire (after 0 (after 0 (joined s)))
def secondRow (s : Room) : Room := after 0 (after 0 (selectedRow s))
def recovered (s : Room) : Room := after 0 (after 0 (secondRow s))
def endRow (s : Room) : Room := after 1 (sharedAt (recovered s))
def headRead (s : Room) : D := (view (joined s)).1

def lower : W := onset.append (nativeWord 0)
def choose : W := ((nativeWord 1).append twiceHere).append (useWire takeWire)
def upper : W := (twiceHere.append sharedWord).append (nativeWord 1)
def route : W := ((lower.append choose).append twiceHere).append upper
noncomputable def service : W := route.append closeWord

def bothRows (s : Room) : Prop :=
  Agree (0,0) site bottom (startRow s) ∧ Agree (0,0) site topCorner (endRow s)

def table (s : Room) : Joint2 :=
  pairOf (native (selectedRow s).2) (native (secondRow s).2)

def paidRun (w : W) (s t : Room) : Prop :=
  Executes step w s t ∧ charge w ⊆ keys ∧ t.1 = s.1

def full (C : NNReal) (hr : Respects C) (s : Room) (q : Joint2) : Prop :=
  (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
  sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
  sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
  paidRun lower s (startRow s) ∧ stable (startRow s) ∧
  paidRun choose (startRow s) (selectedRow s) ∧ stable (selectedRow s) ∧
  paidRun twiceHere (selectedRow s) (secondRow s) ∧ stable (secondRow s) ∧
  paidRun upper (secondRow s) (endRow s) ∧ stable (endRow s) ∧
  Executes step (reset.append (FieldLap130.lap false)) (endRow s) (launch q) ∧
  reaches C hr (launch q) ∧ InClass C gTwo s ⟨gTwo,service⟩ ∧
  history C hr s service (ready (launch q)) keys 3

end Seeker.Contact249
