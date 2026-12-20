/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_TwoArrivalTimesInOneUnprojectedSource
title: Two cuts of one source before the first pair record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: Two cuts of one source before the first pair record. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_nonempty_source_admitted_by_these_observations_can_force_the_sign
import Theorems.Thm_APFSeeker_the_two_clock_copies_execute_for_every_held_pair_at_the_original_price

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

def agreesHere (s t : Room) : Prop :=
  s.1.1 = t.1.1 ∧ s.1.2 site = t.1.2 site ∧ s.2 = t.2

def rightSource : V3 := ⟨1,-1,-1⟩

def loadField (a b : V3 → Joint2) : JField := fun p q =>
  if p = site then a q else
  if p = bottom then ((b q).1,zeroJ.2) else
  if p = rightSource then ((b q).2,zeroJ.2) else zeroJ

def together (x y : Room) : Room :=
  ((x.1.1,loadField (x.1.2 site) (y.1.2 site)),x.2)

def delay : W := FieldLap130.lap true

def later (s : Room) : Room := afterLap true s

def src (m : Memory) : Room := together (cutAt m true) (cutAt m false)

noncomputable def focusWord : W := reset.append (FieldLap130.lap false)

def delivered (C : NNReal) (hr : Respects C) (x : Room) (w : W) (s t : Room) : Prop :=
  Executes step w x s ∧ charge w = ∅ ∧ agreesHere s t ∧
  (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
  sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
  sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
  paidRun lower s (startRow s) ∧ stable (startRow s) ∧
  paidRun choose (startRow s) (selectedRow s) ∧ stable (selectedRow s) ∧
  paidRun twiceHere (selectedRow s) (secondRow s) ∧ stable (secondRow s) ∧
  paidRun upper (secondRow s) (endRow s) ∧ stable (endRow s) ∧
  ∃ a b : Room, Executes step focusWord (endRow s) a ∧
    Executes step focusWord (endRow t) b ∧ agreesHere a b ∧
    reaches C hr a ∧ written a = written b ∧ ready a = ready b ∧
    InClass C gTwo x ⟨gTwo,w.append service⟩ ∧
    history C hr x (w.append service) (ready b) keys 3

end Seeker.Arrival255
