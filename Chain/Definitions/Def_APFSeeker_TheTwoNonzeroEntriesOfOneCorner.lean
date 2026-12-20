/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_TheTwoNonzeroEntriesOfOneCorner
title: A relative sign of two complex entries with arbitrary remaining field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: A relative sign of two complex entries with arbitrary remaining field. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThePrimitiveCornerOfTheEarlierPacket

set_option autoImplicit false

namespace Seeker.Origin248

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

/-- Two complex amplitudes at one ordered pair of sites. There is
no restriction on the other two entries or on any other site. -/
def signedPair (j : Joint2) (i : Bool) : Prop :=
  (j.1.r ≠ 0 ∨ j.1.x ≠ 0) ∧
    if i then j.2.r = j.1.r ∧ j.2.x = j.1.x
    else j.2.r = -j.1.r ∧ j.2.x = -j.1.x

/-- Include the shared prewrite cut and the actual original service.
The whole price need not be three on arbitrary applications. -/
def delivered (C : NNReal) (hr : Respects C)
    (x s z : Room) (w v : Word Fr gTwo gTwo) (spent : Finset (Rec gTwo)) (n : NNReal) : Prop :=
  Executes step w x s ∧ Executes step v s z ∧
  (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
  sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
  sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ reaches C hr z ∧
  InClass C gTwo x ⟨gTwo,w.append (v.append Coupling.trial)⟩ ∧
  history C hr x (w.append (v.append Coupling.trial)) (ready z) spent n

end Seeker.Origin248
