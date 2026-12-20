/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_AHeldSignReadingAndTheTestOfMovingOneTurn
title: Read either pair of held signs and compare the two ways of making the next turn at every paid cut
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: Read either pair of held signs and compare the two ways of making the next turn at every paid cut.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Definitions.Def_APFSeeker_TheJointSignCodeAndFourCheckedOffers

set_option autoImplicit false

namespace Seeker.Keep233

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232

open APFMark.Inside (signZ)

def signAt (s : Room) (k : Fin 2) : Signs :=
  ((context89 s.2 k).2 3,(context89 s.2 k).2 7)

def spin (a : Signs) : Signs := (!a.2,a.1)

def times (a b : Signs) : GaussianInt :=
  productReading (pairM ⟨signZ a.1,signZ a.2⟩ ⟨signZ b.1,signZ b.2⟩)

def onPair {A : Type} (F : Signs → Signs → A) (s : Room) : A :=
  F (signAt s 0) (signAt s 1)

/-- Only cuts with a full paid history from this very launch are tested. -/
def share {A : Type} (C : NNReal) (hr : Respects C) (x : Room) (F : Signs → Signs → A) : Prop :=
  ∀ (w : Word Fr gTwo gTwo) (s : Room), paid C hr x w s →
    onPair F (after 0 s) = onPair F (after 1 s)

end Seeker.Keep233
