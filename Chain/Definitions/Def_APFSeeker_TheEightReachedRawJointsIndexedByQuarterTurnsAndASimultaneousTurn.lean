/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_TheEightReachedRawJointsIndexedByQuarterTurnsAndASimultaneousTurn
title: The eight original sign joints in coordinates for the two individual knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: The eight original sign joints in coordinates for the two individual knocks. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheThreeReachedJointsForTestingLossAndTheSimultaneousTurn

set_option autoImplicit false

namespace Seeker.Close318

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
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231
open Seeker.Meet317 Seeker.Loss318

abbrev Index := Fin 4 × Fin 2

def firstStep : Index := (1,0)
def secondStep : Index := (3,1)
def togetherStep : Index := (0,1)
def halfStep : Index := (2,0)
def hiddenStep : Index := (2,1)

def point (g : Index) : JointM :=
  (knockFirst^[g.1.val]) (if g.2 = 0 then seedJ else bothJ)

def stableAnswers {V : Type*} (r : Index → V) : Prop :=
  ∀ x y, r x = r y → r (x + firstStep) = r (y + firstStep) ∧
    r (x + secondStep) = r (y + secondStep)

end Seeker.Close318
