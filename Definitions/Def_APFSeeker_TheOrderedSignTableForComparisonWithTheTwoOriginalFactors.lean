/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_TheOrderedSignTableForComparisonWithTheTwoOriginalFactors
title: A comparison placing the ring signs in the real slots of the two incoming coordinates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: A comparison placing the ring signs in the real slots of the two incoming coordinates. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTestFromTheWriterCutAndTheLocalizedOriginalStart

set_option autoImplicit false

namespace Seeker.Source241

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Fork240

open Seeker.RingTest (D)
open APFMark.Inside (signZ)

/-- A comparison map. It puts the second sign in the real slot of the second coordinate.
The grid reading numOfOne puts that sign in the imaginary slot of the first coordinate. -/
def row (x : D) : Num4 := ⟨signZ x.1,0,signZ x.2,0⟩

/-- The normalized first and second rows in FirstPairRecord.rawJoint. -/
def leftRow (i : Bool) : D := (false,!i)
def rightRow (i : Bool) : D := (i,false)

end Seeker.Source241
