/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_TheReadingOfTheChosenFilterOnTheClosingLap
title: Read the stored filter on the closing lap at its original clock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: Read the stored filter on the closing lap at its original clock. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FourSingleWayMakesDuringTheSameNineTicksAndTheClosingLap

set_option autoImplicit false

namespace Seeker.Flanks201

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200

def readLap (a b : Bool) : Word Fr gTwo gTwo :=
  .cons (.grid _ (.tick2 (0,0))) (.cons (.grid _ (.tick2 (0,1)))
    (if a = b then
      .cons (.grid _ (.tick2 (0,2))) (.single (.grid _ (.rd (0,0) false (place a b) (!a))))
    else
      .cons (.grid _ (.rd (0,2) false (place a b) false)) (.single (.grid _ (.tick2 (0,2))))))

def checked (a b c d : Bool) := (prefixWord a b).append (readLap c d)

end Seeker.Flanks201
