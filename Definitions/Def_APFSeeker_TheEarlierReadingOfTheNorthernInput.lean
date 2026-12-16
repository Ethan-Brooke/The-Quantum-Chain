/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_TheEarlierReadingOfTheNorthernInput
title: A second offered test of the upper part of the actual northern input before the merger
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: A second offered test of the upper part of the actual northern input before the merger. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThreeSecondWayRoutesThroughTheSameAddress

set_option autoImplicit false

namespace Seeker.Fixed204

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202

def inputKey := TiedGrid.wayRec false (0,0) north true
noncomputable def inputKeys := insert (Sum.inl inputKey) sevenKeys
def inspectN : Word Fr gTwo gTwo :=
  .cons (.grid _ (.mk (0,0) false north true)) (.single (.grid _ (.rd (0,0) false north true)))
def checkedN (b : Option Bool) := (whole b).append inspectN
noncomputable def keptN (b : Option Bool) :=
  updated source inputKey (madeF false north true (wave b))

end Seeker.Fixed204
