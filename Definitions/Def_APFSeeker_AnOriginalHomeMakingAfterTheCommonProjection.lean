/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_AnOriginalHomeMakingAfterTheCommonProjection
title: An upper-side making and reread at the original home after the common projection
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: An upper-side making and reread at the original home after the common projection. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoJointReadingsAfterTheIndividualArrivalsAreLost

set_option autoImplicit false

namespace Seeker.Joint203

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

def sent (q : Num4) := MarkWorld.partOn false (MarkWorld.relay q)
def projected (F : JField) := madeF false fifthPlace false (tickSecond 2 F)
def terminalField (F : JField) := tickSecond 0 (projected F)
def homeKey := TiedGrid.wayRec true (0,0) site true
def direct : Word Fr gTwo gTwo :=
  .cons (.grid _ (.mk (0,0) true site true))
    (.single (.grid _ (.rd (0,0) true site true)))
def queried (e b : Bool) := (route e b).append direct
noncomputable def registered :=
  updated book homeKey (madeF true site true (finish true).1.2)
noncomputable def eightKeys := insert (Sum.inl homeKey) spent

end Seeker.Joint203
