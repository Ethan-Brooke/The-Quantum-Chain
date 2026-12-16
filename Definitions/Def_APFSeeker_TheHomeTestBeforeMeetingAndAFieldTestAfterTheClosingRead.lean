/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_TheHomeTestBeforeMeetingAndAFieldTestAfterTheClosingRead
title: The two alternative tests of the receiver before merging and after a read without a make
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: The two alternative tests of the receiver before merging and after a read without a make. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoRelayFamiliesWithOneBookAndTheMakingAfterTheyMeet

set_option autoImplicit false

namespace Seeker.Shared202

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
open Seeker.Clock200 Seeker.Flanks201

def homeAsk : Word Fr gTwo gTwo := first.append (.single (writer site))
def localWord (b : Bool) := (pre b).append homeAsk
noncomputable def localEnd := carry other (madePairF site false (left (field true)))
def sideSpot : V3 := ⟨1,-1,1⟩
def sideKey := TiedGrid.wayRec false (0,0) sideSpot false
def ask : Word Fr gTwo gTwo :=
  .cons (.grid _ (.mk (0,0) false sideSpot false))
    (.single (.grid _ (.rd (0,0) false sideSpot false)))
def inspect (b : Bool) := (apart b).append ask
def sideField := TwoWaysGrid.madeF false sideSpot false (right (field true))
noncomputable def sideEnd := updated other sideKey sideField
noncomputable def extended := insert (Sum.inl sideKey) otherKeys

end Seeker.Shared202
