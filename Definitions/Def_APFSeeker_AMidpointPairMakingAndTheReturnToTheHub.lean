/-
APF Foundation Ledger — private research, Seeker 205
name: APFSeeker_AMidpointPairMakingAndTheReturnToTheHub
title: One common receiver word for all three second way arrivals with an opposed pair making at the meeting place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 204, Paper 6 two-way rule, the original aligned service and Sib's relay split.
statement: One common receiver word for all three second way arrivals with an opposed pair making at the meeting place. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_three_distinct_admission_profiles_before_the_lower_making_become_one_after_it

set_option autoImplicit false

namespace Seeker.Joint205

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204

def jointClock : Ctx := ((1,1),APFMark.Inside.twoModulators)
def midKey := TiedGrid.pairRec (1,1) middle false
def outKey := TiedGrid.pairRec (0,0) hub true
noncomputable def throughKeys := insert (Sum.inl midKey) sevenKeys
noncomputable def detectedKeys := insert (Sum.inl outKey) throughKeys

def lineIn : Word Fr gTwo jointClock :=
  .cons (.grid _ (.tick2 (0,0))) (.cons (.grid _ (.tick1 (0,1)))
    (.cons (.grid _ (.tick1 (1,1))) (.cons (.grid _ (.tick1 (2,1)))
    (.single (.grid _ (.tick1 (0,1)))))))
def lineOut : Word Fr jointClock gTwo :=
  .cons (.grid _ (.tick1 (1,1))) (.cons (.grid _ (.tick1 (2,1)))
    (.cons (.grid _ (.tick2 (0,1))) (.single (.grid _ (.tick2 (0,2))))))
def jointWrite : Word Fr jointClock jointClock :=
  .cons (.grid _ (.mkPair (1,1) middle false)) (.single (.grid _ (.rdPair (1,1) middle false)))
def combine := lineIn.append (jointWrite.append lineOut)
def detect : Word Fr gTwo gTwo :=
  .cons (.grid _ (.mkPair (0,0) hub true)) (.single (.grid _ (.rdPair (0,0) hub true)))
def collect (b : Option Bool) := (whole b).append combine
def checkResult (b : Option Bool) := (collect b).append detect

def bring (F : JField) := tickFirst 1 (left (tickSecond 1 F))
def sendBack (F : JField) := tickSecond 0 (tickSecond 2 (tickFirst 0 (tickFirst 2 F)))
def stripe (v : ℤ) := atom 0 (-v) 0 64
def kept (v : ℤ) := onlyAtJ middle middle (stripe v)
def returned (v : ℤ) := sendBack (kept v)
def jointRow (v : ℤ) : Joint2 := (⟨0,-64,v,0⟩,Joint203.blank)
def answerAt (v : ℤ) : Joint2 := (⟨v-64,0,0,0⟩,Joint203.blank)

noncomputable def crossing (b : Option Bool) : St jointClock :=
  ((source.1.1,bring (wave b)),source.2)
noncomputable def pocket (v : ℤ) : St jointClock :=
  ((Function.update source.1.1 midKey true,kept v),source.2)
noncomputable def finishAt (v : ℤ) := updated source midKey (returned v)
noncomputable def registered := updated (finishAt 96) outKey (onlyAtJ hub hub (answerAt 96))

end Seeker.Joint205
