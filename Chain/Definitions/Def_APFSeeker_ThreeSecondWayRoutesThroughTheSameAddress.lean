/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_ThreeSecondWayRoutesThroughTheSameAddress
title: One fixed first coordinate and three nine tick flights of the second way with a common initial making
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: One fixed first coordinate and three nine tick flights of the second way with a common initial making. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_direct_home_test_reads_the_reached_joint_row_and_preserves_the_full_task_at_eight_keys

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

def startKey := TiedGrid.wayRec false (0,1) Joint203.spot false
def top : V3 := ⟨0,1,1⟩
def topKey := TiedGrid.wayRec false (0,2) top true
noncomputable def sevenKeys := insert (Sum.inl startKey) otherKeys
noncomputable def eightKeys := insert (Sum.inl topKey) sevenKeys

def send : Word Fr gTwo gTwo :=
  .cons (.grid _ (.tick2 (0,0))) (.cons (.grid _ (.mk (0,1) false Joint203.spot false))
    (.cons (.grid _ (.rd (0,1) false Joint203.spot false))
    (.cons (.grid _ (.tick2 (0,1))) (.single (.grid _ (.tick2 (0,2)))))))
def started := tickSecond 0 (tickSecond 2 (madeF false Joint203.spot false (tickSecond 1 again)))
noncomputable def source := updated other startKey started
def fifth (m : Bool) : Fr atTwo atTwo :=
  if m then .grid _ (.mk (0,2) false fifthPlace false) else .grid _ (.rd (0,2) false fifthPlace false)
def sixth (m : Bool) : Fr gTwo gTwo :=
  if m then writer hub else .grid _ (.rdPair (0,0) hub false)
def between (b : Option Bool) : Word Fr gTwo gTwo :=
  short.append (.cons (fifth (b == some true)) (.cons (.grid _ (.tick2 (0,2)))
    (.cons (sixth (b == some false)) Coupling.three)))
def atFive := two started
def atSix (m : Bool) := tickSecond 0 (if m then madeF false fifthPlace false atFive else atFive)
def wave (b : Option Bool) : JField :=
  match b with
  | none => right (atSix false)
  | some true => right (atSix true)
  | some false => right (madePairF hub false (atSix false))
noncomputable def arrival (b : Option Bool) := carry source (wave b)
def whole (b : Option Bool) := ((reload.append send).append (between b)).append pairReads
def upper : Word Fr gTwo gTwo :=
  short.append (.cons (.grid _ (.mk (0,2) false top true))
    (.cons (.grid _ (.rd (0,2) false top true)) (.single (.grid _ (.tick2 (0,2))))))
def upWord (b : Option Bool) := (whole b).append upper
def downWord (b : Option Bool) := (whole b).append makeLap
def sideWave (p : V3) (s : Bool) (F : JField) := tickSecond 0 (madeF false p s (two F))
noncomputable def upperEnd := updated source topKey (sideWave top true (wave none))
noncomputable def lowerEnd (b : Option Bool) := carry source (sideWave fifthPlace false (wave b))
def near (b : Option Bool) := if b.isSome then (64 : ℤ) else 96
def lowerNum (b : Option Bool) := onlyAtJ hub fifthPlace (atom 0 (-(64 + near b)) 0 0)

end Seeker.Fixed204
