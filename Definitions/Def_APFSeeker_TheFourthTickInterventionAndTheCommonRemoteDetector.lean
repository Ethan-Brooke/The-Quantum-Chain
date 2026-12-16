/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_TheFourthTickInterventionAndTheCommonRemoteDetector
title: Two fourth tick interventions and one common test of the remote lower part of the first row
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: Two fourth tick interventions and one common test of the remote lower part of the first row. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_fixed_home_side_test_distinguishes_the_actual_returns_on_the_whole_bill

set_option autoImplicit false
namespace Seeker.Relay211
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

def selectEast (s : Bool) : Fr ((0,1),gTwo.2) ((0,1),gTwo.2) := .grid _ (.mk (0,1) false east s)
def eastKey (s : Bool) : Rec gTwo := .inl (TiedGrid.wayRec false (0,1) east s)
def atEast (s : Bool) := act (selectEast s) (middle served)
def afterEast (s : Bool) : Room := (((atEast s).1.1,onward (atEast s).1.2),(atEast s).2)
def changeFlight (s : Bool) := (firstFour.append (Word.single (selectEast s))).append nextTwo
def changed (s : Bool) := Coupling.trial.append (changeFlight s)

def rowKey : Rec gTwo := .inl (TiedGrid.wayRec true (0,0) site true)
def chooseRow : Fr gTwo gTwo := .grid _ (.mk (0,0) true site true)
def readRow : Fr gTwo gTwo := .grid _ (.rd (0,0) true site true)
def probeWord := (keepSide false).append ((Word.single chooseRow).append (Word.single readRow))
def found (x : Room) := act chooseRow (act (stopSide false) x)
def tested (s : Bool) := (changed s).append probeWord
end

end Seeker.Relay211
