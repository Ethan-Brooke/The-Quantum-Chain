/-
APF Foundation Ledger — private research, Seeker 219
name: APFSeeker_TheCommonArrivalAndTheTwoSerialReceiverTests
title: The shared arrival after ten ticks and a choice of row and outlet for the receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 218 and Sib 529.
statement: The shared arrival after ten ticks and a choice of row and outlet for the receiver. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoSensesInOneNativeTenTickFlight

set_option autoImplicit false

namespace Seeker.Join219
open Seeker.Link217
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

open APFOne.TurnWriter (pairKey)

open Seeker.Relay211 (firstFour nextTwo rowsOf)
open APFOne.SibsCarryingByComplexMultiples (add4)
open APFOne.AWaysCarrying (tick_add)
open APFPaper6.MarkGrid (onlyAt)

def atY : Ctx := ((0,1),gTwo.2)
def atZ : Ctx := ((0,2),gTwo.2)
def start (f : Bool) := put table (launch f)
def stem := (trial.append motion).append firstFour
def free := stem.append nextTwo
def ten : StQ atY := put table (Dispatch.shiftGrid served (both origin))
def finish := cutQ table (cutQ table served)

def selectRowAt (a : Bool) : Fr atY atY := .grid _ (.mk (0,1) true site a)
def readRow (a : Bool) : Fr atY atY := .grid _ (.rd (0,1) true site a)
def onZ : Fr atY atZ := .grid _ (.tick2 (0,1))
def onX : Fr atZ gTwo := .grid _ (.tick2 (0,2))
def port (b : Bool) := if b then plus else minus
def place (b : Bool) := ahead 2 (port b)
def detect (b : Bool) : Fr atZ atZ := .grid _ (.mk (0,2) false (place b) true)
def reread (b : Bool) : Fr atZ atZ := .grid _ (.rd (0,2) false (place b) true)
def branch (a b : Bool) : Word Fr atY gTwo :=
  .cons (selectRowAt a) (.cons (readRow a) (.cons onZ
    (.cons (detect b) (.cons (reread b) (.cons onX (.nil _))))))
def observed (a b : Bool) := stem.append (branch a b)
def rowTag (a : Bool) := TiedGrid.wayRec true (0,1) site a
def faceTag (b : Bool) := TiedGrid.wayRec false (0,2) (place b) true
def rowKey (a : Bool) : Rec gTwo := .inl (rowTag a)
def faceKey (b : Bool) : Rec gTwo := .inl (faceTag b)
def afterRow (a : Bool) := actQO (selectRowAt a) ten
def probing (a : Bool) := actQO onZ (afterRow a)
def posted (a b : Bool) := actQO (detect b) (probing a)
def received (a b : Bool) := actQO onX (posted a b)
def receiver (a b : Bool) : Room := ((received a b).1.1,(received a b).2)

end

end Seeker.Join219
