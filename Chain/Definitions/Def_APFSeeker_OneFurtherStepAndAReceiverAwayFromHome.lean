/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_OneFurtherStepAndAReceiverAwayFromHome
title: The next typed tick followed by a fresh way record, its reread and two ticks back to the original clock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: The next typed tick followed by a fresh way record, its reread and two ticks back to the original clock. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_EightFixedLinksAndTheTwoOriginalLaunches

set_option autoImplicit false

namespace Seeker.Next218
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

def watch : V3 := ⟨0,-1,2⟩
def incoming : V3 := ⟨0,-2,2⟩
def atOne : Ctx := ((0,1),gTwo.2)
def atTwoClock : Ctx := ((0,2),gTwo.2)
def depart : Fr gTwo atOne := .grid _ (.tick2 (0,0))
def mark : Fr atOne atOne := .grid _ (.mk (0,1) false watch true)
def listen : Fr atOne atOne := .grid _ (.rd (0,1) false watch true)
def onZ : Fr atOne atTwoClock := .grid _ (.tick2 (0,1))
def onX : Fr atTwoClock gTwo := .grid _ (.tick2 (0,2))
def witness : Word Fr gTwo gTwo :=
  .cons depart (.cons mark (.cons listen (.cons onZ (.cons onX (.nil _)))))
def watched := totalWord.append witness
def tag := TiedGrid.wayRec false (0,1) watch true
def fourthKey : Rec gTwo := .inl tag
def entering := actQO depart (arrival false)
def posted := actQO mark entering
def lastRoom := actQO onX (actQO onZ posted)
def lastBase : Room := (lastRoom.1.1,lastRoom.2)

end

end Seeker.Next218
