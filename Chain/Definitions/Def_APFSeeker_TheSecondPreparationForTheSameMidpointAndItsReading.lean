/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_TheSecondPreparationForTheSameMidpointAndItsReading
title: A fifth setting with both relay members drawn and the same midpoint as the fourth setting
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: A fifth setting with both relay members drawn and the same midpoint as the fourth setting. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheReadingOfTheChosenFilterOnTheClosingLap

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

def fifthPlace : V3 := ⟨0,1,-1⟩
def fifthKey := TiedGrid.wayRec false (0,2) fifthPlace false
def firstFive := Coupling.three.append short
def fifthWay : Word Fr gTwo gTwo :=
  firstFive.append (.cons (.grid _ (.mk (0,2) false fifthPlace false))
    (.cons (.grid _ (.tick2 (0,2))) Coupling.three))
def extraField := right (tickSecond 0
    (TwoWaysGrid.madeF false fifthPlace false (move 5 prepared)))
noncomputable def other := updated s3 fifthKey extraField
noncomputable def sameMid : St afterOne :=
  ((other.1.1,tickSecond 1 extraField),s3.2)
noncomputable def otherEnd := carry other (right extraField)
def extraPath := (path.append fifthWay).append pairReads
def verifyFifth : Word Fr gTwo gTwo :=
  short.append (.cons (.grid _ (.rd (0,2) false fifthPlace false))
    (.single (.grid _ (.tick2 (0,2)))))
def otherWord := extraPath.append verifyFifth
noncomputable def otherKeys := insert (Sum.inl fifthKey) fiveKeys

open APFSib.Links (trueFrom)
open APFSib.Undoing (splitA splitB)

def members (F : JField) : Num4 × Num4 :=
  let u := (F hub site).1
  let v := (F hub north).1
  (trueFrom (splitA u) (splitA v),trueFrom (splitB u) (splitB v))

end Seeker.Flanks201
