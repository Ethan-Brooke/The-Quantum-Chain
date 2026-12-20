/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_TheClockReflectionAndTheSinglePairProbeOfTheJoinedOutput
title: Reflection in one coordinate for comparing old words and a fresh test for a common arrival
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: Reflection in one coordinate for comparing old words and a fresh test for a common arrival. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoUnfilteredHopsOfTheOriginalServedField

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.Before117 (spin mirror)

/-- A comparison of fields for the proof. This is not an additional fragment. -/
def reflect (a : Fin 3) (F : JField) : JField := fun p q =>
  let j := swapJ (F (mirror p) q)
  swapJ (spin a j.1,spin a j.2)

def hit : Fr both both := .grid _ (.mkPair (1,1) (pos true) true)
def echo : Fr both both := .grid _ (.rdPair (1,1) (pos true) true)
def extra := TiedGrid.pairRec (1,1) (pos true) true
def probe : Word Fr both both := .cons hit (.single echo)
def readout := (launch.append probe).append close
noncomputable def fourKeys : Finset (Rec gTwo) := insert (.inl extra) keys

end Seeker.Fork240
