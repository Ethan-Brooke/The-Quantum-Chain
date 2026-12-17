/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_OneFixedFanoutFromTheFirstHeldRingBeforeTheOriginalWriter
title: An existing wire uses the same held raw arrangement at both places and a fixed two-knock window
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: An existing wire uses the same held raw arrangement at both places and a fixed two-knock window. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheCommonSweepOfTheTwoKnockWindowsOnTheOriginalTrial

set_option autoImplicit false

namespace Seeker.Past245

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

open APFMark.Inside (Wire runWire)

/-- Each output uses cell zero as its listed cell. The same nine existing off-list
forms feed each of the two ordered interiors. No field or output constants enter. -/
def sharedWire : Wire twoModulators.dims :=
  (fun _ => .var 0, fun j => .var (2 + j.val % 9))

def sharedWord : W := .single (.marks (0,0) (.wire twoModulators sharedWire))
def sharedAt (s : Room) : Room := (s.1,runWire twoModulators.dims sharedWire s.2)
def buildUp := (Return.pass Return.order).append sharedWord
def common := buildUp.append twiceHere
noncomputable def serve := common.append closeWord

end Seeker.Past245
