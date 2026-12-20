/-
APF Foundation Ledger — private research, Seeker 231
name: APFSeeker_TheFourArrayWordAndItsCuts
title: The four comparisons in order after a single original service and settling sweep
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565, JointSheets, Seeker 132, 222 and 230A.
statement: The four comparisons in order after a single original service and settling sweep.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Theorems.Thm_APFSeeker_the_two_raw_offers_test_the_orientation_on_the_original_trial

set_option autoImplicit false

namespace Seeker.Test231

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222

def fourWord (A B third V : JointM) : Word Fr gTwo gTwo :=
  (compareWord A B).append ((nativeWord 1).append ((testWord third).append
    ((nativeWord 1).append ((nativeWord 0).append (testWord V)))))

def nextCut (A B : JointM) (s : Room) := after 1 (finish A B s)
def lastCut (A B third V : JointM) (s : Room) := finish third V (nextCut A B s)

def quad (m : Memory) : Word Fr gTwo gTwo :=
  let A := joint m
  let B := twice A
  let third := knockSecond B
  fourWord A B third (twice third)

end Seeker.Test231
