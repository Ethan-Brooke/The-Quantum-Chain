/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_TheRawOppositionControlAtTheSameReceiver
title: The control changes the sign of the second bank before exactly the same meeting
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: The control changes the sign of the second bank before exactly the same meeting. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_serial_read_of_both_outputs_is_admitted_exactly_for_a_relative_turn

set_option autoImplicit false

namespace Seeker.Meet317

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
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

/-- This wire acts on the four actual second-bank entries and leaves the first bank alone. -/
def negateBank : Lead :=
  layout (fun n i j =>
    if n = 0 then tap 0 i j else if n = 1 then .cross (tap 1 i j) else .blank)

def negative (s : Room) := runAt negateBank (banks false false s)
def opposed (s : Room) := runAt flags (runAt meet (negative s))
def opposition (w : Local) :=
  (((branch w false false).append (wireAt negateBank)).append (wireAt meet)).append (wireAt flags)

end Seeker.Meet317
