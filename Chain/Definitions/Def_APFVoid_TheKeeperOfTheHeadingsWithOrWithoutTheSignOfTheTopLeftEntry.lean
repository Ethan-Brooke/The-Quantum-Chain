/-
name: APFVoid_TheKeeperOfTheHeadingsWithOrWithoutTheSignOfTheTopLeftEntry
title: The keeper of the headings, with or without the sign of the top left entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 1. diagonal: the cell that reads the sign. recorder: the wire of the headings, with the sign in the last two cells or without it.
 2. room, prefixWord, watched, endRoom: the room and the history before the keeping and after it. outbit, bin: what a cell reads, and where the sign is.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheFirstMemberKnockedOrNotWhetherTheTwoTopSignsAgreeAndTheReachedPair
import Theorems.Thm_APFVoid_exchange_and_then_one_first_knock_leave_the_headings_alike_and_on_one_reached_pair_the_reading_is_alike_just_when_the_two_turns_are

set_option autoImplicit false

namespace Astra.ExchangeMates316

open LawsOfForm APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead runAt wireAt see raw port valNum)

open APFSib.JointSheets APFSib.TwoSums

open Astra.SumKeeper316 Astra.SumDetector316

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

/-- The repeated reference is 2 times the first turn of the pair. Its entry
    (1,0) is twice the original pair's (0,0) entry. -/
def diagonal := signGate false 1 0

def recorder (extra : Bool) : Lead := (commonWire.1,fun j =>
  if extra && decide (j.val=16) then diagonal else
  if extra && decide (j.val=17) then .cross diagonal else commonWire.2 j)

def room (extra : Bool) (s : Room) := runAt (recorder extra) (sumRoom false s)

def prefixWord (extra : Bool) (w : Local) := (made w false).append (wireAt (recorder extra))

def watched (extra : Bool) (w : Local) := (prefixWord extra w).append keeper

def endRoom (extra : Bool) (s : Room) := ServingMotion.finish (room extra s)

def outbit (extra : Bool) (j : Fin 18) (z : GaussianInt) (tag : Bool) :=
  if extra && decide (j.val=16) then tag else
  if extra && decide (j.val=17) then !tag else
  decide (component z (decide (j.val % 4 ≥ 2)) = threshold (decide (j.val % 2 = 1)))

def bin (tag : Bool) : Fin 18 := if tag then 16 else 17

end Astra.ExchangeMates316
