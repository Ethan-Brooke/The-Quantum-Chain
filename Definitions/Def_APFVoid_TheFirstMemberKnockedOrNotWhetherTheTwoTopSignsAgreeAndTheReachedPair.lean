/-
name: APFVoid_TheFirstMemberKnockedOrNotWhetherTheTwoTopSignsAgreeAndTheReachedPair
title: The first member knocked or not, whether the two top signs agree, and the reached pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 1. first, before, moved: the first member knocked or not, as a room, as a history and as signs. flag: whether the two top signs agree.
 2. leftSign, rightSign, sample: the reached pair. offDiagonal: the settings a quarter turn apart.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_exchange_interchanges_the_two_possible_endings_at_the_symmetric_cut
import Theorems.Thm_APFVoid_the_heading_wire_leaves_exactly_four_cases_and_from_the_original_launch_the_keeper_still_leaves_the_two_sums_apart
import Theorems.Thm_APFVoid_a_reading_that_respects_exchange_reads_the_two_members_turns_alike_just_when_one_first_knock_keeps_exchanged_pairs_alike

set_option autoImplicit false

namespace Astra.ExchangeMates316

open LawsOfForm APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead runAt wireAt see raw port valNum)

open Seeker.Frame194 (exchangeRoom exchangeWord swapCtx)

open APFSib.JointSheets APFSib.TwoSums

open Astra.SumKeeper316 Astra.SumDetector316

def first (d : Bool) (s : Room) := if d then after 0 s else s

def before (w : Local) (d : Bool) := if d then w.append (nativeWord 0) else w

def moved (d : Bool) (a : Signs) := if d then spin a else a

def flag (a b : Signs) := decide (a.1 = b.1)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

/-- On the physical exchange pair this one original first-turn comparison is
    exactly the missing diagonal cancellation, with an exchange-respecting reader. -/
def leftSign : Signs := (true,true)

def rightSign : Signs := (true,false)

def sample := pairM (valNum leftSign) (valNum rightSign)

def offDiagonal (a b : Signs) := decide (a.1 = b.1) != decide (a.2 = b.2)

end Astra.ExchangeMates316
