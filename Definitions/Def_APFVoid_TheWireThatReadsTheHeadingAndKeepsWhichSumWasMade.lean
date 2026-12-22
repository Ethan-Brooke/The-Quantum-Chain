/-
name: APFVoid_TheWireThatReadsTheHeadingAndKeepsWhichSumWasMade
title: The wire that reads the heading and keeps which sum was made
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original keeper requires of the two reference sums, Closet 3c1fa86c9, void/reference-duty-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. bothWire, stored, history: the wire, the state it leaves, and the word.
 2. bin: the two marks that keep which sum was made.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_the_heading_wire_leaves_exactly_four_cases_and_from_the_original_launch_the_keeper_still_leaves_the_two_sums_apart

set_option autoImplicit false

namespace Astra.SumRival316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233

open Seeker.Meet317 (Local Lead see runAt wireAt)

open APFSib.TwoSums

open Astra.SumKeeper316 Astra.SumDetector316

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

/-- Same four fixed heading outputs plus the earlier all-live test in the two
    spare cells. All gates read only the sum port, irrespective of the offer. -/
def bothWire : Lead :=
  (commonWire.1,fun j => if j.val = 16 then allLive else if j.val = 17 then .cross allLive else commonWire.2 j)

def stored (o : Bool) (s : Room) := runAt bothWire (sumRoom o s)

def history (w : Local) (o : Bool) := (made w o).append (wireAt bothWire)

def bin (d : Bool) : Fin 18 := if d then 17 else 16

end Astra.SumRival316
