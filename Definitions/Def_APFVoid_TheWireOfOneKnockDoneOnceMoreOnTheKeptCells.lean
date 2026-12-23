/-
name: APFVoid_TheWireOfOneKnockDoneOnceMoreOnTheKeptCells
title: The wire of one knock done once more on the kept cells
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, when a half turn of the original joint has a step of its own, Closet 77e41074e, void/knock-after-keeper-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 bitsOf, nextBits, label: the kept cells, the cells after the wire, and the heading and sign they show. once, onceRoom: the wire done once, as a history and as a room.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFVoid_TheMembersKnockedAnyNumberOfTimesBeforeTheKeeper
import Theorems.Thm_APFVoid_the_two_members_knocks_may_be_done_after_the_keeper_by_one_fixed_wire_at_the_same_bill_with_every_later_run_alike

set_option autoImplicit false

namespace Astra.KnockAfterKeeper316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Meet317 (Local wireAt runAt)

open Astra.ExchangeMates316 Astra.SumDetector316 Astra.SumKeeper316

abbrev bitsOf (z : Room) := fun j : Fin 18 => value (z.2.2 j)

def nextBits (v : Fin 18 → Bool) := fun j => (gate true 1 0 j).eval v

def once (v : Local) := v.append (wireAt (wire true 1 0))

def onceRoom (z : Room) := runAt (wire true 1 0) z

def label (v : Fin 18 → Bool) : Fin 4 × Bool :=
  (if v 0 then 0 else if v 1 then 1 else if v 2 then 2 else 3, v 16)

variable {C : NNReal} {hr : Respects C} {x z : Room} {w : Local}

end Astra.KnockAfterKeeper316
