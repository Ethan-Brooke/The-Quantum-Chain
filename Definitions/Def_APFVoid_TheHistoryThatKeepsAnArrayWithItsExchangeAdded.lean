/-
name: APFVoid_TheHistoryThatKeepsAnArrayWithItsExchangeAdded
title: The history that keeps an array with its exchange added
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange and the cancellation it leaves, Closet de82b6d55, void/exchange-cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 history: make a sum, balance, add, hand on the exchange, add, and keep. kept: the room after it. number: the array it keeps.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWireThatHandsOnAnArrayAndItsExchangeAndTheTestEachCellThenReads
import Theorems.Thm_APFVoid_one_fixed_wire_hands_on_an_array_and_its_exchange_and_the_adding_wire_then_holds_their_sum_in_the_original_cells

set_option autoImplicit false

namespace Astra.ExchangeCancel316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Meet317

open Seeker.Dispatch (Room)

open Seeker.Knock132 Seeker.Self232 Seeker.Sheet222 Seeker.Keep233

open APFSib.JointSheets APFSib.TwoSums

open Astra.Cancel316 Astra.SumKeeper316

def history (w : Local) (o : Bool) :=
  (((((made w o).append (wireAt balance)).append (wireAt addWire)).append
    (wireAt inputWire)).append (wireAt addWire)).append keeper

def kept (o : Bool) (s : Room) := ServingMotion.finish (deliver (result o s))

def number (o : Bool) (s : Room) := sym (residual o (joint s.2))

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

end Astra.ExchangeCancel316
