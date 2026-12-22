/-
name: APFVoid_TheWireThatHandsOnAnArrayAndItsExchangeAndTheTestEachCellThenReads
title: The wire that hands on an array and its exchange, and the test each cell then reads
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange and the cancellation it leaves, Closet de82b6d55, void/exchange-cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 1. copies, inputWire: the second port takes the first port's entries with row and column exchanged. deliver: that wire and then the adding wire.
 2. signal, row, col: what a cell reads of its entry, and which entry it is.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_AnArrayWithItsExchangeAddedAndTheSkewAndTheDiagonalRest
import Theorems.Thm_APFVoid_a_reading_that_respects_exchange_answers_one_of_the_two_rests_and_the_other_is_left_which_one_knock_of_the_first_member_makes

set_option autoImplicit false

namespace Astra.ExchangeCancel316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open APFSib.JointSheets Seeker.Meet317

open Astra.Cancel316

-- The second port receives the first port in exchanged row and column order.

def copies (n : ℕ) (i j : Fin 2) : Expr :=
  match n with
  | 0 => tap 0 i j
  | 1 => tap 1 i j
  | 2 => tap 0 j i
  | 3 => tap 1 j i
  | _ => .blank

def inputWire := layout copies

def deliver (s : Room) := runAt addWire (runAt inputWire s)

def signal (n : ℕ) (v : ℤ) : Bool :=
  match n with
  | 0 => decide (0 < v)
  | 1 => decide (v < 0)
  | 2 => decide (v = 4)
  | 3 => decide (v = -4)
  | _ => false

def row (k : Fin 18) : Fin 2 := ⟨(k.val / 2) % 2, by omega⟩

def col (k : Fin 18) : Fin 2 := ⟨k.val % 2, by omega⟩

end Astra.ExchangeCancel316
