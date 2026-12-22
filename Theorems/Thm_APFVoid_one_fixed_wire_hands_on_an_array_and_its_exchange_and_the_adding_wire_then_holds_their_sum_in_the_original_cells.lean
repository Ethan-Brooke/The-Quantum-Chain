/-
name: APFVoid_one_fixed_wire_hands_on_an_array_and_its_exchange_and_the_adding_wire_then_holds_their_sum_in_the_original_cells
title: One fixed wire hands on an array and its exchange, and the adding wire then holds their sum in the original cells
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange and the cancellation it leaves, Closet de82b6d55, void/exchange-cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. paired: after the wire the first port has the array and the second has it with rows and columns exchanged.
 2. delivered: after the adding wire the room holds the array with its exchange added.
 3. normalized, cell: every interior cell then reads one fixed test of one entry of that sum.
note: A step of wires in the original room. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWireThatHandsOnAnArrayAndItsExchangeAndTheTestEachCellThenReads
import Theorems.Thm_APFVoid_a_reading_that_respects_exchange_answers_one_of_the_two_rests_and_the_other_is_left_which_one_knock_of_the_first_member_makes
import Definitions.Def_APFVoid_AnArrayWithItsExchangeAddedAndTheSkewAndTheDiagonalRest

set_option autoImplicit false

namespace Astra.ExchangeCancel316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open APFSib.JointSheets Seeker.Meet317

open Astra.Cancel316

-- The second port receives the first port in exchanged row and column order.

theorem paired (s : Room) :
    port (runAt inputWire s) false = port s false ∧
    port (runAt inputWire s) true = (port s false).transpose := by
  constructor <;> ext i j <;>
    simp only [inputWire,port,Matrix.transpose_apply,if_true,Bool.false_eq_true,if_false,
      show (0:ℕ)+1=1 from rfl,show (2:ℕ)+1=3 from rfl,takeSlot _ _ 0 (by decide),
      takeSlot _ _ 1 (by decide),takeSlot _ _ 2 (by decide),takeSlot _ _ 3 (by decide),copies]

theorem delivered (s : Room) :
    port (deliver s) false + port (deliver s) true = sym (port s false) := by
  have e := adds (runAt inputWire s)
  rw [(paired s).1,(paired s).2] at e
  exact e

private theorem orBit (s : Room) (a b : Expr) :
    see s (.beside a b) = (see s a || see s b) := rfl

theorem normalized (s : Room) (n : ℕ) (i j : Fin 2) :
    see (runAt inputWire s) (addSlots n i j) = signal n (sym (port s false) i j) := by
  by_cases h : n < 4
  · interval_cases n <;>
      simp only [addSlots,digit,signedTap,signal,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        if_false,if_true,both,invert,orBit,inputWire,show (0:ℕ)+1=1 from rfl,show (2:ℕ)+1=3 from rfl,
        takeSlot _ _ 0 (by decide),takeSlot _ _ 1 (by decide),takeSlot _ _ 2 (by decide),
        takeSlot _ _ 3 (by decide),copies,sym,port,Matrix.add_apply,Matrix.transpose_apply] <;>
      cases see s (tap 0 i j) <;> cases see s (tap 1 i j) <;>
      cases see s (tap 0 j i) <;> cases see s (tap 1 j i) <;> decide
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
    rfl

theorem cell (s : Room) (k : Fin 18) :
    value ((deliver s).2.2 k) = signal (k.val / 4) (sym (port s false) (row k) (col k)) :=
  normalized s _ _ _

end Astra.ExchangeCancel316
