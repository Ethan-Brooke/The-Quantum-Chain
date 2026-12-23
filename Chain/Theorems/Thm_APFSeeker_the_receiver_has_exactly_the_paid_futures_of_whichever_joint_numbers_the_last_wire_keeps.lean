/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_receiver_has_exactly_the_paid_futures_of_whichever_joint_numbers_the_last_wire_keeps
title: The paid futures of all four admitted wires agree exactly on their chosen joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: The paid futures of all four admitted wires agree exactly on their chosen joint readings. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_stored_bits_retain_precisely_the_kept_columns
import Theorems.Thm_APFSeeker_equal_stored_signs_suffice_for_every_future_word_after_the_full_bill
import Theorems.Thm_APFSeeker_the_first_column_on_each_of_the_two_physical_outputs_is_the_corresponding_integer_number

set_option autoImplicit false

namespace Seeker.Close318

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
open Seeker.Meet317 Seeker.Loss318

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

theorem paidIff (k : Keep) (p : paid C hr x w s) (q : paid C hr x v t)
    (g : s.1 = t.1) :
    future C x (history k w) (history k v) ↔
      ∀ d, k d = true → number d (joint s.2) = number d (joint t.2) := by
  rw [profile k p q g]
  unfold finishAt
  rw [columns]
  exact forall_congr' fun d => forall_congr' fun _ => identify p q d

theorem oneNumber (d : Bool) (p : paid C hr x w s) (q : paid C hr x v t)
    (g : s.1 = t.1) :
    future C x (history (only d) w) (history (only d) v) ↔
      number d (joint s.2) = number d (joint t.2) := by
  rw [paidIff _ p q g]
  simp [only]

end Seeker.Close318
