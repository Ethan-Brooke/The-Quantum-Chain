/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_equal_stored_signs_suffice_for_every_future_word_after_the_full_bill
title: The cell condition is exact for the actual reached three address histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: The cell condition is exact for the actual reached three address histories. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_executed_choices_have_equal_paid_futures_exactly_when_the_receiver_bits_agree
import Theorems.Thm_APFSeeker_the_choice_wire_preserves_the_original_service_and_every_paid_prefix_condition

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

theorem profile (k : Keep) (p : paid C hr x w s) (q : paid C hr x v t)
    (g : s.1 = t.1) :
    future C x (history k w) (history k v) ↔ bit (finishAt k s) = bit (finishAt k t) := by
  have grid (r : Room) : (finishAt k r).1 = r.1 := rfl
  have line (r : Room) (j : Fin 2) : value ((finishAt k r).2.1 j) = true := rfl
  exact withBits (post k p) (post k q) ((grid s).trans (g.trans (grid t).symm))
    (fun j => (line s j).trans (line t j).symm)

end Seeker.Close318
