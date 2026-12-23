/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_stored_bits_retain_precisely_the_kept_columns
title: The full eighteen answers after a choice equal precisely the signs of the retained first columns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: The full eighteen answers after a choice equal precisely the signs of the retained first columns. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_eight_cell_answers_of_the_last_wire_are_exactly_the_signed_entries_it_keeps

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

theorem columns (k : Keep) (s t : Room) :
    bit (storeAt k s) = bit (storeAt k t) ↔
      ∀ d, k d = true → ∀ i, port s d i 0 = port t d i 0 := by
  constructor
  · intro h d kd i
    have ans (n : Bool) := congrFun h (pin d i n)
    simp only [signTest,kd,Bool.true_and] at ans
    exact twoSigns _ _ _ _ (ans false) (ans true)
  intro h
  have same (d : Bool) (i : Fin 2) (n : Bool) :
      bit (storeAt k s) (pin d i n) = bit (storeAt k t) (pin d i n) := by
    rw [signTest,signTest]
    cases e : k d
    · rfl
    rw [h d e i]
  funext j
  fin_cases j
  · exact same false 0 false
  · exact same false 0 true
  · exact same false 1 false
  · exact same false 1 true
  · exact same true 0 false
  · exact same true 0 true
  · exact same true 1 false
  · exact same true 1 true
  all_goals rfl

end Seeker.Close318
