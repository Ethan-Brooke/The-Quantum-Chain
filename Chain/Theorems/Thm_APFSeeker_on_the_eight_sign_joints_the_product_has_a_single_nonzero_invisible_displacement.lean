/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_on_the_eight_sign_joints_the_product_has_a_single_nonzero_invisible_displacement
title: Two raw positions have the same product exactly at zero or one particular displacement
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: Two raw positions have the same product exactly at zero or one particular displacement. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheEightReachedRawJointsIndexedByQuarterTurnsAndASimultaneousTurn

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

theorem possible (g : Index) :
    g = 0 ∨ g = hiddenStep ∨ g = togetherStep ∨ g = halfStep ∨ g + g = halfStep := by
  rcases g with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide

theorem products (g h : Index) :
    productReading (point g) = productReading (point h) ↔ h-g = 0 ∨ h-g = hiddenStep := by
  rcases g with ⟨i,j⟩
  rcases h with ⟨m,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases m <;> fin_cases n <;> decide

theorem different : Function.Injective point := by
  intro g h e
  rcases (products g h).mp (congrArg productReading e) with z|z
  · exact (sub_eq_zero.mp z).symm
  · have u : ∀ a : Index, point a ≠ point (hiddenStep + a) := by
      rintro ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> decide
    rw [sub_eq_iff_eq_add.mp z] at e
    exact (u g e).elim

end Seeker.Close318
