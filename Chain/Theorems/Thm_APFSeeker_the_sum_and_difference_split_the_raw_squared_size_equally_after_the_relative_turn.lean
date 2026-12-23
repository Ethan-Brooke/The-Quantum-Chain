/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_the_sum_and_difference_split_the_raw_squared_size_equally_after_the_relative_turn
title: The signed arrays have squared sizes four on input and eight at each output for every actual preparation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: The signed arrays have squared sizes four on input and eight at each output for every actual preparation. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_reached_arrays_cancel_in_opposite_ports_under_the_two_candidate_readings

set_option autoImplicit false

namespace Seeker.Meet317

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

theorem sizes (s : Room) :
    let A := joint s.2
    squares A = 4 ∧ squares (A + twice A) = 8 ∧ squares (A - twice A) = 8 := by
  rw [raw]
  generalize signAt s 0 = u
  generalize signAt s 1 = v
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem atRead (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    squares (joint s.2) = 4 ∧ squares (port (last s) false) = 8 ∧
    squares (port (last s) true) = 8 := by
  obtain ⟨p,q,_⟩ := retain s h
  rw [p,q]
  exact sizes s

/-- The value of the second bank in the opposition control is
also the result of two actual turns of the first member. -/
theorem reversal (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    joint (after 0 (after 0 s)).2 = -joint s.2 := by
  have ha := heldAfter 0 s.2 h
  rw [raw,raw,signTurn (after 0 s) ha 0,signOther (after 0 s) 0 1 (by decide),
    signTurn s h 0,signOther s 0 1 (by decide)]
  generalize signAt s 0 = u
  generalize signAt s 1 = v
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Seeker.Meet317
