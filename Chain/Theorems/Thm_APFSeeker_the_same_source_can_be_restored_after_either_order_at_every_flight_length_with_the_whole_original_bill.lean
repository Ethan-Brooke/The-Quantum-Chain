/-
APF Foundation Ledger — private research, Seeker 279
name: APFSeeker_the_same_source_can_be_restored_after_either_order_at_every_flight_length_with_the_whole_original_bill
title: One paid source and one actual return after either order at every aligned distance on the original trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 278 and the original joined world, wires, held pair and clock laps on master d43787a4.
statement: One paid source and one actual return after either order at every aligned distance on the original trial. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_wire_redraws_both_rings_from_their_own_cells_and_keeps_exactly_the_two_place_records
import Theorems.Thm_APFSeeker_every_common_native_return_of_the_whole_source_merges_the_paid_futures_of_the_two_orders

set_option autoImplicit false

namespace Seeker.Source279

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open Seeker.Radius102 (sharp visible)

theorem ownAfter (i : Fin 2) (s : Room) : (after i s).2.1 = s.2.1 := by
  have h := APFSib.OriginalReEntry.each_knock_keeps_the_own_cells s.2
  fin_cases i
  · exact h.1
  · exact h.2

theorem ownJ (s : Room) : (jRoom s).2.1 = s.2.1 :=
  (ownAfter 0 _).trans (ownAfter 0 (exchangeRoom s))

theorem ownMirror (s : Room) : (mirror s).2.1 = s.2.1 :=
  ownAfter 1 (exchangeRoom s)

/-- Equality in the raw form type. Neither a quotient nor a Boolean reading. -/
theorem restore (s : Room) (n : ℕ) :
    source (leftEnd s n) = room101 n (source s) ∧
    source (rightEnd s n) = room101 n (source s) := by
  constructor
  · exact Prod.ext (Way278.flightEq (mirror (jRoom s)) (source s) (Eq.refl s.1) n)
      (congrArg layout ((ownMirror (jRoom s)).trans (ownJ s)))
  · exact Prod.ext (Way278.flightEq (jRoom (mirror s)) (source s) (Eq.refl s.1) n)
      (congrArg layout ((ownJ (mirror s)).trans (ownMirror s)))

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}

theorem alternatives (hs : served C hr b w s (0,0)) (fixed : source s = s) (n : ℕ) :
    Distinction C hr b (leftWord w n) (rightWord w n) (leftEnd s n) (rightEnd s n) ∧
    served C hr b (w.append (laps101 n)) (room101 n s) (0,0) ∧
    served C hr b ((leftWord w n).append resetWord) (room101 n s) (0,0) ∧
    served C hr b ((rightWord w n).append resetWord) (room101 n s) (0,0) := by
  have d : Distinction C hr b (leftWord w n) (rightWord w n) (leftEnd s n) (rightEnd s n) :=
    Way278.orders hs n
  have l := resetPaid d.1
  have r := resetPaid d.2.1
  rw [(restore s n).1,fixed] at l
  rw [(restore s n).2,fixed] at r
  exact ⟨d,Way278.flyPaid hs n,l,r⟩

end Seeker.Source279
