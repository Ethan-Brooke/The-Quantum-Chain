/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeeker_every_positive_reference_check_is_an_original_admitted_read
title: Every positive reference check is an original admitted read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: Every positive reference check is an original admitted read. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_settling_order_reads_the_second_drive_and_gate_two

set_option autoImplicit false

namespace Seeker.Home293

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem gateFive (j : Fin 4) : eight j 5 = true ↔ j = 3 := by
  revert j
  decide +kernel

theorem observe (h : served C hr b w s a) :
    (ready C b (inspect w) ↔ a.2 = 3) ∧
    (a.2 = 3 → served C hr b (inspect w) s a) ∧ charge (inspect w) = keys := by
  obtain ⟨e,x,d⟩ := testSign h 1 5
  change ready C b (inspect w) ↔ eight a.2 5 = true at e
  change eight a.2 5 = true → Complete C hr b (inspect w) s at x
  exact ⟨e.trans (gateFive _),fun t => ⟨x ((gateFive _).mpr t),h.2⟩,d⟩

theorem originalCheck (h : served C hr b w home a) :
    (ready C b (inspect w) ↔ raw Pair083.named83) ∧
    (raw Pair083.named83 → served C hr b (inspect w) home a) ∧ charge (inspect w) = keys := by
  rw [← atHome h.2.2]
  exact observe h

end Seeker.Home293
