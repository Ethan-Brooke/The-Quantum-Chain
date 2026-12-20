/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_missing_one_middle_cut_can_hide_which_ring_turned_twice
title: Missing one middle cut can hide which ring turned twice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: Missing one middle cut can hide which ring turned twice. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_old_product_takes_the_same_step_for_either_ring_but_the_matrix_separates_them
import Theorems.Thm_APFSeeker_the_original_word_pays_for_each_choice_and_the_common_flight

set_option autoImplicit false

namespace Seeker.Track294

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
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem gap (a : Pair) :
    afterTwo a false = jPhase (jPhase (afterTwo a true)) ∧
    afterTwo a false ≠ afterTwo a true ∧
    (opens (afterTwo a false) ↔ ¬opens (afterTwo a true)) ∧
    bit (afterTwo a false) = bit (afterTwo a true) := by
  unfold opens
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem middle (h : served C hr b w s a) (m : ℕ) (p q : V3) :
    served C hr b (move m w true) (arrive m s true) (turn a true) ∧
    served C hr b (move m w false) (arrive m s false) (turn a false) ∧
    joint (turn a true) = joint (turn a false) ∧
    matrixOf (asOne (arrive m s true)) ≠ matrixOf (asOne (arrive m s false)) := by
  have l := movePaid h m true
  have r := movePaid h m false
  exact ⟨l,r,(oneProduct p q _ true).trans (oneProduct p q _ false).symm,
    oneMatrix l.2.2 r.2.2⟩

end Seeker.Track294
