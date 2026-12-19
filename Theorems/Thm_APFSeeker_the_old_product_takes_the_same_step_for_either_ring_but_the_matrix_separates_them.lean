/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_the_old_product_takes_the_same_step_for_either_ring_but_the_matrix_separates_them
title: The old product takes the same step for either ring but the matrix separates them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: The old product takes the same step for either ring but the matrix separates them. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_sign_of_the_rank_one_entry_swaps_between_the_two_possible_next_knocks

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

theorem oneProduct (p q : V3) (a : Pair) (k : Bool) :
    joint (turn a k) = jquarter (joint a) := by
  obtain ⟨u,v⟩ := transfer p q embedding embedding embedTurn embedTurn a.1 a.2
  cases k
  · exact u.symm.trans v
  · exact v

theorem oneMatrix {x y : Room} (h : paired x (turn a true)) (d : paired y (turn a false)) :
    matrixOf (asOne x) ≠ matrixOf (asOne y) := by
  intro eqn
  have f := matrixSign h
  rw [eqn,← matrixSign d,opposite] at f
  revert f
  cases bit (turn a true) <;> decide

theorem productSeries (p q : V3) (a : Pair) (ks : List Bool) :
    joint (advanceBy a ks) = jquarter^[ks.length] (joint a) := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih =>
    rw [advanceBy,ih,oneProduct p q,List.length_cons,Function.iterate_succ_apply]

end Seeker.Track294
