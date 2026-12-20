/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeeker_three_identical_blocks_align_every_held_companion_and_hold_it_there
title: Three identical blocks align every held companion and hold it there
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: Three identical blocks align every held companion and hold it there. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_feedback_block_preserves_the_full_serving_task_and_paid_future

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

theorem repeatPaid (h : served C hr b w s a) (n : ℕ) :
    served C hr b (again w n) (reached s n) (a.1,advance^[n] a.2) ∧
    (reached s n).1 = s.1 ∧ context89 (reached s n).2 0 = context89 s.2 0 := by
  induction n with
  | zero => exact ⟨h,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨t,x,y⟩ := paid ih.1
    rw [Function.iterate_succ_apply']
    exact ⟨t,x.trans ih.2.1,y.trans ih.2.2⟩

theorem locks (j : Fin 4) (n : ℕ) : advance^[3+n] j = 3 := by
  induction n with
  | zero => revert j; decide +kernel
  | succ n ih =>
    rw [← Nat.add_assoc,Function.iterate_succ_apply',ih]
    rfl

theorem fromAny (h : served C hr b w s a) (n : ℕ) :
    served C hr b (again w (3+n)) (reached s (3+n)) (a.1,3) ∧
    (reached s (3+n)).1 = s.1 ∧ context89 (reached s (3+n)).2 0 = context89 s.2 0 := by
  have q := repeatPaid h (3+n)
  rwa [locks] at q

theorem heldFuture {i : Fin 4} (h : served C hr b w s (i,3)) (n : ℕ) :
    Withdraw191.joined C hr b w (again w n) s (reached s n) := by
  have fixedPoint : advance^[n] 3 = 3 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
  have q := repeatPaid h n
  rw [fixedPoint] at q
  exact coincide h q.1 q.2.1.symm

end Seeker.Home293
