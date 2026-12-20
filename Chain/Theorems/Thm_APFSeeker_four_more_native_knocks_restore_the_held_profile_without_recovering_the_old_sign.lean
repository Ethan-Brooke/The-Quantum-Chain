/-
APF Foundation Ledger — private research, Seeker 297
name: APFSeeker_four_more_native_knocks_restore_the_held_profile_without_recovering_the_old_sign
title: Four more native knocks restore the held profile without recovering the old sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295, 296 and master c9a3405e.
statement: Four more native knocks restore the held profile without recovering the old sign. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_actual_histories_preserve_their_joint_task_while_hiding_a_decodable_sign

set_option autoImplicit false

namespace Seeker.Return297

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
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)
open Seeker.Fold296
open APFOne.ReturnTest
open APFOne.FieldContinuation (terminal Tree answer)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem fourTurns (d : Pair) (i : Bool) :
    afterTwo (afterTwo d i) i = d := by
  rcases d with ⟨j,k⟩
  revert j k i
  decide +kernel

theorem cycle (h : served C hr b w s a) (i : Bool) :
    let z := twiceRoom (twiceRoom s i) i
    let v := twiceWord (twiceWord w i) i
    served C hr b v z a ∧ Withdraw191.joined C hr b w v s z := by
  have f := Track294.twicePaid (Track294.twicePaid h i) i
  rw [fourTurns] at f
  exact ⟨f,coincide h f ((Track294.twoGrid _ i).trans (Track294.twoGrid s i)).symm⟩

theorem afterCycle (h : served C hr b w s a) (n : ℕ) (k i : Bool) :
    let y := cut s n k
    let u := history w n k
    let z := twiceRoom (twiceRoom y i) i
    let v := twiceWord (twiceWord u i) i
    Withdraw191.joined C hr b u v y z ∧
    (ready C b (Switch295.direct v true) ↔
      true = Switch295.indicator (select (afterTwo a true))) := by
  obtain ⟨f,r⟩ := cycle (arms h n k).1 i
  have e : select (afterTwo a k) = select (afterTwo a true) := by
    cases k
    · exact (reprIff _ _).mpr (jointSame a).symm
    · rfl
  rw [e] at f
  exact ⟨r,(Switch295.physical f true).1⟩

end Seeker.Return297
