/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_the_two_double_turns_leave_opposite_original_answers_and_equal_joint_readings
title: The two double turns leave opposite original answers and equal joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: The two double turns leave opposite original answers and equal joint readings. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_missing_one_middle_cut_can_hide_which_ring_turned_twice
import Theorems.Thm_APFSeeker_the_ordinary_knock_predictor_has_exactly_the_common_half_turn_ambiguity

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

theorem kernelPair {v : LocalWord} {x : Room}
    (l : served C hr b w s (afterTwo a true)) (r : served C hr b v x (afterTwo a false))
    (p q : V3) :
    joint (afterTwo a true) = joint (afterTwo a false) ∧
    matrixOf (asOne s) = matrixOf (asOne x) ∧
    APFSib.Predictor.SameFuture shift view (afterTwo a true) (afterTwo a false) ∧
    (allowed C b v ↔ ¬allowed C b w) := by
  have e := (gap a).1
  have d := (classification l.2.2 r.2.2 p q).mpr (.inr e)
  have t : opens (afterTwo a false) ↔ ¬opens (afterTwo a true) := (gap a).2.2.1
  exact ⟨d.1,d.2,(ordinary _ _).mpr (.inr e),
    (fixedRead r).1.trans (t.trans (not_congr (fixedRead l).1.symm))⟩

theorem twoGrid (s : Room) (k : Bool) : (twiceRoom s k).1 = s.1 := rfl

theorem double (h : served C hr b w s a) (p q : V3) :
    served C hr b (twiceWord w true) (twiceRoom s true) (afterTwo a true) ∧
    served C hr b (twiceWord w false) (twiceRoom s false) (afterTwo a false) ∧
    (twiceRoom s true).1 = (twiceRoom s false).1 ∧
    joint (afterTwo a true) = joint (afterTwo a false) ∧
    matrixOf (asOne (twiceRoom s true)) = matrixOf (asOne (twiceRoom s false)) ∧
    APFSib.Predictor.SameFuture shift view (afterTwo a true) (afterTwo a false) ∧
    (allowed C b (twiceWord w false) ↔ ¬allowed C b (twiceWord w true)) := by
  have l := twicePaid h true
  have r := twicePaid h false
  exact ⟨l,r,(twoGrid s true).trans (twoGrid s false).symm,kernelPair l r p q⟩

end Seeker.Track294
