/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_a_single_word_cannot_merge_only_the_opposite_raw_rooms_while_keeping_the_joint_classes
title: A single word cannot merge only the opposite raw rooms while keeping the joint classes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: A single word cannot merge only the opposite raw rooms while keeping the joint classes. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_raw_implication_is_preserved_by_the_two_knocks_and_every_executed_word
import Theorems.Thm_APFSeeker_each_cell_untouched_by_one_double_knock_supplies_the_raw_implication

set_option autoImplicit false

namespace Seeker.Fold296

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

theorem collapse {k : Ctx} (s : Room) (p : Word Fr gTwo k)
    {x y z : St k} (l : Executes step p (twiceRoom s true) x)
    (r : Executes step p (twiceRoom s false) y) (b : Executes step p s z) :
    x = y → x = z :=
  inheritEq (along p (start s) l r b)

theorem rawLimit {k : Ctx} (a : Pair) (s : Room) (p : Word Fr gTwo k)
    {x y z : St k} (l : Executes step p (twiceRoom s true) x)
    (r : Executes step p (twiceRoom s false) y) (b : Executes step p s z) :
    ¬ ((x = y ↔ view (afterTwo a true) = view (afterTwo a false)) ∧
       (x = z ↔ view (afterTwo a true) = view a)) := by
  rintro ⟨h,f⟩
  exact jointDiff a (f.mp (collapse s p l r b (h.mpr (jointSame a))))

theorem retainedData {k : Ctx} (a : Pair) (s : Room) (p : Word Fr gTwo k)
    {x y z : St k} (l : Executes step p (twiceRoom s true) x)
    (r : Executes step p (twiceRoom s false) y) (b : Executes step p s z)
    (read : St k → (ℤ × ℤ) × (ℤ × ℤ))
    (hx : read x = view (afterTwo a true)) (hz : read z = view a) : x ≠ y := by
  intro e
  exact jointDiff a (hx.symm.trans ((congrArg read (collapse s p l r b e)).trans hz))

end Seeker.Fold296
