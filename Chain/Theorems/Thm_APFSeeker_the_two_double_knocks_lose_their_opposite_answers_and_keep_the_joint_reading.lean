/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_the_two_double_knocks_lose_their_opposite_answers_and_keep_the_joint_reading
title: The two double knocks lose their opposite answers and keep the joint reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: The two double knocks lose their opposite answers and keep the joint reading. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_after_the_contact_all_paid_tests_agree_exactly_on_the_product_and_matrix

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem mask (h : served C hr b w s a) (t : Bool) :
    ready C b (Switch295.direct (w.append send) t) ↔ t = Switch295.indicator (select a) :=
  (Switch295.physical (paid h) t).1

theorem oppositePort {v : LocalWord} {y : Room} {d : Pair}
    (h : served C hr b w s a) (k : served C hr b v y d) (e : d = half a) :
    ready C b (Switch295.direct w true) ↔ ¬ready C b (Switch295.direct v true) := by
  refine ((Switch295.physical h true).1.trans ?_).trans
    (not_congr (Switch295.physical k true).1.symm)
  rw [e,half,Switch295.complement]
  cases Switch295.indicator a <;> decide

theorem nontrivial (a : Pair) : a ≠ half a := by
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem merge {v : LocalWord} {y : Room} {d : Pair}
    (h : served C hr b w s a) (k : served C hr b v y d)
    (g : s.1 = y.1) (e : d = half a) :
    ¬future C b w v ∧
    Withdraw191.joined C hr b (w.append send) (v.append send) (result s) (result y) := by
  have ne := nontrivial a
  have m : view a = view d := (Track294.viewIff _ _).mpr (.inr e)
  exact ⟨fun z => ne ((necessary h k z).trans e),
    (joinedIff (paid h) (paid k) g).mpr ((reprIff _ _).mpr m)⟩

theorem across (h : served C hr b w s a) :
    ¬ future C b (twiceWord w true) (twiceWord w false) ∧
    Withdraw191.joined C hr b ((twiceWord w true).append send)
      ((twiceWord w false).append send) (result (twiceRoom s true)) (result (twiceRoom s false)) :=
  merge (Track294.twicePaid h true) (Track294.twicePaid h false)
    ((Track294.twoGrid s true).trans (Track294.twoGrid s false).symm) (Track294.gap a).1

end Seeker.Fold296
