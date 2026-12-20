/-
APF Foundation Ledger — private research, Seeker 297
name: APFSeeker_the_old_positive_answer_is_a_subexpression_reading_of_the_reached_room
title: The old positive answer is a subexpression reading of the reached room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295, 296 and master c9a3405e.
statement: The old positive answer is a subexpression reading of the reached room. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_both_original_rings_are_recoverable_as_raw_expressions_inside_the_written_forms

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

theorem indicatorTable (a : Pair) :
    (Interface149.input a.1 == eight a.2 3) = Switch295.indicator a := by
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem decode (h : paired s a) : insideAnswer (result s) = Switch295.indicator a := by
  have d : value (s.2.2 0) = Interface149.input a.1 := congrArg Prod.fst h.1
  have k : value (s.2.2 13) = eight a.2 3 := congrFun (congrArg Prod.snd h.2) 3
  have f : value (priorCells (result s) 0) = Interface149.input a.1 :=
    (congrArg value (congrFun (inside s) 0)).trans d
  have g : value (priorCells (result s) 13) = eight a.2 3 :=
    (congrArg value (congrFun (inside s) 13)).trans k
  rw [insideAnswer,f,g,indicatorTable]

theorem priorOffer (h : served C hr b w s a) (t : Bool) :
    ready C b (Switch295.direct w t) ↔ t = insideAnswer (result s) := by
  rw [decode h.2.2]
  exact (Switch295.physical h t).1

theorem acrossAll (h : served C hr b w s a) (n : ℕ) (k : Bool) :
    served C hr b (before w n k) (arrived s n k) (afterTwo a k) ∧
    insideAnswer (cut s n k) = Switch295.indicator (afterTwo a k) := by
  have u := Way278.flyPaid (Track294.twicePaid h k) n
  exact ⟨u,decode u.2.2⟩

theorem unlike (h : served C hr b w s a) (n : ℕ) :
    insideAnswer (cut s n true) ≠ insideAnswer (cut s n false) := by
  rw [(acrossAll h n true).2,(acrossAll h n false).2,(Track294.gap a).1]
  exact (Switch295.blind (afterTwo a true)).2.2.2

end Seeker.Return297
