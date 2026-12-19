/-
APF Foundation Ledger — private research, Seeker 297
name: APFSeeker_the_two_actual_histories_preserve_their_joint_task_while_hiding_a_decodable_sign
title: The two actual histories preserve their joint task while hiding a decodable sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295, 296 and master c9a3405e.
statement: The two actual histories preserve their joint task while hiding a decodable sign. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_old_positive_answer_is_a_subexpression_reading_of_the_reached_room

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

theorem arms (h : served C hr b w s a) (n : ℕ) (k : Bool) :
    served C hr b (history w n k) (cut s n k) (select (afterTwo a k)) ∧
    (ready C b (Switch295.direct (before w n k) true) ↔
      true = insideAnswer (cut s n k)) := by
  have u := (acrossAll h n k).1
  exact ⟨paid u,priorOffer u true⟩

theorem agreeCut (h : served C hr b w s a) (n : ℕ) :
    agrees (cut s n true) (cut s n false) := by
  have l := (arms h n true).1
  have r := (arms h n false).1
  have g := (during h n).2.2.1
  have e := (reprIff _ _).mpr (jointSame a)
  rw [← e] at r
  refine ⟨g,fun i => (l.2.1 i).trans (r.2.1 i).symm,Profile186.cells _ _ ?_⟩
  intro i
  fin_cases i
  · exact l.2.2.1.trans r.2.2.1.symm
  · exact l.2.2.2.trans r.2.2.2.symm

theorem bothTasks (h : served C hr b w s a) (n : ℕ) :
    Withdraw191.joined C hr b (history w n true) (history w n false)
      (cut s n true) (cut s n false) ∧
    insideAnswer (cut s n true) ≠ insideAnswer (cut s n false) := by
  exact ⟨(during h n).2.2.2.2.2.2,unlike h n⟩

theorem earlierDifferent (h : served C hr b w s a) (n : ℕ) :
    Return.cls C (arrived s n true) ≠ Return.cls C (arrived s n false) := by
  intro e
  have l := (acrossAll h n true).1
  have r := (acrossAll h n false).1
  exact (Track294.gap a).2.1 (recover r l (Profile186.toSpent _ _ _ e.symm))

end Seeker.Return297
