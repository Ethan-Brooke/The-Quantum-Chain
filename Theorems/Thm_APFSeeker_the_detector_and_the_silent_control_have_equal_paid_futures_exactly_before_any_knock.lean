/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_the_detector_and_the_silent_control_have_equal_paid_futures_exactly_before_any_knock
title: Same source and budget with opposite retained answers after a turn and identical paid futures during silence
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Same source and budget with opposite retained answers after a turn and identical paid futures during silence. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_literal_source_and_grid_run_with_and_without_the_contact
import Theorems.Thm_APFSeeker_the_sign_reports_whether_any_turn_has_occurred_in_every_finite_history

set_option autoImplicit false

namespace Seeker.Raw288

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r u : Stage} {p q : Fin 4}

theorem idleOnly (a : Bool) (t : List Bool) (x : Pair) (h : occurs t = false) :
    positions a t x = x := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    cases c
    · exact ih h
    · exact False.elim (Bool.false_ne_true h.symm)

theorem opposite {v : LocalWord} {z : Room} {i j : Fin 4}
    (h : served C hr b w s (p,q)) (d : served C hr b v z (i,j))
    (t l : List Bool) (a : Bool) (u : occurs t = true) (k : (a && occurs l) = false) :
    residual C (doneAt true t (cleared s)) ≠ residual C (doneAt a l (cleared z)) := by
  intro e
  have x := (armedRun h true t).1
  have y := (armedRun d a l).1
  have r := congrArg (fun z : Pair => input z.2) (Frame194.recover x y e)
  change input (positions true t (p,target false q)).2 =
    input (positions a l (i,target false j)).2 at r
  rw [response,response] at r
  change (input (target false q) || (true && occurs t)) =
    (input (target false j) || (a && occurs l)) at r
  rw [u,k,(partnerFinish false q).2.1,(partnerFinish false j).2.1] at r
  exact Bool.false_ne_true r.symm

theorem comparison (h : served C hr b w s (p,q)) (t : List Bool) :
    let w0 := w.append clearW
    let l := w0.append (history true t)
    let m := w0.append (history false t)
    let x := doneAt true t (cleared s)
    let y := doneAt false t (cleared s)
    Complete C hr b l x ∧ Complete C hr b m y ∧
    APFMark.Inside.firstOf x.2 = APFMark.Inside.firstOf y.2 ∧ x.1 = y.1 ∧
    (joined C hr b l m x y ↔ occurs t = false) ∧
    (residual C x = residual C y ↔ occurs t = false) := by
  have a := (armedRun h true t).1
  have d := (armedRun h false t).1
  have f := identicalSource (cleared s) true t
  have g := f.2.trans (identicalSource (cleared s) false t).2.symm
  have k : residual C (doneAt true t (cleared s)) = residual C (doneAt false t (cleared s)) →
      occurs t = false := by
    intro e
    cases u : occurs t
    · rfl
    · exact False.elim (opposite h h t t false u rfl e)
  refine ⟨a.1,d.1,f.1,g,?_⟩
  have rev : occurs t = false → joined C hr b
      ((w.append clearW).append (history true t)) ((w.append clearW).append (history false t))
      (doneAt true t (cleared s)) (doneAt false t (cleared s)) := by
    intro u
    rw [idleOnly _ t _ u] at a d
    exact Own281.samePhase a d g
  exact ⟨⟨fun e => k e.2.2.2.1,rev⟩,⟨k,fun e => (rev e).2.2.2.1⟩⟩

end Seeker.Raw288
