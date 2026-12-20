/-
APF Foundation Ledger — private research, Seeker 287
name: APFSeeker_the_second_sign_reports_motion_at_every_phase_without_a_known_partner_start
title: The same native word leaves a readable result for all four phases of both rings and all four times
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 285 and 286 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The same native word leaves a readable result for all four phases of both rings and all four times. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_outputs_still_show_the_old_phase_at_the_first_update_of_every_turn
import Theorems.Thm_APFSeeker_the_partner_uses_ordinary_updates_while_the_source_finishes_the_original_motion
import Theorems.Thm_APFSeeker_all_four_cuts_of_the_unmodified_source_knock_are_paid_on_every_phase_pair

set_option autoImplicit false

namespace Seeker.Raw287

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
open Seeker.Response284 Seeker.Raw286

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r : Stage} {p q : Fin 4}

theorem feedbackRead (a : served C hr b w s (p,q)) :
    (InClass C gTwo (launch b) ⟨gTwo,w.append positive⟩ ↔ input q = true) ∧
    (input q = true → Complete C hr b (w.append positive) s) ∧
    charge (w.append positive) = keys := by
  have eq : Cells151.bit s (.inr 9) = input q :=
    congrArg Prod.fst (show context89 s.2 1 = held q from a.2.2.2)
  have h := Cells151.completeRead C hr b w s a.1 (.inr 9)
  rw [eq] at h
  exact h

theorem report (h : served C hr b w s (p,q)) (k : Fin 4) :
    let l := (path w k).append observe
    let x := result (place s k)
    let a := decide (k ≠ 3)
    served C hr b l x (p+1,target a q) ∧
    (context89 x.2 1).1 = a ∧
    (context89 x.2 1).2 (if a then 3 else 7) = (context89 s.2 1).2 (if a then 3 else 7) ∧
    (InClass C gTwo (launch b) ⟨gTwo,l.append positive⟩ ↔ k ≠ 3) ∧
    (k ≠ 3 → served C hr b (l.append positive) x (p+1,target a q)) ∧
    charge (l.append positive) = keys := by
  have u := active (reach h k)
  have f := partnerFinish (decide (k ≠ 3)) q
  rw [sourceFinish,(detects p k).1,f.1] at u
  have v := asHeld u
  obtain ⟨ok,yes,c⟩ := feedbackRead v
  rw [f.2.1,decide_eq_true_eq] at ok yes
  have side : context89 s.2 1 = held q := h.2.2.2
  refine ⟨v,?_,?_,ok,fun e => ⟨yes e,v.2⟩,c⟩
  · rw [u.2.2.2]
    exact f.2.1
  · rw [u.2.2.2,side]
    exact f.2.2

theorem distinguishes {v : LocalWord} {z : Room} {i j : Fin 4}
    (a : served C hr b w s (p,q)) (d : served C hr b v z (i,j))
    (k : Fin 4) (e : k ≠ 3) :
    residual C (result (place s k)) ≠ residual C (result (place z 3)) := by
  intro eq
  have n := Frame194.recover (report a k).1 (report d 3).1 eq
  have t := congrArg (fun r : Pair => input r.2) n
  change input (target (decide (k ≠ 3)) q) = input (target (decide ((3 : Fin 4) ≠ 3)) j) at t
  rw [(partnerFinish _ _).2.1,(partnerFinish _ _).2.1,decide_eq_true e] at t
  exact Bool.false_ne_true t.symm

end Seeker.Raw287
