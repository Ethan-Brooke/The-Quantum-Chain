/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_the_sign_reports_whether_any_turn_has_occurred_in_every_finite_history
title: One clear prefix works for every input phase and every finite list of idle updates and knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: One clear prefix works for every input phase and every finite list of idle updates and knocks. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_original_feedback_and_four_identical_beats_complete_each_source_knock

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

theorem run (a : Bool) (t : List Bool) (h : served C hr b w s (p,q)) :
    served C hr b (w.append (history a t)) (doneAt a t s) (positions a t (p,q)) := by
  induction t generalizing w s p q with
  | nil => simpa only [history,Word.append_nil,doneAt,positions] using h
  | cons c t ih =>
    have m := blockRun h a c
    rw [history,← Word.append_assoc,doneAt,positions]
    exact ih (p := (nextPair a p q c).1) (q := (nextPair a p q c).2) m

theorem nextBit (p q : Fin 4) (a c : Bool) :
    input (nextPair a p q c).2 = (input q || (a && c)) := by
  cases c
  · simp [nextPair]
  · simpa only [nextPair,if_true,Bool.and_true] using (partnerFinish (input q || a) q).2.1

theorem response (a : Bool) (t : List Bool) (x : Pair) :
    input (positions a t x).2 = (input x.2 || (a && occurs t)) := by
  induction t generalizing x with
  | nil => simp [positions,occurs]
  | cons c t ih =>
    rw [positions,ih,nextBit,occurs]
    cases a <;> cases c <;> simp

theorem armedRun (h : served C hr b w s (p,q)) (a : Bool) (t : List Bool) :
    let l := (w.append clearW).append (history a t)
    let x := doneAt a t (cleared s)
    let j := positions a t (p,target false q)
    served C hr b l x j ∧ (context89 x.2 1).1 = (a && occurs t) ∧
    (InClass C gTwo (launch b) ⟨gTwo,l.append positive⟩ ↔ a = true ∧ occurs t = true) ∧
    (a = true → occurs t = true → served C hr b (l.append positive) x j) ∧
    charge (l.append positive) = keys := by
  have r := run a t (arm h)
  have e := response a t (p,target false q)
  change _ = (input (target false q) || _) at e
  rw [(partnerFinish false q).2.1,Bool.false_or] at e
  obtain ⟨ok,yes,c⟩ := feedbackRead (p := (positions a t (p,target false q)).1)
    (q := (positions a t (p,target false q)).2) r
  rw [e,Bool.and_eq_true] at ok yes
  exact ⟨r,(congrArg Prod.fst r.2.2.2).trans e,ok,fun i j => ⟨yes ⟨i,j⟩,r.2⟩,c⟩

end Seeker.Raw288
