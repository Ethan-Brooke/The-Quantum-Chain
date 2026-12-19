/-
APF Foundation Ledger — private research, Seeker 289
name: APFSeeker_one_common_extension_after_any_whole_number_of_cycles_restores_the_cleared_profile
title: A fixed extension restores the cleared paid profile after every aligned history including a successful read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 287 and 288 and the original served pair on master da0bafbd.
statement: A fixed extension restores the cleared paid profile after every aligned history including a successful read. Supplied original world. The later responses are offered words. A raw expression is not a paid reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_feedback_form_counts_every_knock_even_when_no_future_can_tell
import Theorems.Thm_APFSeeker_a_successful_read_of_the_partner_drive_is_not_itself_a_carried_distinction
import Theorems.Thm_APFSeeker_every_paid_future_reads_exactly_a_residue_and_whether_motion_started

set_option autoImplicit false

namespace Seeker.Raw289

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
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287 Seeker.Raw288

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r u : Stage} {p q : Fin 4}

theorem arrive (h : served C hr b w s (p,q)) (t : List Bool) (e : knocks t % 4 = 0) :
    served C hr b ((w.append clearW).append (history true t)) (doneAt true t (cleared s))
      (p,target (occurs t) (target false q)) := by
  have k := (armedRun h true t).1
  have a : (⟨knocks t % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := Fin.ext e
  rw [clearedPair,a,add_zero] at k
  exact k

theorem reuse (q : Fin 4) (c : Bool) :
    target true (target c (target false q)) = target true (target false q) := by
  revert c q
  decide +kernel

theorem finishRun {v : LocalWord} {z : Room} (h : served C hr b w s (p,q)) (c : Bool)
    (r : served C hr b v z (p,target c (target false q))) (g : z.1 = (cleared s).1) :
    let l := v.append finishW
    let x := finishAt z
    served C hr b l x (p,target false q) ∧
    joined C hr b (w.append clearW) l (cleared s) x ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,l.append positive⟩ := by
  have m := loopRead r
  rw [reuse] at m
  have u := closeRun m
  have j := (partnerFinish false q).2.1
  rw [(turnsBack _ j).2,Word.append_assoc v,Word.append_assoc v] at u
  exact ⟨u,Own281.samePhase (arm h) u ((finishDepth z).2.trans g).symm,
    fun k => Bool.false_ne_true (j.symm.trans ((feedbackRead u).1.mp k))⟩

theorem useAndReturn (h : served C hr b w s (p,q)) (t : List Bool)
    (e : knocks t % 4 = 0) (d : occurs t = true) :
    let v := ((w.append clearW).append (history true t)).append positive
    let z := doneAt true t (cleared s)
    let y := finishAt z
    served C hr b v z (p,target true (target false q)) ∧
    residual C z ≠ residual C (cleared s) ∧
    served C hr b (v.append finishW) y (p,target false q) ∧
    joined C hr b (w.append clearW) (v.append finishW) (cleared s) y ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,(v.append finishW).append positive⟩ := by
  have r := arrive h t e
  rw [d] at r
  have j := (partnerFinish true (target false q)).2.1
  have u : served C hr b (((w.append clearW).append (history true t)).append positive)
      (doneAt true t (cleared s)) (p,target true (target false q)) :=
    ⟨(feedbackRead r).2.1 j,r.2⟩
  refine ⟨u,?_,finishRun h true u (identicalSource _ true t).2⟩
  intro a
  have f := congrArg (fun k : Pair => input k.2) (Frame194.recover u (arm h) a)
  exact Bool.false_ne_true ((partnerFinish false q).2.1.symm.trans (f.symm.trans j))

end Seeker.Raw289
