/-
APF Foundation Ledger — private research, Seeker 289
name: APFSeeker_one_more_monitored_knock_loses_which_interval_moved_with_the_same_contact_still_enabled
title: The first new monitored knock merges previously distinguishable paid futures and leaves different raw depths
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 287 and 288 and the original served pair on master da0bafbd.
statement: The first new monitored knock merges previously distinguishable paid futures and leaves different raw depths. Supplied original world. The later responses are offered words. A raw expression is not a paid reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_common_extension_after_any_whole_number_of_cycles_restores_the_cleared_profile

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

theorem motionless (h : served C hr b w s (p,q)) :
    served C hr b ((w.append clearW).append (history true quiet16))
      (doneAt true quiet16 (cleared s)) (p,target false q) := by
  have a := arrive h quiet16 rfl
  have f : ∀ i, target (occurs quiet16) (target false i) = target false i := by decide +kernel
  rw [f] at a
  exact a

theorem saturated (q : Fin 4) :
    target true (target true q) = target true q := by
  revert q
  decide +kernel

theorem oneLater {v : LocalWord} {z : Room} (h : served C hr b w s (p,q))
    (r : served C hr b v z (p,target true q)) (g : s.1 = z.1) :
    joined C hr b (w.append (blockW true true)) (v.append (blockW true true))
      (blockEnd true s true) (blockEnd true z true) := by
  have i := blockRun h true true
  have j := blockRun r true true
  have f (u : Fin 4) : nextPair true p u true = (p+1,target true u) := by
    rw [nextPair,if_pos rfl,Bool.or_true]
  rw [f] at i
  rw [f,saturated] at j
  have k (x : Room) : (blockEnd true x true).1 = x.1 := (identicalSource x true [true]).2
  exact Own281.samePhase i j ((k s).trans (g.trans (k z).symm))

theorem depthGap (u t : List Bool) (x : Room) (g : knocks u + 4 = knocks t) :
    rawDepth (doneAt true u x) + 4 = rawDepth (doneAt true t x) ∧
    rawDepth (blockEnd true (doneAt true u x) true) + 4 =
      rawDepth (blockEnd true (doneAt true t x) true) ∧
    rawDepth (finishAt (doneAt true u x)) + 4 = rawDepth (finishAt (doneAt true t x)) := by
  have f := (finishDepth (doneAt true u x)).1
  have j := (finishDepth (doneAt true t x)).1
  rw [f,j,levelOne,levelOne,fullDepth,fullDepth,← g,if_pos rfl]
  omega

theorem window (h : served C hr b w s (p,q)) :
    let x := cleared s
    let l := w.append clearW
    let u := l.append (history true quiet16)
    let v := (l.append (history true loop4)).append positive
    let y := doneAt true quiet16 x
    let z := doneAt true loop4 x
    served C hr b u y (p,target false q) ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,u.append positive⟩ ∧
    served C hr b v z (p,target true (target false q)) ∧
    residual C y ≠ residual C z ∧
    joined C hr b (u.append (blockW true true)) (v.append (blockW true true))
      (blockEnd true y true) (blockEnd true z true) ∧
    rawDepth (blockEnd true y true) + 4 = rawDepth (blockEnd true z true) := by
  have a := motionless h
  have d := loopRead (arm h)
  have f := (identicalSource (cleared s) true quiet16).2.trans
    (identicalSource (cleared s) true loop4).2.symm
  have lo := (partnerFinish false q).2.1
  refine ⟨a,fun k => Bool.false_ne_true (lo.symm.trans ((feedbackRead a).1.mp k)),
    d,?_,oneLater a d f,(depthGap quiet16 loop4 (cleared s) rfl).2.1⟩
  exact fun k => opposite h h loop4 quiet16 true rfl rfl k.symm

end Seeker.Raw289
