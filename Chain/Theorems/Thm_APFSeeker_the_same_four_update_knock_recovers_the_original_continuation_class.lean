/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_the_same_four_update_knock_recovers_the_original_continuation_class
title: One ordinary knock recovers each original continuation class
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The short pulse is followed by one feedback and four uninterrupted updates of the original ring. No phase-dependent repair or oracle is supplied.
statement: From either low phase the interrupted and clean starts reach the same next held reading and have the identical B01 class and whole-prefix admission function.
-/
import Theorems.Thm_APFSeeker_one_sustained_drive_can_be_withdrawn_at_any_update_on_the_original_trial
import Theorems.Thm_APFSeeker_equal_ring_endings_on_the_served_trial_agree_for_every_paid_continuation

set_option autoImplicit false

namespace Seeker.Withdraw191

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)

open APFSib.EightMarks (Net HalfTurn inputAt e4Net valueOf)

open Seeker.Origin188 (probeAt prefixAt result commands inspect)
open Seeker.Source190 (predict ordinary drawing possible Row)


theorem otherCut (s : Room) (k : ℕ) :
    context89 (cut 0 s k).2 1 = context89 s.2 1 := by
  induction k with
  | zero =>
    exact congrArg APFMark.Inside.readsCell
      (the_first_feed_back_runs_the_first_part_and_leaves_the_second s.2).2
  | succ k ih => exact (Profile186.other (cut 0 s k) 0 1 (by decide)).trans ih

theorem highCut (s : Room) (x : Gates) (h : context89 s.2 0 = (false,x)) :
    context89 (cut 0 s 4).2 0 = (true,run x [1,1,1,1]) := by
  simp only [cut,Split150.tickReading,Split150.feedbackReading,h]
  rfl

theorem resume (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true)
    (p : Fin 4) (low : p = 0 ∨ p = 2) (hp : atPhase 0 s p) :
    let z := result s (pulse 2)
    let v := w.append (commands (pulse 2))
    let high := Erase151.bare 0 4
    Complete C hr b v z ∧ atPhase 0 (cut 0 z 4) (p+1) ∧
    atPhase 0 (cut 0 s 4) (p+1) ∧
    joined C hr b (v.append high) (w.append high) (cut 0 z 4) (cut 0 s 4) := by
  have start : context89 s.2 0 = (false,eight p) := by
    rcases low with rfl | rfl <;> exact hp
  obtain ⟨a,l,x,g,r,o⟩ := Origin188.extend C hr b w s _ (pulse 2) done lit start
  let z := result s (pulse 2)
  have a' := (cutPaid C hr b _ z 4 a l).1
  have d := (cutPaid C hr b w s 4 done lit).1
  have q : (true,run (run (eight p) (pulse 2)) [1,1,1,1]) =
      (input (p+1),eight (p+1)) := by
    rcases low with rfl | rfl <;> decide +kernel
  have q' : (true,run (eight p) [1,1,1,1]) = (input (p+1),eight (p+1)) := by
    rcases low with rfl | rfl <;> decide +kernel
  have u := (highCut z _ x).trans q
  have v := (highCut s _ start).trans q'
  refine ⟨a,u,v,sameFuture C hr b _ _ _ _ a' d ?_⟩
  have both : ∀ k, context89 (cut 0 z 4).2 k = context89 (cut 0 s 4).2 k := by
    intro k
    fin_cases k
    · exact u.trans v.symm
    · exact (otherCut z 4).trans (o.trans (otherCut s 4).symm)
  apply Quot.sound
  apply ReturnTest.agree_gives_same_profile
  exact ⟨(Trace150.cutGrid 0 z 4).trans (g.trans (Trace150.cutGrid 0 s 4).symm),
    fun i => congrArg value (congrFun ((Trace150.cutListed 0 z 4).trans
      (r.trans (Trace150.cutListed 0 s 4).symm)) i),Profile186.cells _ _ both⟩

end Seeker.Withdraw191
