/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_opposite_sign_readings_follow_withdrawal_before_the_fourth_update
title: Opposite readings follow withdrawal before the fourth update
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Use the same high input, closed feedback operation and two low updates. The only changed parameter is the duration of the maintained input.
statement: The first sign is still on at each withdrawal. The two low wait passes the returning test for withdrawal after one or two updates but fails after three. A separate monitored one-update pulse passes the first four checks, then fails the fifth.
-/
import Theorems.Thm_APFSeeker_one_sustained_drive_can_be_withdrawn_at_any_update_on_the_original_trial
import Theorems.Thm_APFSeeker_the_drawn_sign_can_be_checked_at_every_cut_of_one_release
import Theorems.Thm_APFSeeker_the_fourth_low_step_lowers_the_first_sign_without_changing_a_recorded_side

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


theorem duration (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true) (hp : atPhase 0 s 0)
    (t : ℕ) (early : 1 ≤ t ∧ t < 4) :
    let p := releaseAt w t
    let q := p.append (commands (waitLow 2))
    let z := result (off s t) (waitLow 2)
    Complete C hr b (w.append (Erase151.bare 0 t)) (cut 0 s t) ∧
    Complete C hr b p (off s t) ∧ (context89 (off s t).2 0).2 3 = true ∧
    Complete C hr b q z ∧ ((context89 z.2 0).2 3 = true ↔ t ≤ 2) ∧
    charge (q.append inspect) = keys ∧
    (InClass C gTwo (launch b) ⟨gTwo,q.append inspect⟩ ↔ t ≤ 2) ∧
    (t ≤ 2 → Complete C hr b (q.append inspect) z) := by
  obtain ⟨a,d,e,f,g,pay,ok,yes⟩ := release C hr b w s t 2 done lit hp
  have direct : expected 0 t 3 = true ∧ (run (expected 0 t) (waitLow 2) 3 = true ↔ t ≤ 2) := by
    obtain ⟨lo,hi⟩ := early
    interval_cases t <;> decide +kernel
  refine ⟨a,d,?_,f,?_,pay,ok.trans direct.2,fun h => yes (direct.2.mpr h)⟩
  · exact (congrFun (congrArg Prod.snd e) 3).trans direct.1
  · exact (iff_of_eq (congrArg (fun x : Bool × Gates => x.2 3 = true) g)).trans direct.2

theorem monitored (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true) (hp : atPhase 0 s 0) :
    let p := releaseAt w 1
    let q := (observe p 3).append (.single (tick 0))
    (∀ i ≤ 3, Complete C hr b (observe p i) (result s (pulse i))) ∧
    Complete C hr b q (result s (pulse 4)) ∧
    charge (q.append inspect) = keys ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,q.append inspect⟩ := by
  obtain ⟨_,d,e,_⟩ := release C hr b w s 1 0 done lit hp
  have light : ∀ i, value ((off s 1).2.1 i) = true := by
    unfold off
    rw [Trace150.cutListed,Trace150.cutListed]
    exact lit
  have serial (i : ℕ) (hi : i ≤ 3) :
      Complete C hr b (observe (releaseAt w 1) i) (result s (pulse i)) :=
    saw C hr b _ _ _ i d light e (fun j hj => firstFour.1 j (hj.trans hi))
  obtain ⟨go,free,_,low,_⟩ := lowDrop s hp
  have task := (Origin188.extend C hr b w s (eight 0) (pulse 4) done lit hp).1.2.2.1
  have last := addRun C hr b _ _ _ _ (serial 3 le_rfl) go
    (free ▸ Finset.empty_subset keys) task
  obtain ⟨ok,_,pay⟩ := Cells151.completeRead C hr b _ _ last (.inr (j 0 3))
  have dark := (Timed150.rawGate 0 3 _).trans low
  exact ⟨serial,last,pay,fun h => Bool.false_ne_true (dark.symm.trans (ok.mp h))⟩

end Seeker.Withdraw191
