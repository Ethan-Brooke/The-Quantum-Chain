/-
APF Foundation Ledger — private research, Seeker 287
name: APFSeeker_one_original_trial_supplies_all_phase_controls_and_one_common_test_of_the_motion
title: Original service and all sixteen held starts support the same read of any of the four updates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 285 and 286 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Original service and all sixteen held starts support the same read of any of the four updates. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_source_form_does_not_fix_the_partner_and_one_shared_start_reaches_every_phase_pair
import Theorems.Thm_APFSeeker_the_same_paid_sign_records_motion_at_the_cost_of_one_old_partner_distinction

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

theorem control (h : served C hr b w s (1,1)) (i j : Fin 4) :
    ∃ (u : LocalWord) (z : Room),
      let a := w.append u
      served C hr b a z (i,j) ∧ z.1 = s.1 ∧
      APFMark.Inside.firstOf (result (place z 0)).2 = APFMark.Inside.firstOf (after 0 z).2 ∧
      ∀ k : Fin 4,
      let l := (path a k).append observe
      let x := result (place z k)
      let state := (i+1,target (decide (k ≠ 3)) j)
      atCut C hr b (path a k) (place z k) (sample i k) (held j) ∧
      served C hr b l x state ∧
      (InClass C gTwo (launch b) ⟨gTwo,l.append positive⟩ ↔ k ≠ 3) ∧
      (k ≠ 3 → served C hr b (l.append positive) x state) ∧
      charge (l.append positive) = keys := by
  obtain ⟨u,z,e,g⟩ := allStarts h i j
  refine ⟨u,z,e,g,atFirst z,?_⟩
  intro k
  have f := report e k
  exact ⟨reach e k,f.1,f.2.2.2⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let w := (((startLeg 0 0).append resetWord).append (laps101 n)).append both
    let s := next (room101 n (source home))
    served C hr b w s (1,1) ∧
    served C hr b (w.append (nativeWord 1)) (after 1 s) (1,2) ∧
    APFMark.Inside.firstOf (after 1 s).2 = APFMark.Inside.firstOf s.2 ∧
    residual C (after 1 s) ≠ residual C s ∧
    ∀ i j : Fin 4, ∃ (u : LocalWord) (z : Room),
      let a := w.append u
      served C hr b a z (i,j) ∧ z.1 = s.1 ∧
      APFMark.Inside.firstOf (result (place z 0)).2 = APFMark.Inside.firstOf (after 0 z).2 ∧
      ∀ k : Fin 4,
      let l := (path a k).append observe
      let x := result (place z k)
      let state := (i+1,target (decide (k ≠ 3)) j)
      atCut C hr b (path a k) (place z k) (sample i k) (held j) ∧
      served C hr b l x state ∧
      (InClass C gTwo (launch b) ⟨gTwo,l.append positive⟩ ↔ k ≠ 3) ∧
      (k ≠ 3 → served C hr b (l.append positive) x state) ∧
      charge (l.append positive) = keys := by
  obtain ⟨o,h,_⟩ := Response284.named C hc hr b n
  obtain ⟨e,_,r,_,f⟩ := freePartner h
  exact ⟨o,h,e,r,f,control h⟩

end Seeker.Raw287
