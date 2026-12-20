/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeeker_the_two_ordered_tests_run_on_one_served_receiver_and_restore_its_readings
title: The two ordered tests run on one served receiver and restore its readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: The two ordered tests run on one served receiver and restore its readings. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_contact_restores_the_held_pair_and_the_original_paid_future

set_option autoImplicit false

namespace Seeker.Reference292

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem finalIff (h : served C hr b w s a) :
    (ready C b (runBoth w) ↔ firstB a = true ∧ secondB a = true) ∧
    (ready C b (runBoth w) →
      served C hr b (runBoth w) (finish s) a ∧
      Withdraw191.joined C hr b w (runBoth w) s (finish s)) := by
  have t := stamp h
  have pass (ok : ready C b (runBoth w)) : firstB a = true ∧ secondB a = true := by
    have ex := ok.1
    obtain ⟨z,hz⟩ := ex
    obtain ⟨y,hy,_⟩ := (executes_append step (checkAB w) (pulse true) _ z).mp hz
    obtain ⟨v,hv,_⟩ := (executes_append step (checkA w) (readCell (site 1)) _ y).mp hy
    have fit := h.1.2.1.2
    change calibration gTwo (charge w) ≤ cap C gTwo at fit
    rw [h.1.2.2.2.1] at fit
    have e : ready C b (checkA w) := by
      refine ⟨⟨v,hv⟩,?_⟩
      change calibration gTwo (charge (checkA w)) ≤ cap C gTwo
      rwa [t.2.2.2]
    have u := t.2.1.mp e
    have k := (Cells151.completeRead C hr b _ _ (t.2.2.1 u) (site 1)).2.2
    apply (serial h).1.mp
    refine ⟨⟨y,hy⟩,?_⟩
    change calibration gTwo (charge ((checkA w).append (readCell (site 1)))) ≤ cap C gTwo
    rwa [k]
  exact ⟨⟨pass,fun f => (reset h ((serial h).2 f)).1.1.2.1⟩,
    fun ok => reset h ((serial h).2 (pass ok))⟩

theorem oneTrial (h : served C hr b w s a) (rec : Rc → Bool) (k : Fin 3) :
    (ready C b (runBoth w) ↔
      accepts rec k true (asOne s) ∧ APFTwoG.MarkWorld.InClass k (rec,asOne s) (secondQ k)) ∧
    (ready C b (runBoth w) →
      Complete C hr b (w.append (pulse false)) (flags s) ∧
      Complete C hr b (checkA w) (flags s) ∧
      Complete C hr b (checkAB w) (flags s) ∧
      served C hr b (runBoth w) (finish s) a ∧
      Withdraw191.joined C hr b w (runBoth w) s (finish s)) := by
  obtain ⟨l,r⟩ := twoQuestions h.2.2 rec k
  rw [l,r]
  refine ⟨(finalIff h).1,fun ok => ?_⟩
  have e := (finalIff h).1.mp ok
  exact ⟨(stamp h).1,(stamp h).2.2.1 e.1,(serial h).2 e,(finalIff h).2 ok⟩

end Seeker.Reference292
