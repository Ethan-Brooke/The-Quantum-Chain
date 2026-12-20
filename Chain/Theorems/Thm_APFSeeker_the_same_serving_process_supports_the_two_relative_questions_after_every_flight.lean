/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeeker_the_same_serving_process_supports_the_two_relative_questions_after_every_flight
title: The same serving process supports the two relative questions after every flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: The same serving process supports the two relative questions after every flight. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_ordered_tests_run_on_one_served_receiver_and_restore_its_readings
import Theorems.Thm_APFSeeker_the_unchanged_companion_can_serve_as_reference_through_any_number_of_native_turns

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

theorem aligned (i : Fin 4) (h : served C hr b w s (i,3)) :
    (ready C b (runBoth w) ↔ allowed C b w) ∧
    (ready C b (runBoth w) ↔ opens (i,3)) ∧
    (allowed C b w → served C hr b (runBoth w) (finish s) (i,3) ∧
      Withdraw191.joined C hr b w (runBoth w) s (finish s)) := by
  have r := ((finalIff h).1.trans ((onlyThree 3).mpr rfl i))
  have e := r.trans (fixedRead h).1.symm
  exact ⟨e,r,fun ok => (finalIff h).2 (e.mpr ok)⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    ∃ (d : LocalWord) (x : Room),
      let w := (startLeg 0 0).append d
      let v := prepare w
      let z := prepared x
      served C hr b w x (0,0) ∧ served C hr b v z (0,3) ∧ z.1 = home.1 ∧
      Withdraw191.joined C hr b v (walk v 4) z (travel z 4) ∧
      (∀ m rec k p, ¬ ∀ n : ℕ, n < 4 →
        (APFTwoG.MarkWorld.InClass k (rec,asOne (room101 m (travel z n))) p ↔
         allowed C b ((walk v n).append (laps101 m)))) ∧
      ∀ n m : ℕ,
        let i : Fin 4 := ⟨n % 4,Nat.mod_lt _ (by decide)⟩
        let y := room101 m (travel z n)
        let u := (walk v n).append (laps101 m)
        served C hr b u y (i,3) ∧ y.1 = (room101 m z).1 ∧
        context89 y.2 1 = context89 z.2 1 ∧
        Complete C hr b (u.append (pulse false)) (flags y) ∧
        Withdraw191.joined C hr b u ((u.append (pulse false)).append (pulse true)) y (finish y) ∧
        (∀ rec k, ready C b (runBoth u) ↔
          accepts rec k true (asOne y) ∧ APFTwoG.MarkWorld.InClass k (rec,asOne y) (secondQ k)) ∧
        (ready C b (runBoth u) ↔ allowed C b u) ∧
        (ready C b (runBoth u) ↔ opens (i,3)) ∧
        (allowed C b u → served C hr b (runBoth u) (finish y) (i,3) ∧
          Withdraw191.joined C hr b u (runBoth u) y (finish y)) := by
  obtain ⟨orig,d,x,h,e,_⟩ := Way278.named C hc hr b
  have a := (calibrate h).1
  refine ⟨orig,d,x,h,a,e,cycle a,onFour a,fun n m => ?_⟩
  obtain ⟨run,g,l⟩ := laps a n m
  exact ⟨run,g,l,(total run).1,(total run).2.2,fun rec k => (oneTrial run rec k).1,aligned _ run⟩

end Seeker.Reference292
