/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeeker_the_actual_home_trial_aligns_without_a_supplied_phase_and_can_move_off_again
title: The actual home trial aligns without a supplied phase and can move off again
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: The actual home trial aligns without a supplied phase and can move off again. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_three_identical_blocks_align_every_held_companion_and_hold_it_there
import Theorems.Thm_APFSeeker_the_agreement_of_both_tests_through_one_cycle_characterizes_the_initial_marks

set_option autoImplicit false

namespace Seeker.Home293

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
open Seeker.Reference292

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

/-- The successful gate read feeds the extended history. The next uncompensated
    knock is a positive control with the same complete family and resource. -/
theorem calibrated (h : served C hr b w s a) :
    let q := inspect (again w 3)
    let y := reached s 3
    served C hr b (again w 3) y (a.1,3) ∧
    served C hr b q y (a.1,3) ∧ fits C b q ∧
    y.1 = s.1 ∧ context89 y.2 0 = context89 s.2 0 ∧
    served C hr b (q.append (nativeWord 1)) (after 1 y) (a.1,0) ∧
    ¬ fits C b (q.append (nativeWord 1)) ∧
    ¬ ready C b (inspect (q.append (nativeWord 1))) := by
  obtain ⟨v,g,f⟩ := fromAny h 0
  have p := (observe v).2.1 rfl
  have t := secondPaid p
  exact ⟨v,p,(fitIff p).mpr rfl,g,f,t,
    fun e => (by decide : (0 : Fin 4) ≠ 3) ((fitIff t).mp e),
    fun e => (by decide : (0 : Fin 4) ≠ 3) ((observe t).1.mp e)⟩

theorem downstream (h : served C hr b w s a) (n m : ℕ) :
    let q := (walk (inspect (again w 3)) n).append (laps101 m)
    let y := room101 m (travel (reached s 3) n)
    let d : Pair := (a.1+⟨n % 4,Nat.mod_lt _ (by decide)⟩,3)
    served C hr b q y d ∧ (ready C b (runBoth q) ↔ allowed C b q) ∧
    (allowed C b q → served C hr b (runBoth q) (finish y) d ∧
      Withdraw191.joined C hr b q (runBoth q) y (finish y)) := by
  have t := Way278.flyPaid (tour (calibrated h).2.1 n).1 m
  exact ⟨t,(aligned _ t).1,(aligned _ t).2.2⟩

theorem namedTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, ∀ b : Bool, HeldGrid138.OriginalRun C hr b 0 ∧
      served C hr b (startLeg 0 0) home a ∧
      (fits C b (startLeg 0 0) ↔ raw Pair083.named83) ∧
      let q := inspect (again (startLeg 0 0) 3)
      let y := reached home 3
      served C hr b q y (a.1,3) ∧ fits C b q ∧
      served C hr b (q.append (nativeWord 1)) (after 1 y) (a.1,0) ∧
      ¬ fits C b (q.append (nativeWord 1)) := by
  obtain ⟨a,h⟩ := originalPair C hc hr
  refine ⟨a,fun b => ?_⟩
  obtain ⟨run,d⟩ := h b
  obtain ⟨_,p,yes,_,_,r,no,_⟩ := calibrated d
  exact ⟨run,d,(fitHome d).1,p,yes,r,no⟩

end Seeker.Home293
