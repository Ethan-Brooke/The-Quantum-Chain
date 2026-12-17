/-
APF Foundation Ledger — private research, Seeker 186
name: APFSeeker_the_full_paid_B01_profile_first_stops_changing_at_update_four
title: The full physical profile and the profile with all three keys spent first settle at four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Pass 185 firstHeld, Trace150, Cells151 and the installed ReturnTest transfer for a shared grid.
statement: At every phase, both profile comparisons agree with the fixed point of the held ring. The next cut is a native update. No settled-readout convention is imposed.
-/
import Theorems.Thm_APFSeeker_the_same_paid_continuation_separates_the_third_and_fourth_B01_classes
import Theorems.Thm_APFSeeker_the_cells_statements_for_matched_circuit_tests

set_option autoImplicit false

namespace Seeker.Profile186
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)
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


open APFMark.Wired
open APFMark.Inside (readsCell)
open Seeker.Cells151 (residual)

/-- The two ring contexts account for all eighteen unlisted marks. -/
theorem cells (x y : Room) (h : ∀ k, context89 x.2 k = context89 y.2 k) :
    ∀ i : Fin 18, value (x.2.2 i) = value (y.2.2 i) := by
  have cover : ∀ i : Fin 18, i = 0 ∨ i = 9 ∨ ∃ k g, i = j k g := by decide +kernel
  intro i
  rcases cover i with rfl | rfl | ⟨k,g,rfl⟩
  · exact congrArg Prod.fst (h 0)
  · exact congrArg Prod.fst (h 1)
  · rw [Timed150.rawGate,Timed150.rawGate,h]

theorem other (x : Room) (k i : Fin 2) (different : i ≠ k) :
    context89 (act (tick k) x).2 i = context89 x.2 i := by
  fin_cases k <;> fin_cases i
  · exact False.elim (different rfl)
  · exact congrArg readsCell (a_step_of_the_first_ring_runs_the_first_part_and_leaves_the_second x.2).2
  · exact congrArg readsCell (a_step_of_the_second_ring_runs_the_second_part_and_leaves_the_first x.2).2
  · exact False.elim (different rfl)

/-- The cost of an arbitrary future word uses exactly the same union on the two sides. -/
theorem toSpent (C : NNReal) (x y : Room) (e : cls C x = cls C y) :
    residual C x = residual C y := by
  funext u
  apply propext
  rw [Cells151.residualIff,Cells151.residualIff,← reads,← reads C y,e]

theorem heldToClass (C : NNReal) (k : Fin 2) (s : Room) (t : ℕ) (ok : resting k s t) :
    cls C (cut k s t) = cls C (cut k s (t+1)) := by
  have contexts : ∀ i, context89 (cut k s (t+1)).2 i = context89 (cut k s t).2 i := by
    intro i
    by_cases hi : i = k
    · subst i
      rw [Trace150.cut,Split150.tickReading]
      exact Prod.ext rfl ok
    · exact other _ k i hi
  apply Quot.sound
  apply ReturnTest.agree_gives_same_profile
  refine ⟨(Trace150.cutGrid k s t).trans (Trace150.cutGrid k s (t+1)).symm,?_,?_⟩
  · intro i
    rw [Trace150.cutListed,Trace150.cutListed]
  · exact fun i => (cells _ _ contexts i).symm

theorem spentToHeld (C : NNReal) (k : Fin 2) (s : Room) (t : ℕ)
    (fit : calibration gTwo keys ≤ cap C gTwo)
    (eq : residual C (cut k s t) = residual C (cut k s (t+1))) :
    resting k s t := by
  have equal := (Cells151.allValues C _ _ fit eq).2
  have same : (context89 (cut k s (t+1)).2 k).2 = (context89 (cut k s t).2 k).2 := by
    funext g
    rw [← Timed150.rawGate,← Timed150.rawGate]
    exact (equal (j k g)).symm
  rw [Trace150.cut,Split150.tickReading] at same
  exact same

theorem clock (C : NNReal) (k : Fin 2) (s : Room) (p : Phase) (hp : atPhase k s p)
    (fit : calibration gTwo keys ≤ cap C gTwo) (t : ℕ) :
    (cls C (cut k s t) = cls C (cut k s (t+1)) ↔ 4 ≤ t) ∧
    (residual C (cut k s t) = residual C (cut k s (t+1)) ↔ 4 ≤ t) := by
  have last := firstHeld k s p hp t
  have back := fun e => last.mp (spentToHeld C k s t fit e)
  have forth := fun h => heldToClass C k s t (last.mpr h)
  exact ⟨⟨fun e => back (toSpent C _ _ e),forth⟩,⟨back,fun h => toSpent C _ _ (forth h)⟩⟩

end Seeker.Profile186
