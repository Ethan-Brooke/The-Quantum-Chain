/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_the_switch_executes_in_the_original_budget_and_its_repeat_restores_every_paid_future
title: The switch executes in the original budget and its repeat restores every paid future
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: The switch executes in the original budget and its repeat restores every paid future. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_existing_switch_interchanges_two_headings_and_fixes_the_other_ring
import Theorems.Thm_APFSeeker_a_first_ring_change_respects_the_joint_sign_exactly_when_it_respects_opposites

set_option autoImplicit false

namespace Seeker.Switch295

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
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem paid (h : served C hr b w s a) :
    served C hr b (w.append Fiber220.pulse) (changed s) (leftOnly perm a) := by
  have lit : ∀ i, value ((changed s).2.1 i) = true := by
    change ∀ i, value ((Fiber220.change s.2).1 i) = true
    rw [Fiber220.listed]
    exact h.2.1
  have tiny : charge Fiber220.pulse ⊆ keys := by
    rw [Fiber220.free]
    exact Finset.empty_subset keys
  exact ⟨addRun C hr b _ _ _ _ h.1 (Fiber220.executes s) tiny
    (Series150.keepsTask C hr s _ rfl lit h.1.2.2.1),lit,action h⟩

theorem undo (h : served C hr b w s a) :
    let v := (w.append Fiber220.pulse).append Fiber220.pulse
    let t := changed (changed s)
    served C hr b v t a ∧ Withdraw191.joined C hr b w v s t := by
  have z := paid (paid h)
  rw [lossless] at z
  exact ⟨z,coincide h z rfl⟩

theorem actual {v : LocalWord} {x : Room} (h : served C hr b w s a)
    (k : served C hr b v x (jPhase (jPhase a))) (p q : V3) :
    (Track294.joint a = Track294.joint (jPhase (jPhase a)) ∧
      matrixOf (asOne s) = matrixOf (asOne x)) ∧
    ¬ (Track294.joint (leftOnly perm a) = Track294.joint (leftOnly perm (jPhase (jPhase a))) ∧
      matrixOf (asOne (changed s)) = matrixOf (asOne (changed x))) := by
  rw [← Track294.actualView h.2.2 k.2.2 p q,← Track294.actualView (action h) (action k) p q]
  exact ⟨(Track294.viewIff _ _).mpr (.inr rfl),breaks a⟩

end Seeker.Switch295
