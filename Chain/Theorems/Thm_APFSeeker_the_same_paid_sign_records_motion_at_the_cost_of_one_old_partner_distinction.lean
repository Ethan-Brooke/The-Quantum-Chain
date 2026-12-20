/-
APF Foundation Ledger — private research, Seeker 287
name: APFSeeker_the_same_paid_sign_records_motion_at_the_cost_of_one_old_partner_distinction
title: The new sign and one old output describe the entire remaining paid distinction at fixed source phase
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 285 and 286 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The new sign and one old output describe the entire remaining paid distinction at fixed source phase. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_second_sign_reports_motion_at_every_phase_without_a_known_partner_start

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

theorem twoAnswers (a : Bool) (i j : Fin 4) :
    target a i = target a j ↔
      (held i).2 (if a then 3 else 7) = (held j).2 (if a then 3 else 7) := by
  revert a i j
  decide +kernel

theorem collapse :
    target true 0 = target true 1 ∧ target true 2 = target true 3 ∧
    target false 0 = target false 3 ∧ target false 1 = target false 2 ∧
    target true 0 ≠ target true 2 ∧ target false 0 ≠ target false 1 := by
  decide +kernel

theorem gridAt (s : Room) (k : Fin 4) : (result (place s k)).1 = s.1 := by
  rw [(literal _).2]
  fin_cases k <;> rfl

theorem price {v : LocalWord} {z : Room} {j : Fin 4}
    (a : served C hr b w s (p,q)) (d : served C hr b v z (p,j))
    (g : s.1 = z.1) (k : Fin 4) :
    let bit : Fin 8 := if k ≠ 3 then 3 else 7
    let l := (path w k).append observe
    let m := (path v k).append observe
    let x := result (place s k)
    let y := result (place z k)
    (residual C x = residual C y ↔ (held q).2 bit = (held j).2 bit) ∧
    (joined C hr b l m x y ↔ (held q).2 bit = (held j).2 bit) := by
  have u := (report a k).1
  have f := (report d k).1
  have back : residual C (result (place s k)) = residual C (result (place z k)) →
      target (decide (k ≠ 3)) q = target (decide (k ≠ 3)) j :=
    fun e => congrArg Prod.snd (Frame194.recover u f e)
  have gd := (gridAt s k).trans (g.trans (gridAt z k).symm)
  have fwd : target (decide (k ≠ 3)) q = target (decide (k ≠ 3)) j →
      joined C hr b ((path w k).append observe) ((path v k).append observe)
        (result (place s k)) (result (place z k)) := by
    intro e
    rw [e] at u
    exact Own281.samePhase u f gd
  have eq := twoAnswers (decide (k ≠ 3)) q j
  simp only [decide_eq_true_eq] at eq
  exact ⟨⟨fun e => eq.mp (back e),fun e => (fwd (eq.mpr e)).2.2.2.1⟩,
    ⟨fun e => eq.mp (back e.2.2.2.1),fun e => fwd (eq.mpr e)⟩⟩

end Seeker.Raw287
