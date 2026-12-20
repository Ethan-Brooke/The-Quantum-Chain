/-
APF Foundation Ledger — private research, Seeker 281
name: APFSeeker_the_original_two_orders_can_each_be_settled_by_one_knock_and_undone_by_three_but_neither_has_a_raw_reverse
title: Each order has a one knock return and a three knock undo on the paid histories but no all raw reverse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 280 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: Each order has a one knock return and a three knock undo on the paid histories but no all raw reverse. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_eight_repetitions_of_every_run_restore_the_two_held_phases_and_the_entire_paid_future
import Theorems.Thm_APFSeeker_every_installed_reverse_fixes_both_original_feedback_forms_even_when_the_forward_word_is_charged

set_option autoImplicit false

namespace Seeker.Own281

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}

theorem four {a : Pair} (h : served C hr b u x a) (k : Fin 2) :
    let w := (((u.append (nativeWord k)).append (nativeWord k)).append (nativeWord k)).append
      (nativeWord k)
    let z := after k (after k (after k (after k x)))
    served C hr b w z a ∧ joined C hr b u w x z := by
  have rt : ∀ p : Fin 4, p+1+1+1+1 = p := by decide
  rcases (show k = 0 ∨ k = 1 by revert k; decide) with rfl|rfl
  · have p := firstPaid (firstPaid (firstPaid (firstPaid h)))
    change served C hr b _ _ (a.1+1+1+1+1,a.2) at p
    rw [rt] at p
    exact ⟨p,samePhase h p rfl⟩
  · have p := secondPaid (secondPaid (secondPaid (secondPaid h)))
    change served C hr b _ _ (a.1,a.2+1+1+1+1) at p
    rw [rt] at p
    exact ⟨p,samePhase h p rfl⟩

theorem returns (d : Distinction C hr b u v x y) :
    let l := u.append (nativeWord 1)
    let r := v.append (nativeWord 0)
    served C hr b l (after 1 x) (0,0) ∧ served C hr b r (after 0 y) (0,0) ∧
    joined C hr b l r (after 1 x) (after 0 y) ∧
    (∀ q : LocalWord, ¬IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w k => k ∈ resource g w) step (nativeWord 1) q) ∧
    (∀ q : LocalWord, ¬IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w k => k ∈ resource g w) step (nativeWord 0) q) := by
  have l : served C hr b (u.append (nativeWord 1)) (after 1 x) (0,0) := secondPaid d.1
  have r : served C hr b (v.append (nativeWord 0)) (after 0 y) (0,0) := firstPaid d.2.1
  exact ⟨l,r,Raw280.equalAtZero l r d.2.2.1,
    fun q => noRaw d l _ q (Or.inl (Knock132.nativeRuns 1 x)),
    fun q => noRaw d r _ q (Or.inr (Knock132.nativeRuns 0 y))⟩

theorem literal {w : LocalWord} {z : Room} (d : Distinction C hr b u v x y)
    (h : served C hr b w z (0,0)) (e : source x = z) (f : source y = z) :
    Executes step resetWord x z ∧ Executes step resetWord y z ∧
    ∀ q : LocalWord, ¬IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g p k => k ∈ resource g p) step resetWord q := by
  have left : Executes step resetWord x z := e ▸ Source279.runs x
  have right : Executes step resetWord y z := f ▸ Source279.runs y
  exact ⟨left,right,fun q => noRaw d h _ q (Or.inl left)⟩

end Seeker.Own281
