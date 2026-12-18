/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_two_early_separations_and_two_rests_force_gate_zero_and_the_forward_cycle
title: The two surviving actions are the forward rotations by zero and two, with the first gate transported
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The two surviving actions are the forward rotations by zero and two, with the first gate transported. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_relative_drive_that_keeps_the_four_pairs_apart_lies_in_the_three_start_table

set_option autoImplicit false

namespace Seeker.Response284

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

theorem closing (r : Three) (n : ℕ) (k : live r n)
    (a : atRest r.1 = true) (b : atRest r.2.1 = true) :
    (r.1 = held 0 ∧ r.2.1 = held 1 ∧ r.2.2.2 0 = false ∧ n ≤ 2) ∨
    (r.1 = held 2 ∧ r.2.1 = held 3 ∧ r.2.2.2 0 = true ∧ n = 8) := by
  obtain ⟨d,i,rfl,rfl⟩ := k
  have e := terminals d i
  rw [finalTest] at e
  simp only [a,b,Bool.true_and,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq] at e
  obtain ⟨rfl,h⟩ := e
  rcases h with ((rfl|rfl)|rfl)|rfl
  · exact Or.inl ⟨congrArg Prod.fst beginRow.symm,by
      exact congrArg (fun t : Three => t.2.1) beginRow.symm,rfl,by decide⟩
  · left
    exact ⟨Prod.ext rfl (by funext i; fin_cases i <;> rfl),
      Prod.ext rfl (by funext i; fin_cases i <;> rfl),rfl,by decide⟩
  · left
    exact ⟨Prod.ext rfl (by funext i; fin_cases i <;> rfl),
      Prod.ext rfl (by funext i; fin_cases i <;> rfl),rfl,by decide⟩
  · right
    exact ⟨Prod.ext rfl (by funext i; fin_cases i <;> rfl),
      Prod.ext rfl (by funext i; fin_cases i <;> rfl),rfl,rfl⟩

theorem forward (v : List Bool) (k : separate (drive v starts))
    (a : atRest (play v (held 0)) = true) (b : atRest (play v (held 1)) = true) :
    ∃ d : Fin 4, ((d = 0 ∧ updates v ≤ 2) ∨ (d = 2 ∧ updates v = 8)) ∧
      (∀ p, play v (held p) = held (p+d)) ∧
      (play v earlyStage).2 0 = (play withdraw (play v (held 1))).2 0 := by
  have e := closing _ _ (table v k).1 a b
  change (play v (held 0) = held 0 ∧ play v (held 1) = held 1 ∧
      (play v earlyStage).2 0 = false ∧ updates v ≤ 2) ∨
    (play v (held 0) = held 2 ∧ play v (held 1) = held 3 ∧
      (play v earlyStage).2 0 = true ∧ updates v = 8) at e
  rcases e with ⟨x,y,z,t⟩|⟨x,y,z,t⟩
  · refine ⟨0,Or.inl ⟨rfl,t⟩,?_,?_⟩
    · intro p
      fin_cases p
      · exact x
      · exact y
      · exact across v 0 0 x
      · exact across v 1 1 y
    · rw [y,z]; rfl
  · refine ⟨2,Or.inr ⟨rfl,t⟩,?_,?_⟩
    · intro p
      fin_cases p
      · exact x
      · exact y
      · exact across v 0 2 x
      · exact across v 1 3 y
    · rw [y,z]; rfl

end Seeker.Response284
