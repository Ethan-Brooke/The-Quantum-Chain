/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_settling_from_two_adjacent_phases_forces_a_rotation_or_a_reflection
title: Two settled trials suffice to decide the orientation of a relative schedule
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: Two settled trials suffice to decide the orientation of a relative schedule. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_relative_schedules_respect_the_half_turn_and_distinguish_opposite_input_levels

set_option autoImplicit false

namespace Seeker.Orient283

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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem classify (v : List Bool) {d e : Fin 4}
    (zero : play v (held 0) = held d) (oneStep : play v (held 1) = held e) :
    ∃ rev : Bool, ∀ p : Fin 4, play v (held p) = held (motion rev d p) := by
  have ne := separated v (held 0) (held 1) (by decide)
  rw [zero,oneStep] at ne
  have choose : ∀ a b : Fin 4, input a ≠ input b → ∃ rev, b = motion rev a 1 := by
    decide
  obtain ⟨rev,rfl⟩ := choose d e ne
  have base : motion rev d 0 = d := by cases rev <;> simp [motion]
  have half : ∀ r a p, motion r a (p+2) = motion r a p + 2 := by decide
  refine ⟨rev,?_⟩
  intro p
  fin_cases p
  · change play v (held 0) = held (motion rev d 0)
    rw [base]
    exact zero
  · exact oneStep
  · change play v (held (0+2)) = held (motion rev d (0+2))
    rw [half,base]
    exact across v 0 d zero
  · change play v (held (1+2)) = held (motion rev d (1+2))
    rw [half]
    exact across v 1 _ oneStep

theorem returnFour (rev : Bool) (d p : Fin 4) :
    (motion rev d)^[4] p = p := by
  revert rev d p
  decide

theorem orientation (rev : Bool) (d p : Fin 4) :
    (motion rev d (p+1) = motion rev d p + 1 ↔ rev = false) ∧
    (eight (motion rev d (p+1)) 3 = eight (motion rev d p + 1) 3 ↔ rev = false) := by
  revert rev d p
  decide

end Seeker.Orient283
