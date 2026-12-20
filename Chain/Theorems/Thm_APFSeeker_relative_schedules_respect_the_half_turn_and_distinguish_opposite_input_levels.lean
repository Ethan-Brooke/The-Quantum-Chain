/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_relative_schedules_respect_the_half_turn_and_distinguish_opposite_input_levels
title: Half-turn symmetry of every interrupted schedule and preservation of opposite input levels
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: Half-turn symmetry of every interrupted schedule and preservation of opposite input levels. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_RelativeSignTurnsAndGateUpdatesWithoutChangingTheOrderOfTheTwoOutputs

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

theorem mateTwice (i : Fin 8) : mate (mate i) = i := by
  fin_cases i <;> rfl

theorem heldTwin (p : Fin 4) : twin (held p) = held (p+2) := by
  fin_cases p <;> apply Prod.ext
  all_goals first | rfl | (funext i; fin_cases i <;> rfl)

theorem gateTwin (a : Bool) (x : Fin 8 → Bool) (i : Fin 8) :
    eightStep a (fun j => x (mate j)) i = eightStep a x (mate i) := by
  fin_cases i <;> first | rfl | exact congrArg Bool.not (Bool.or_comm _ _)

theorem symmetric (v : List Bool) (r : Stage) : play v (twin r) = twin (play v r) := by
  induction v generalizing r with
  | nil => rfl
  | cons c v ih =>
    have e : command c (twin r) = twin (command c r) := by
      cases c
      · exact Prod.ext rfl (funext (gateTwin r.1 r.2))
      · rfl
    rw [play,e,ih,play]

theorem separated (v : List Bool) (r s : Stage) (h : r.1 ≠ s.1) :
    (play v r).1 ≠ (play v s).1 := by
  induction v generalizing r s with
  | nil => exact h
  | cons c v ih =>
    rw [play,play]
    apply ih
    cases c
    · exact h
    · intro e
      change (!r.1) = (!s.1) at e
      apply h
      simpa only [Bool.not_not] using congrArg Bool.not e

theorem across (v : List Bool) (p d : Fin 4) (h : play v (held p) = held d) :
    play v (held (p+2)) = held (d+2) := by
  rw [← heldTwin,symmetric,h,heldTwin]

end Seeker.Orient283
