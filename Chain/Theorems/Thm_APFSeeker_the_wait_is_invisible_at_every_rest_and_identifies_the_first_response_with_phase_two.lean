/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_the_wait_is_invisible_at_every_rest_and_identifies_the_first_response_with_phase_two
title: The same unaltered ring drive returns the four rests and already settles both first responses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The same unaltered ring drive returns the four rests and already settles both first responses. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_AFixedWaitAndInterruptedReturnAtTheFirstLowResponse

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

theorem stutter (p : Fin 4) : play waitThree (held p) = held p := by
  have e : command false (held p) = held p := by
    fin_cases p <;> apply Prod.ext
    all_goals first | rfl | (funext i; fin_cases i <;> rfl)
  change command false (command false (command false (held p))) = _
  rw [e,e,e]

theorem settleFirst : play waitThree earlyStage = held 2 ∧
    play waitThree afterLow = held 0 := by
  constructor <;> apply Prod.ext
  all_goals first | rfl | (funext i; fin_cases i <;> rfl)

theorem delay (x : Stage) :
    play back x = play relative (play waitThree x) := rfl

theorem reenter (p : Fin 4) : play back (held p) = held (-p) := by
  rw [delay,stutter,relativeMotion]

theorem merge : play back earlyStage = held 2 ∧ play back afterLow = held 0 := by
  rw [delay,delay,settleFirst.1,settleFirst.2,relativeMotion,relativeMotion]
  exact ⟨rfl,rfl⟩

theorem readings :
    (play back earlyStage).2 0 = false ∧
    (play withdraw (play back (held 1))).2 0 = true ∧
    play back earlyStage = play back (held 2) ∧
    (play back earlyStage).2 0 ≠ (play back afterLow).2 0 := by
  rw [reenter,reenter,merge.1,merge.2]
  exact ⟨rfl,rfl,rfl,by decide⟩

theorem firstInput : earlyStage.2 0 = false ∧ afterLow.2 0 = true ∧
    earlyStage.2 1 = true ∧ (held 2).2 1 = false := ⟨rfl,rfl,rfl,rfl⟩

end Seeker.Response284
