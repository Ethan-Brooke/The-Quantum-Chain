/-
APF Foundation Ledger — private research, Seeker 287
name: APFSeeker_the_two_outputs_still_show_the_old_phase_at_the_first_update_of_every_turn
title: Every first update retains the old two outputs with the new drive and a later update can hide the lag
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 285 and 286 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Every first update retains the old two outputs with the new drive and a later update can hide the lag. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheLiveSignAndFourGatesOfAnUnfinishedTurn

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

theorem reference (p : Fin 4) :
    shown (sample p 0) = shown (held p) ∧ (sample p 0).1 = !(held p).1 ∧
    lag (sample p 0) = true ∧ lag (held p) = false ∧
    (shown (held (p+1))) = (!((shown (held p)).2),(shown (held p)).1) := by
  fin_cases p <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem hidden :
    shown (sample 1 1) = shown (held 2) ∧ (sample 1 1).1 = (held 2).1 ∧
    lag (sample 1 1) = false ∧ (sample 1 1).2 1 ≠ (held 2).2 1 :=
  ⟨rfl,rfl,rfl,fun e => Bool.false_ne_true e.symm⟩

theorem detects (p k : Fin 4) :
    busy (sample p k) = decide (k ≠ 3) ∧ busy (held p) = false := by
  revert p k
  decide +kernel

theorem sourceFinish (p k : Fin 4) :
    play waitThree (sample p k) = held (p+1) := by
  have h : ∀ i j : Fin 4,
      (play waitThree (sample i j)).1 = (held (i+1)).1 ∧
      ∀ g, (play waitThree (sample i j)).2 g = (held (i+1)).2 g := by decide +kernel
  exact Prod.ext (h p k).1 (funext (h p k).2)

theorem partnerFinish (a : Bool) (q : Fin 4) :
    finishOther (a,(held q).2) = held (target a q) ∧
    input (target a q) = a ∧
    (held (target a q)).2 (if a then 3 else 7) = (held q).2 (if a then 3 else 7) := by
  have h : ∀ (d : Bool) (j : Fin 4),
      (finishOther (d,(held j).2)).1 = (held (target d j)).1 ∧
      (∀ i, (finishOther (d,(held j).2)).2 i = (held (target d j)).2 i) ∧
      input (target d j) = d ∧
      (held (target d j)).2 (if d then 3 else 7) = (held j).2 (if d then 3 else 7) := by
    decide +kernel
  exact ⟨Prod.ext (h a q).1 (funext (h a q).2.1),(h a q).2.2⟩

end Seeker.Raw287
